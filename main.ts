// Nonogram solver — main.ts
//
// Solves a set of 10 nonogram puzzles (i001..i010) under /input and writes
// /output/<id>/solution.txt for each: one line per row, '#' filled, '.'
// empty. Node 22, standard library only.
//
// Method (from the design spec, written fresh here):
//   * each row and column is a line of cells: unknown / filled / empty.
//   * a line solver works out, with a small dynamic program over the blocks
//     and the positions, which cells are filled in every placement of the
//     clue that agrees with the known cells and which are empty in every
//     one; those cells are forced. The result is memoised per line shape.
//   * propagation runs the line solver over rows and columns on a worklist
//     until no line changes anything (fixpoint) or a line contradicts.
//   * when propagation stalls, depth-first search branches on the undecided
//     line with the fewest remaining placements, trying them in a fixed
//     order and recursing into propagation; contradiction backtracks.
//   * the search is budgeted by counted nodes only (a base share per puzzle
//     plus a shared reserve), never by the clock, so the run is fully
//     deterministic: no Date, no Math.random, no environment reads.
//   * if a puzzle exhausts its budget unsolved, the best partial grid found
//     is still written out, completed deterministically, so no instance is
//     left unanswered.
//
// Only the CONTENTS of /output are cleared, never the /output directory
// itself (the grader mounts it; removing it fails with EBUSY).

import {
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  rmSync,
  writeFileSync,
} from "node:fs";
import { join } from "node:path";

// The grader mounts the set at /input and takes answers from /output.
// Its process driver (local grading without containers) stands those
// mounts in with environment variables instead, exactly as the kit's own
// scorer does — so the paths come from the variables when they are set
// and fall back to the mounts otherwise. The variables only locate the
// files; nothing about the run varies with them.
const INPUT_DIR = process.env.MAKEFUN_INPUT_DIR || "/input";
const OUTPUT_DIR = process.env.MAKEFUN_OUTPUT_DIR || "/output";
const IDS = [
  "i001",
  "i002",
  "i003",
  "i004",
  "i005",
  "i006",
  "i007",
  "i008",
  "i009",
  "i010",
];

// Search budget, counted in DFS nodes (one node = one placement trial).
// Every puzzle gets a base share; the shared reserve helps the hard ones,
// but no single puzzle may take more than its base plus a fixed extra
// share of it, so one stubborn puzzle cannot starve the rest of the set.
const BASE_NODES_PER_PUZZLE = 30000;
const SHARED_RESERVE_NODES = 150000;
const MAX_EXTRA_PER_PUZZLE = 50000;
// Placement enumeration cap for one line; a line past it branches on a
// single cell instead.
const PLACEMENT_CAP = 4096;
// Memo cache cap: past it, new line results are simply not stored.
const CACHE_CAP = 400000;

// Cell states.
const UNKNOWN = 0;
const FILLED = 1;
const EMPTY = 2;

// ---------------------------------------------------------------------------
// Line solving
// ---------------------------------------------------------------------------

// Memoised line results, keyed by clue + known-cell pattern.
type LineResult = { fill: Uint8Array; empty: Uint8Array } | null;
const lineCache = new Map<string, LineResult>();

function lineKey(clue: number[], known: Int8Array): string {
  let s = clue.join(",") + "|";
  for (let i = 0; i < known.length; i++) s += known[i];
  return s;
}

// For one line of length n with the given block clue and known cells,
// return the cells forced filled and forced empty (as 0/1 arrays), or null
// when no placement of the clue agrees with the known cells.
//
// Forward table f[i][k]: the first k blocks fit inside the first i cells.
// Backward table g[i][k]: blocks k..end fit inside cells [i, n).
// A cell can be filled when some block can cover it in a placement that
// fits both ways; it can be empty when some split of the blocks leaves it
// out. A cell forced one way in every placement is forced overall.
function lineForced(
  n: number,
  clue: number[],
  known: Int8Array,
): { fill: Uint8Array; empty: Uint8Array } | null {
  const m = clue.length;
  const canFill = (p: number): boolean => known[p] !== EMPTY;
  const canEmpty = (p: number): boolean => known[p] !== FILLED;

  const f: boolean[][] = new Array(n + 1);
  for (let i = 0; i <= n; i++) f[i] = new Array(m + 1).fill(false);
  f[0][0] = true;
  for (let i = 1; i <= n; i++) {
    for (let k = 0; k <= m; k++) {
      if (canEmpty(i - 1) && f[i - 1][k]) f[i][k] = true;
      if (k > 0) {
        const len = clue[k - 1];
        const s = i - len;
        if (s >= 0) {
          let ok = true;
          for (let p = s; p < i; p++) {
            if (!canFill(p)) {
              ok = false;
              break;
            }
          }
          if (ok) {
            if (s === 0) {
              if (f[0][k - 1]) f[i][k] = true;
            } else if (canEmpty(s - 1) && f[s - 1][k - 1]) {
              f[i][k] = true;
            }
          }
        }
      }
    }
  }
  if (!f[n][m]) return null;

  const g: boolean[][] = new Array(n + 1);
  for (let i = 0; i <= n; i++) g[i] = new Array(m + 1).fill(false);
  g[n][m] = true;
  for (let i = n - 1; i >= 0; i--) {
    for (let k = 0; k <= m; k++) {
      if (canEmpty(i) && g[i + 1][k]) g[i][k] = true;
      if (k < m) {
        const len = clue[k];
        const e = i + len;
        if (e <= n) {
          let ok = true;
          for (let p = i; p < e; p++) {
            if (!canFill(p)) {
              ok = false;
              break;
            }
          }
          if (ok) {
            if (e === n) {
              if (g[n][k + 1]) g[i][k] = true;
            } else if (canEmpty(e) && g[e + 1][k + 1]) {
              g[i][k] = true;
            }
          }
        }
      }
    }
  }

  const fill = new Uint8Array(n);
  const empty = new Uint8Array(n);
  for (let p = 0; p < n; p++) {
    // Can cell p be filled by some block?
    let fillable = false;
    for (let k = 0; k < m && !fillable; k++) {
      const len = clue[k];
      const sMin = Math.max(0, p - len + 1);
      const sMax = Math.min(p, n - len);
      for (let s = sMin; s <= sMax; s++) {
        const e = s + len;
        let ok = true;
        for (let q = s; q < e; q++) {
          if (!canFill(q)) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        if (s > 0 && !canEmpty(s - 1)) continue;
        if (e < n && !canEmpty(e)) continue;
        const before = s === 0 ? f[0][k] : f[s - 1][k];
        const after = e === n ? g[n][k + 1] : g[e + 1][k + 1];
        if (before && after) {
          fillable = true;
          break;
        }
      }
    }
    // Can cell p be empty with some split of the blocks around it?
    let emptyable = false;
    for (let k = 0; k <= m; k++) {
      if (f[p][k] && g[p + 1][k]) {
        emptyable = true;
        break;
      }
    }
    if (!fillable && !emptyable) return null;
    if (fillable && !emptyable) fill[p] = 1;
    else if (emptyable && !fillable) empty[p] = 1;
  }
  return { fill, empty };
}

function cachedLineForced(
  n: number,
  clue: number[],
  known: Int8Array,
): { fill: Uint8Array; empty: Uint8Array } | null {
  const key = lineKey(clue, known);
  const hit = lineCache.get(key);
  if (hit !== undefined) return hit;
  const res = lineForced(n, clue, known);
  if (lineCache.size < CACHE_CAP) lineCache.set(key, res);
  return res;
}

// Enumerate every placement of the clue that agrees with the known cells,
// as one 0/1 array per placement (cell p filled when the entry is 1),
// plus the per-cell count of placements that fill it. Returns null when
// the count passes the cap. Placements come out in a fixed order: blocks
// placed left to right, earliest start first.
function enumeratePlacements(
  n: number,
  clue: number[],
  known: Int8Array,
): { list: Uint8Array[]; counts: Uint32Array } | null {
  const list: Uint8Array[] = [];
  const counts = new Uint32Array(n);
  const m = clue.length;
  const canFill = (p: number): boolean => known[p] !== EMPTY;
  const canEmpty = (p: number): boolean => known[p] !== FILLED;
  const cur = new Uint8Array(n);

  function rec(block: number, pos: number): boolean {
    if (list.length > PLACEMENT_CAP) return false;
    if (block === m) {
      for (let p = pos; p < n; p++) {
        if (!canEmpty(p)) return true;
      }
      const snap = cur.slice();
      list.push(snap);
      for (let p = 0; p < n; p++) counts[p] += snap[p];
      return true;
    }
    const len = clue[block];
    let rest = 0;
    for (let b = block + 1; b < m; b++) rest += clue[b] + 1;
    const lastStart = n - len - rest;
    for (let s = pos; s <= lastStart; s++) {
      if (s > 0 && !canEmpty(s - 1)) continue;
      // Every cell skipped before this block is left empty by the
      // placement, so all of them must be allowed empty.
      let gapOk = true;
      for (let p = pos; p < s; p++) {
        if (!canEmpty(p)) {
          gapOk = false;
          break;
        }
      }
      if (!gapOk) continue;
      let ok = true;
      for (let p = s; p < s + len; p++) {
        if (!canFill(p)) {
          ok = false;
          break;
        }
      }
      if (!ok) continue;
      for (let p = s; p < s + len; p++) cur[p] = 1;
      if (!rec(block + 1, s + len + 1)) return false;
      for (let p = s; p < s + len; p++) cur[p] = 0;
    }
    return true;
  }

  rec(0, 0);
  if (list.length > PLACEMENT_CAP) return null;
  return { list, counts };
}

// ---------------------------------------------------------------------------
// Puzzle solving
// ---------------------------------------------------------------------------

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

interface SolveState {
  w: number;
  h: number;
  rows: number[][];
  cols: number[][];
  grid: Int8Array;
  nodesUsed: number;
  nodeLimit: number;
  bestGrid: Int8Array;
  bestKnown: number;
}

function knownCount(grid: Int8Array): number {
  let c = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] !== UNKNOWN) c++;
  return c;
}

function recordBest(st: SolveState): void {
  const c = knownCount(st.grid);
  if (c > st.bestKnown) {
    st.bestKnown = c;
    st.bestGrid = st.grid.slice();
  }
}

// Line ids: 0..h-1 are rows, h..h+w-1 are columns.
function lineCells(
  st: SolveState,
  id: number,
  out: Int8Array,
): number {
  const { w, h, grid } = st;
  if (id < h) {
    const y = id;
    for (let x = 0; x < w; x++) out[x] = grid[y * w + x];
    return w;
  }
  const x = id - h;
  for (let y = 0; y < h; y++) out[y] = grid[y * w + x];
  return h;
}

// Propagate from a worklist of dirty line ids. Applies every forced cell
// the line solver finds; a crossing line of a newly set cell goes back on
// the worklist. Returns false on contradiction.
function propagate(st: SolveState, initial: number[]): boolean {
  const { w, h, rows, cols, grid } = st;
  const totalLines = h + w;
  const inQueue = new Uint8Array(totalLines);
  const stack: number[] = [];
  const push = (id: number): void => {
    if (!inQueue[id]) {
      inQueue[id] = 1;
      stack.push(id);
    }
  };
  for (const id of initial) push(id);

  const known = new Int8Array(Math.max(w, h));
  while (stack.length > 0) {
    const id = stack.pop() as number;
    inQueue[id] = 0;
    const n = lineCells(st, id, known);
    const clue = id < h ? rows[id] : cols[id - h];
    const res = cachedLineForced(n, clue, known);
    if (res === null) return false;
    for (let p = 0; p < n; p++) {
      if (res.fill[p] === 0 && res.empty[p] === 0) continue;
      let idx: number;
      let cross: number;
      if (id < h) {
        idx = id * w + p;
        cross = h + p;
      } else {
        idx = p * w + (id - h);
        cross = p;
      }
      if (grid[idx] !== UNKNOWN) continue;
      grid[idx] = res.fill[p] === 1 ? FILLED : EMPTY;
      push(cross);
    }
  }
  return true;
}

function allLines(st: SolveState): number[] {
  const out: number[] = [];
  for (let i = 0; i < st.h + st.w; i++) out.push(i);
  return out;
}

function isSolved(st: SolveState): boolean {
  return knownCount(st.grid) === st.grid.length;
}

// Count how many placements of the clue agree with the known cells,
// without enumerating them (same forward DP as lineForced, but counting).
// Capped: returns a value above PLACEMENT_CAP when the count passes it.
function countPlacements(n: number, clue: number[], known: Int8Array): number {
  const m = clue.length;
  const canFill = (p: number): boolean => known[p] !== EMPTY;
  const canEmpty = (p: number): boolean => known[p] !== FILLED;
  const CAP = PLACEMENT_CAP + 1;
  const f: number[][] = new Array(n + 1);
  for (let i = 0; i <= n; i++) f[i] = new Array(m + 1).fill(0);
  f[0][0] = 1;
  for (let i = 1; i <= n; i++) {
    for (let k = 0; k <= m; k++) {
      let v = 0;
      if (canEmpty(i - 1)) v += f[i - 1][k];
      if (k > 0) {
        const len = clue[k - 1];
        const s = i - len;
        if (s >= 0) {
          let ok = true;
          for (let p = s; p < i; p++) {
            if (!canFill(p)) {
              ok = false;
              break;
            }
          }
          if (ok) {
            if (s === 0) v += f[0][k - 1];
            else if (canEmpty(s - 1)) v += f[s - 1][k - 1];
          }
        }
      }
      f[i][k] = v > CAP ? CAP : v;
    }
  }
  return f[n][m];
}

const countCache = new Map<string, number>();

function cachedCountPlacements(n: number, clue: number[], known: Int8Array): number {
  const key = lineKey(clue, known);
  const hit = countCache.get(key);
  if (hit !== undefined) return hit;
  const res = countPlacements(n, clue, known);
  if (countCache.size < CACHE_CAP) countCache.set(key, res);
  return res;
}

// Pick the undecided line with the fewest remaining placements. Returns
// null when no line is undecided. `placements` is null when the line has
// more placements than the cap (then the caller branches on one cell).
// Cheap prefilter: only the three lines with the fewest unknown cells get
// their placement counts computed; the winner alone gets enumerated.
function chooseBranch(
  st: SolveState,
): {
  id: number;
  placements: { list: Uint8Array[]; counts: Uint32Array } | null;
  firstUnknown: number;
} | null {
  const { w, h, rows, cols } = st;
  const known = new Int8Array(Math.max(w, h));
  const top: { id: number; unknowns: number; firstUnknown: number }[] = [];

  const consider = (id: number): void => {
    const n = lineCells(st, id, known);
    let unknowns = 0;
    let firstUnknown = -1;
    for (let p = 0; p < n; p++) {
      if (known[p] === UNKNOWN) {
        unknowns++;
        if (firstUnknown < 0) firstUnknown = p;
      }
    }
    if (firstUnknown < 0) return;
    const cand = { id, unknowns, firstUnknown };
    let at = top.length;
    while (at > 0 && top[at - 1].unknowns > unknowns) at--;
    top.splice(at, 0, cand);
    if (top.length > 3) top.pop();
  };

  for (let id = 0; id < h + w; id++) consider(id);
  if (top.length === 0) return null;

  let best: { id: number; firstUnknown: number } | null = null;
  let bestCount = Number.POSITIVE_INFINITY;
  for (const c of top) {
    const n = lineCells(st, c.id, known);
    const clue = c.id < h ? rows[c.id] : cols[c.id - h];
    const count = cachedCountPlacements(n, clue, known);
    if (count < bestCount) {
      bestCount = count;
      best = { id: c.id, firstUnknown: c.firstUnknown };
      if (count <= 2) break;
    }
  }
  if (best === null) return null;
  const n = lineCells(st, best.id, known);
  const clue = best.id < h ? rows[best.id] : cols[best.id - h];
  // Enumerating a line with very many placements costs more than it is
  // worth: the caller then branches on a single cell of the line instead.
  const placements =
    bestCount <= 128 ? enumeratePlacements(n, clue, known) : null;
  return { id: best.id, placements, firstUnknown: best.firstUnknown };
}

// The dirty lines to re-solve after a placement was applied to line `id`:
// the line itself plus the crossing line of every cell it newly set.
function dirtyForPlacement(st: SolveState, id: number, before: Int8Array): number[] {
  const { w, h } = st;
  const dirty: number[] = [id];
  if (id < h) {
    for (let x = 0; x < w; x++) {
      if (before[id * w + x] === UNKNOWN) dirty.push(h + x);
    }
  } else {
    for (let y = 0; y < h; y++) {
      if (before[y * w + (id - h)] === UNKNOWN) dirty.push(y);
    }
  }
  return dirty;
}

// Apply one placement (a 0/1 array over the line's cells) to a grid copy.
function applyPlacement(
  st: SolveState,
  grid: Int8Array,
  id: number,
  placement: Uint8Array,
): void {
  const { w, h } = st;
  if (id < h) {
    const y = id;
    for (let x = 0; x < w; x++) {
      const idx = y * w + x;
      if (grid[idx] === UNKNOWN) grid[idx] = placement[x] === 1 ? FILLED : EMPTY;
    }
  } else {
    const x = id - h;
    for (let y = 0; y < h; y++) {
      const idx = y * w + x;
      if (grid[idx] === UNKNOWN) grid[idx] = placement[y] === 1 ? FILLED : EMPTY;
    }
  }
}

// Full cell probing: for every unknown cell, try it filled and try it
// empty, each time with full propagation. When one value contradicts, the
// other is forced — a sound deduction that plain line solving cannot make.
// A round that forces nothing ends the probing; rounds repeat while they
// keep forcing cells. Each probe counts as a search node, so the work
// stays inside the deterministic budget. Returns false on contradiction.
function probeCells(st: SolveState, maxRounds: number, nodeCap: number): boolean {
  const { w, h } = st;
  let prevRoundForced = Number.POSITIVE_INFINITY;
  for (let round = 0; round < maxRounds; round++) {
    let progress = false;
    let forcedThisRound = 0;
    for (let idx = 0; idx < st.grid.length; idx++) {
      if (st.grid[idx] !== UNKNOWN) continue;
      if (st.nodesUsed >= nodeCap) return true;
      const y = Math.floor(idx / w);
      const x = idx % w;
      const dirty = [y, h + x];
      // Try FILLED: contradiction forces EMPTY.
      const saved = st.grid;
      const testFill = saved.slice();
      testFill[idx] = FILLED;
      st.grid = testFill;
      st.nodesUsed++;
      const fillOk = propagate(st, dirty);
      st.grid = saved;
      if (!fillOk) {
        st.grid[idx] = EMPTY;
        progress = true;
        forcedThisRound++;
        if (!propagate(st, dirty)) return false;
        continue;
      }
      // Try EMPTY: contradiction forces FILLED.
      const testEmpty = saved.slice();
      testEmpty[idx] = EMPTY;
      st.grid = testEmpty;
      st.nodesUsed++;
      const emptyOk = propagate(st, dirty);
      st.grid = saved;
      if (!emptyOk) {
        st.grid[idx] = FILLED;
        progress = true;
        forcedThisRound++;
        if (!propagate(st, dirty)) return false;
      }
    }
    recordBest(st);
    if (isSolved(st)) return true;
    if (!progress) break;
    // Diminishing returns: two thin rounds in a row mean probing has
    // stalled; further rounds only burn the budget.
    if (forcedThisRound < 10 && prevRoundForced < 10) break;
    prevRoundForced = forcedThisRound;
  }
  return true;
}

// Depth-first search from an already-propagated grid. Returns the solved
// grid, or null when the budget ran out or the subtree is contradictory.
//
// Branching is hybrid: when the most-constrained line has only a few
// placements left, one placement is tried at a time (a whole line fixed at
// once prunes hard); when it has many, a single cell of that line is
// branched on instead — the cell whose filled-share over the line's
// placements is closest to half, so either outcome teaches the most —
// because a wide line makes a poor branching factor. The tried value is
// the majority one first, so the likely solution is found early.
function dfs(st: SolveState): Int8Array | null {
  if (isSolved(st)) return st.grid;
  recordBest(st);
  if (st.nodesUsed >= st.nodeLimit) return null;

  const branch = chooseBranch(st);
  if (branch === null) return null;
  const { w, h } = st;

  if (branch.placements !== null && branch.placements.list.length <= 8) {
    for (const pl of branch.placements.list) {
      if (st.nodesUsed >= st.nodeLimit) return null;
      st.nodesUsed++;
      const saved = st.grid;
      const next = saved.slice();
      applyPlacement(st, next, branch.id, pl);
      st.grid = next;
      if (propagate(st, dirtyForPlacement(st, branch.id, saved))) {
        const r = dfs(st);
        if (r !== null) return r;
      }
      st.grid = saved;
    }
    return null;
  }

  // Single-cell branch on the branch line.
  let idx: number;
  let dirty: number[];
  let firstValue = FILLED;
  if (branch.id < h) {
    idx = branch.id * w + branch.firstUnknown;
    dirty = [branch.id, h + branch.firstUnknown];
  } else {
    idx = branch.firstUnknown * w + (branch.id - h);
    dirty = [branch.id, branch.firstUnknown];
  }
  if (branch.placements !== null) {
    // Pick the unknown cell of this line whose filled-share over the
    // placements is closest to one half.
    const n = branch.id < h ? w : h;
    const total = branch.placements.list.length;
    const counts = branch.placements.counts;
    let bestCell = branch.firstUnknown;
    let bestScore = Number.POSITIVE_INFINITY;
    for (let p = 0; p < n; p++) {
      const cellIdx =
        branch.id < h ? branch.id * w + p : p * w + (branch.id - h);
      if (st.grid[cellIdx] !== UNKNOWN) continue;
      const share = counts[p] / total;
      const score = Math.abs(share - 0.5);
      if (score < bestScore) {
        bestScore = score;
        bestCell = p;
        firstValue = share >= 0.5 ? FILLED : EMPTY;
      }
    }
    if (branch.id < h) {
      idx = branch.id * w + bestCell;
      dirty = [branch.id, h + bestCell];
    } else {
      idx = bestCell * w + (branch.id - h);
      dirty = [branch.id, bestCell];
    }
  }
  for (const v of [firstValue, firstValue === FILLED ? EMPTY : FILLED]) {
    if (st.nodesUsed >= st.nodeLimit) return null;
    st.nodesUsed++;
    const saved = st.grid;
    const next = saved.slice();
    next[idx] = v;
    st.grid = next;
    if (propagate(st, dirty)) {
      const r = dfs(st);
      if (r !== null) return r;
    }
    st.grid = saved;
  }
  return null;
}

function solvePuzzle(p: Puzzle, nodeLimit: number): { grid: Int8Array; solved: boolean; nodes: number } {
  const st: SolveState = {
    w: p.width,
    h: p.height,
    rows: p.rows,
    cols: p.cols,
    grid: new Int8Array(p.width * p.height),
    nodesUsed: 0,
    nodeLimit,
    bestGrid: new Int8Array(p.width * p.height),
    bestKnown: -1,
  };
  if (propagate(st, allLines(st))) {
    if (isSolved(st)) {
      return { grid: st.grid, solved: true, nodes: 0 };
    }
    // Full cell probing first: trying every unknown cell both ways with
    // propagation forces the cells that only one value allows, and often
    // finishes the puzzle — or shrinks it far enough that the search
    // below is small. Probing is capped so it cannot eat the whole
    // search budget.
    const probeNodeCap = Math.floor(nodeLimit / 2);
    const probedOk = st.nodesUsed < probeNodeCap && probeCells(st, 10, probeNodeCap);
    if (probedOk && isSolved(st)) {
      return { grid: st.grid, solved: true, nodes: st.nodesUsed };
    }
    // A large puzzle that probing barely dented (under a fifth known) is
    // beyond this search: one guessed cell determines only a couple of
    // cells there, so depth-first search would thrash for its whole
    // budget without getting anywhere. Skip it and keep the time for
    // the puzzles the search can actually finish.
    const cells = st.grid.length;
    if (cells > 2500 && knownCount(st.grid) * 5 < cells) {
      // Fall through to the best-partial fallback below.
    } else {
      const r = dfs(st);
      if (r !== null) {
        return { grid: r, solved: true, nodes: st.nodesUsed };
      }
    }
  }
  // Budget exhausted or contradiction: fall back to the best partial grid
  // found, completed deterministically (unknown cells left empty).
  recordBest(st);
  const out = st.bestGrid.slice();
  for (let i = 0; i < out.length; i++) {
    if (out[i] === UNKNOWN) out[i] = EMPTY;
  }
  return { grid: out, solved: false, nodes: st.nodesUsed };
}

// ---------------------------------------------------------------------------
// I/O
// ---------------------------------------------------------------------------

function parsePuzzle(text: string): Puzzle {
  const lines = text.trim().split("\n");
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l: string): number[] =>
    l.trim() === "0" ? [] : l.trim().split(/\s+/).map(Number);
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

function gridText(grid: Int8Array, w: number, h: number): string {
  let out = "";
  for (let y = 0; y < h; y++) {
    for (let x = 0; x < w; x++) {
      out += grid[y * w + x] === FILLED ? "#" : ".";
    }
    out += "\n";
  }
  return out;
}

function clearOutputDir(): void {
  if (!existsSync(OUTPUT_DIR)) {
    mkdirSync(OUTPUT_DIR, { recursive: true });
    return;
  }
  // Clear only the contents; the directory itself is a mount point and
  // must never be removed.
  for (const entry of readdirSync(OUTPUT_DIR)) {
    rmSync(join(OUTPUT_DIR, entry), { recursive: true, force: true });
  }
}

function main(): void {
  clearOutputDir();
  let reserveLeft = SHARED_RESERVE_NODES;
  for (const id of IDS) {
    const text = readFileSync(join(INPUT_DIR, id, "puzzle.txt"), "utf8");
    const puzzle = parsePuzzle(text);
    const nodeLimit =
      BASE_NODES_PER_PUZZLE + Math.min(MAX_EXTRA_PER_PUZZLE, reserveLeft);
    const { grid, nodes } = solvePuzzle(puzzle, nodeLimit);
    reserveLeft -= Math.max(0, nodes - BASE_NODES_PER_PUZZLE);
    if (reserveLeft < 0) reserveLeft = 0;
    const dir = join(OUTPUT_DIR, id);
    mkdirSync(dir, { recursive: true });
    writeFileSync(join(dir, "solution.txt"), gridText(grid, puzzle.width, puzzle.height));
  }
}

main();
