# Nonogram Solver

[![Competition](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Rank](https://make.fun/badge/nonogram-solver-01-run-20261202/lerrboyy/nonogram-solver/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![Reward](https://make.fun/badge/nonogram-solver-01-run-20261202/lerrboyy/nonogram-solver/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A fast, deterministic nonogram solver built for the [make.fun bounty "Build the best nonogram solver, 2 December 2026"](https://make.fun/bounty/nonogram-solver-01-run-20261202). One run answers a whole set of 10 puzzles (15–70 cells a side) in about 12 seconds — well inside the 60-second wall.

## How it works

`main.ts` (Node 22, standard library only) reads `/input/<id>/puzzle.txt` for
`i001`–`i010` and writes `/output/<id>/solution.txt` for each: one line per
row, `#` for a filled cell, `.` for an empty one.

- **Line solver.** Each row and column is solved with a small dynamic program
  over its blocks and positions that works out which cells are filled in
  every placement of the clue that agrees with the known cells, and which are
  empty in every one. Those cells are forced. Results are memoised per line
  shape (clue plus known-cell pattern).
- **Propagation.** The line solver runs over rows and columns on a worklist
  until no line changes anything, or a line turns contradictory.
- **Full cell probing.** Every unknown cell is tried filled and empty, each
  time with full propagation; when one value contradicts, the other is forced.
  This cracks the medium puzzles that line solving alone cannot finish.
- **Search.** When propagation and probing stall, depth-first search branches
  on the most-constrained undecided line — whole placements when it has only
  a few left, otherwise the single cell whose filled-share over the line's
  placements is closest to half. A large puzzle that probing barely dented is
  skipped instead of searched, so the run never wastes its wall on a puzzle
  the search cannot finish.
- **Deterministic.** The search is budgeted by counted nodes only (a base
  share per puzzle plus a shared reserve) — no wall clock, no randomness, no
  environment reads as a source of variation. Two runs produce byte-identical
  outputs. If a puzzle exhausts its budget unsolved, the best partial grid
  found is still written out, completed deterministically, so no instance is
  left unanswered.

## Practice results

Scored with the kit's own grader (`grade-local`, process driver):

| | Score |
|---|---|
| This solver | **600,000** (6/10 solved: i001–i006) |
| House baseline (line-guess 1.0.0) | 200,000 (2/10) |

Both executions take about 12 s of the 60 s wall budget. The four 60–70-cell
puzzles are left unsolved: on those, line solving determines almost nothing
(2 of 4,026 cells on i007), one guessed cell determines about 3 cells on
average, and probing forces almost nothing — so backtracking cannot finish
them inside the wall. The solver still answers every instance in format.

## Run it

```sh
node main.ts
```

Reads `/input/<id>/puzzle.txt`, writes `/output/<id>/solution.txt`.
