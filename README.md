# Rubik's Cube Solver by Riyan Arvindo

Entry for make.fun's "Build the best Rubik's Cube solver" (rubiks-cube-solver-01-run-20261206).

`main.ts` (Node 22, no dependencies) reads `/input/<id>/cube.txt` and writes
`/output/<id>/solution.txt` for the 10 instances of a set, within the 60 s
wall and byte-identical across runs (all budgets are node counts; the program
never reads the clock).

Method: Kociemba's two-phase algorithm with exact BFS pruning tables, run
over six views of each cube (three U/D axes x inverted) under deterministic
node budgets, plus a window-splice polish that re-solves windows of the
incumbent solution looking for shorter equivalents. All move tables are
derived at startup from the facelet format's 3D geometry.

Practice-set score (kit's set, published formula): 706,600 vs the house
baseline two-phase 1.0.0's 585,405.
