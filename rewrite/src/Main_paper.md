# Main.lean — assembly of RH / GRH

## Original goal
Combine `New.grh` with the symmetry of zeros to obtain the target theorems of `Statements.lean`.

## What the rewrite does
`New.halfPlane` is the half-plane theorem (one-sided prime-sum bound + Landau's argument on a Laplace transform). The four target statements follow from it by `New.zeros_on_line` / `New.zeta_zeros_on_line` (theta-function reflection plus the real inequality pair $x\le\frac12,\ 1-x\le\frac12$), and the primitive case by restriction. No sorries in this file.

| original | rewrite |
|---|---|
| direct one-line applications | named intermediate `halfPlane`, `primitive_of_all` |

Statements are those of `Statements.lean`, unchanged.

## Sources
See `New/Main_paper.md`.
