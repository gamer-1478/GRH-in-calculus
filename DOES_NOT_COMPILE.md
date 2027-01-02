# Files that do not compile, or have not been compiled yet

Status is one of:
- **unchecked**: changed since the last compile (or never compiled); nobody has run Lean on it yet.
- **fails**: Lean rejected it; the first error is noted.

When a file compiles, move its row to [COMPILES.md](COMPILES.md).

## Sorry fills

| File | Sorries before → after | Status | What was filled |
|---|---|---|---|
| `Lib/Analytic/Landau.lean` | 1 → 0 | unchecked | `taylor_term_eq`: pointwise regrouping by `ring` |
| `Lib/Analytic/EntireLFunction.lean` | 1 → 0 | unchecked | `laplace_pow`: `t^(k+1) e^{-st} → 0` from `tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero` |
| `Lib/Analytic/DirichletTheta.lean` | 6 → 1 | unchecked | `mellin_pow_mul_comp_sq` cpow identity; `mellin_gaussianTheta` term integrability and sum–integral exchange; two class bookkeeping steps in `hasSum_mul_gaussianMonomial_of_classes`. Left: summability of the term integrals |

## Rewritten chunks (never compiled, as stage 1 requires)

Every other file in `rewrite/src` is also unchecked. Chunks from open pull requests:

| File | Sorries | Status |
|---|---|---|
| `Lib/Cyclotomic/Voronoi.lean` (Q029, PR #2) | 0 | unchecked |
| `Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean` (Q204, PR #1) | 0 | unchecked |
