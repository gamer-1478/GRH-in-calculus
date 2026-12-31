# Lib/Analytic/QuadraticTwist — a prime whose quadratic twists have no zero in a box

## Original goal
For a class $a$ mod $N$ all of whose primes are $\equiv7\ (8)$ and prime to $N$, and a box $\mathrm{Re}\,s\ge\beta=\tfrac12+9\delta$, $|\mathrm{Im}\,s|\le H$, only $O(X^{1-\delta/2})$ primes $d\le X$ of the class have some $L(s,\xi(\cdot/d))$ ($\xi$ mod $N$) vanishing in the box. Since $\sum\log p/p$ diverges on the class, some prime $d$ is good: `exists_entireL_quadTwist_ne_zero`, used by the one-sided criterion for a zero-free half plane.

## What the rewrite does
Same exported names and statements. Models: theta series as Mellin transforms; the average over the twist parameter $v\le T^2$ as the Gram matrix of explicit vectors.
1. **Three lines** (`three_lines_bound_of_LFunction_eq_zero`, `eventually_rpow_lt_thetaTailIntegral`). With $\Psi=\Gamma_jL\mathcal M-\Gamma_j^2$ ($\mathcal M$ the mollifier of $\theta_{\mu\chi}$ cut at $1/T$): $|\Psi|\le CT^{4\delta}$ on $\mathrm{Re}=\tfrac12$ (functional equation folds $\int|\theta_\chi|$ at $q^{-1/2}\ge1/T$), $|\Psi|\le C/T$ on $\mathrm{Re}=2$, interpolation (`rpow_interp_le`) gives $|\Gamma_j(s)|^2\le CT^{-2\delta}$ at a zero, impossible for large $T$ if $J(\chi,T)\le T^{2\delta}$ because $|\Gamma_j|$ is bounded below on the box.
2. **Jacobi symbols as characters** (`jacobiChar`, `norm_sum_jacobiSym_le`): $(\cdot/m)$ is a Dirichlet character, non-principal for non-square odd $m$, and Pólya–Vinogradov (the Gauss-sum bound $|\tau|=\sqrt m$) bounds its partial sums.
3. **Gram matrix** (`sum_sq_thetaSeries_jacobiSym_le`): $\sum_{v\le T^2}|\theta_v(u)|^2$ is a quadratic form in the vector $(\alpha_nw(nu))_n$ with matrix $G_{n,m}=\sum_v(-v/(nm)^\circ)$; $|G|\le T^2$ if $(nm)^\circ$ is a square (a summable family of pairs, by the divisor bound), $\ll(nm)^{1/2+\delta/2}$ otherwise. Cauchy–Schwarz over $v$ and $\int du/u$ give $\sum_vJ\ll T^{2+\delta}$.
4. **Reciprocity and counting.** $(n/d)=(-d/n^\circ)$ for $d\equiv7\ (8)$; Markov's inequality gives $\#\{d:\text{zero}\}\,T^{2\delta}\le\sum_vJ$; summing over $\xi$ mod $N$ with $T^2=NX$ gives `zero_density_quadTwist`.
5. **Choice of $d$.** If every prime of the class were bad, dyadic blocks (`summable_log_div_of_count_le`) would make $\sum\log p/p$ converge over the class; Mathlib's Dirichlet-type divergence `not_summable_residueClass_prime_div` contradicts this.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Jacobi character by induction on prime factors with `quadTwist` | `jacobiChar` defined directly on `ZMod b`; non-principality by CRT on a prime of odd multiplicity |
| summable majorant of square pairs via triples $(a,b,c)$ | by divisor bound along $nm=l^2$ or $2l^2$ |
| `LSeriesSummable_of_sum_norm_bigO` and `logMul` | dyadic blocks |
| interpolation arithmetic inline | `rpow_interp_le` |

Open (30 `sorry` lines): the three-lines glue (bounds on the strip, mollifier as a Mellin transform of an indicator), the construction/properties of `jacobiChar`, the square-pair majorant, the Gram expansion, the Cauchy–Schwarz integration, reciprocity, primitivity of the twist, the zero-density bookkeeping, `summable_log_div_of_count_le`, and the final comparison with `residueClass`.

## Sources
- M. Jutila, On mean values of Dirichlet polynomials with real characters, Acta Arith. 27 (1975).
- D. R. Heath-Brown, A mean value estimate for real character sums, Acta Arith. 72 (1995).
- Hadamard three-lines theorem: Mathlib `Mathlib/Analysis/Complex/Hadamard.lean`.
(Sources cited from memory.)
