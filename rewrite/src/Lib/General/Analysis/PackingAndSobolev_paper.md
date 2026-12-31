# Packing bounds and Sobolev trace inequalities

## Original goal
(1) Points of $\mathbb R^d$ pairwise at least $m$ apart: at most $(1+2R/m)^d$ lie in the ball of radius $R$, and sums
$\sum u_i^{-A}$, $\sum\|f_i\|^{-n}$ converge with explicit bounds. (2) The value of a function at a point is bounded by
$L^2$ norms of the function and its derivatives. These control lattice sums and point values of forms in the GRH proof.

## What the rewrite does
1. **Volume count**: the balls of radius $m/2$ are disjoint and lie in the ball of radius $R+m/2$.
2. **Layer cake**: $u^{-A}=\int_u^\infty A r^{-A-1}dr$, so
$$\sum u_i^{-A}\le\int_1^\infty Ar^{-A-1}\#\{u_i<r\}\,dr\le K^d\frac{A}{A-d},\qquad K=1+2R/m.$$
3. $\sum\|f_i\|^{-n}$: take $u_i=\|f_i\|/m$ and use $1+n/2\le(3/2)^n$.
4. **Trace**: $\|g(0)\|^2=\int_0^\varepsilon\frac{d}{dt}\Big(\|g\|^2\frac{t-\varepsilon}{\varepsilon}\Big)dt$, then
   Cauchy–Schwarz.
5. Integrate over a parameter, then remove the coordinates of the cube one at a time.

## Original vs. rewrite
| original | rewrite |
|---|---|
| general measure-theoretic layer lemma from another file | direct layer-cake integral |
| length of the image interval (change of variables) | fundamental theorem of calculus |

Sorries: none.

## Sources
- R. Vershynin, *High-Dimensional Probability*, Lemma 4.2.12 (volumetric packing bound),
  <https://www.math.uci.edu/~rvershyn/papers/HDP-book/HDP-1.pdf>.
