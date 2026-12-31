# Circle means, Taylor coefficients, a power bound, smooth matrix maps

## Original goal
Small analytic tools: an integral is unchanged by averaging over rotations; the value of a holomorphic function at the
centre is its average over the circle; Taylor series at $0$ respect $+,\times$, powers, polynomials and $z\mapsto az$;
$x^l\le \exp(\log l!+lv+x/e^v)$; matrix product, adjoint and exponential are smooth.

## What the rewrite does
- Rotation averaging: swap the two integrals (Fubini).
- Mean value: Cauchy's formula $\oint f(z)\,dz/z=2\pi i f(0)$ written in the angle.
- Halving criterion: induction gives $f\le\max(c,|B|/2^n)$; let $n\to\infty$.
- Taylor series: the table $a_n=f^{(n)}(0)/n!$; Leibniz's rule is its convolution; powers by induction, polynomials by
  linearity.
- Power bound: one term of the series of $e^{x/e^v}$.
- Germ extension: multiply by a bump function equal to $1$ near the point.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Mathlib circle average | contour integral in the angle |
| supremum argument for halving | explicit geometric sequence of bounds |
| bump functions on manifolds | bump on the vector space itself |

Sorries: none.

## Sources
- Standard one-variable complex analysis; no particular source used.
