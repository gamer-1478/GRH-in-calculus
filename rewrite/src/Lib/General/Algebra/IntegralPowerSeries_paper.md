# Integral power series over $\mathbb C_p$

## Original goal
Integrality of power series, the chain rule, how differential operators $P(\partial)F(0)$ change under linear substitutions, the exponential in several variables, and the size of $n!$ in $\mathbb C_p$.

## What the rewrite does
1. A coefficient of $F(a_1,\dots,a_r)$ depends on finitely many coefficients of $F$. So the chain rule follows from the product rule for a large enough truncation of $F$.
2. $P(\partial)(F\circ M)(0)=(P(M^{T}\partial)F)(0)$, by induction on $P$ using $\partial_k(F\circ M)=\sum_iM_{ik}(\partial_iF)\circ M$.
3. A system $\partial_kY=Y\,\partial_kg$ has one solution for each $Y(0)$: compare coefficients by degree. Both $e^{a+b}$ and $e^ae^b$ solve it with $g=a+b$.
4. Legendre: $v_p(n!)=\sum_{i=1}^K\lfloor n/p^i\rfloor$ for $n<p^K$. Bounding each floor and summing the geometric series gives $\frac{n}{p-1}-K\le v_p(n!)\le\frac{n}{p-1}$, hence $\|n!\|\ge p^{-n/(p-1)}$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| continuity and density of polynomials | finitely many coefficients matter |
| universal two-variable identity for $\exp$ | uniqueness for a linear differential system |
| digit-sum formula | floor sum and geometric series |

No open steps. The file still imports the unrewritten `Lib.CM.Sigma.Basic` and `Lib.GLn.SchurModule.Basic` (for `linearSeries`, `jet`, `linSubst`).

## Sources
* K. Conrad, [Infinite series in p-adic fields](https://kconrad.math.uconn.edu/blurbs/gradnumthy/infseriespadic.pdf) (found by search; not opened).
