# Gauss valuations and Newton polygons

## Original goal
For a polynomial $g=\sum y_iY^i$ with coefficients in the integers of $\bar{\mathbb Q}_\ell$, let $v_\rho(g)=\min_i(v(y_i)+\rho i)$. The file showed: $v(g(y))\ge v_\rho(g)$ when $v(y)\ge\rho$, with equality at a suitable point; $v_\rho$ is additive on products; $v_\rho(g)=v_0(g)+\sum_{g(\alpha)=0}\min(v(\alpha),\rho)$; and estimates for $v(\zeta^j-1)$ and geometric sums. These feed the Selmer-group bounds in the proof of GRH.

## What the rewrite does
Plot the points $(i,v(y_i))$. Then $v_\rho(g)$ is the lowest intercept of a line of slope $-\rho$ touching them (lower convex hull).

1. **Multiplicativity.** If $a,b$ are the leftmost lowest abscissae of $f,g$, then in the coefficient of $Y^{a+b}$ of $fg$ the term $f_ag_b$ has strictly smallest valuation. So $v_\rho(fg)=v_\rho(f)+v_\rho(g)$.
2. **Integral roots.** Cauchy's bound: a monic integral polynomial cannot have a root of size $>1$, so it splits into integral linear factors.
3. **Generic points.** Rescale by $\pi$ with $v(\pi)=\rho$, divide by the lowest coefficient, and avoid the zeros of the reductions.
4. **Slopes.** $Y-\alpha$ has the points $(0,v\alpha),(1,0)$, giving $\min(v\alpha,\rho)$. A factor with no integral root has constant size on the unit disc. Adding up gives the polygon formula.
5. **Largest root.** For $(1+Y)^j-(1+x)$ the root valuations add to $v(x)$.
6. **Geometric sums.** $\sum_{i<\ell^{n+1}}\alpha^i$ factors digit by digit; $\pi\mid\alpha-1$ and $\pi\mid\ell$ give $\pi^n$.
7. **Roots of unity.** $\ell=\Phi_{\ell^{h+1}}(1)=\prod(1-\mu)$ with all factors of equal valuation, so $v(\zeta-1)=1/\varphi(\ell^{h+1})$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| Gauss's lemma by evaluating at a generic point | lowest point of the Newton diagram |
| integrally closed valuation ring | explicit root bound |
| root of $Y^b-\ell^a$ in the ring | $b$-th root in $\bar{\mathbb Q}_\ell$ plus size bound |
| $v(\zeta-1)$ from a period computation | cyclotomic product |

No sorries. Not compiled.

## Sources
- S. Bosch, U. Güntzer, R. Remmert, *Non-Archimedean Analysis* (cited from memory).
- K. Conrad, *Gauss norm and Gauss's lemma*, https://kconrad.math.uconn.edu/blurbs/ringtheory/gaussnormlemma.pdf (seen only as a search summary, not opened).
