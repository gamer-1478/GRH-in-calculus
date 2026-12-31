# How fast coefficients of exp, log and roots can grow

## Original goal
Find an integral point where finitely many polynomials are as large as their coefficients, and decide when $\exp g$, $\log f$, $f^{1/m}$ have coefficients of norm $\le1$.

## What the rewrite does
1. **Points.** $M$ points of the disc at mutual distance 1 are built one at a time as roots of $\prod(X-t_i)=1$. So some $t$ stays at distance $\max(1,|r|)$ from each of finitely many roots $r$. Then $|q(t)|=|c|\prod\max(1,|r|)$ bounds every coefficient of $q$. Several variables reduce to one by $y_j=t^{N^j}$ (base-$N$ digits keep monomials apart).
2. **Identities.** $y'=yh$ has one solution per initial value. This gives $\exp\log f=f$ and uniqueness of $m$-th roots.
3. **Integrality.** Cauchy products multiply bounds; Legendre handles $j!$. For $b^m=1+X$ the recursion reads $m\,b_n=\delta-(\text{terms from lower }b_k)$ with $m$ a unit.
4. **Triangular system.** For $x=X^2+\dots$, at the first largest $R_i$ the coefficient of degree $2i$ of $R(x)$ has exactly size $|R_i|$.
5. **Composition.** $f(G(T))=(f\circ G)(T)$, so $\mathcal O[[T]]$ is closed under substitution into integral series.

## Original vs. rewrite
| original | rewrite |
|---|---|
| reduction to the infinite residue field | separated points from roots, Gauss norm by linear factors |
| binomial series over $\mathbb Z_p$ | coefficient recursion |
| compositional inverse of $T$ | composition before substituting $T$ |

No open steps. `IsSeriesGenerator` still comes from the unrewritten `Lib.CM.FormalGroup.IntegralParameter`.

## Sources
* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, ch. 5 (from memory, not opened).
* [Restricted power series](https://en.wikipedia.org/wiki/Restricted_power_series) (search result).
