# The measure $\delta(h(x,x)-\Gamma)\,dx$ on a hermitian quadric

## Original goal
To construct, over a "place" $A$ (for instance $\mathbb C$ or a product of $p$-adic completions), the measure on $\{h(x,x)=\Gamma\}$, continuous in $\Gamma$, with $\int f(h(x,x),x)\,dx=\int\!\int f(\Gamma,x)\,dl_\Gamma(x)\,d\Gamma$, for $h$ a hyperbolic plane plus a hermitian form $T$. These measures give the local densities used later.

## What the rewrite does
- **Models**: in $\mathbb R^n$, $\mathrm{vol}\{|x|^2<r\}=r^{n/2}V_n$, so shell volume / thickness $\to\frac n2\Gamma^{n/2-1}V_n$ (`tendsto_sphere_shell`). Over a finite ring, $\#\{st+q(w)=\Gamma,\ t \text{ unit}\}=\#R^\times\cdot\#W$ (`card_hyperbolic_quadric`).
- **Chart**: $h=\bar s t+\bar t s+\bar w^TTw$ is affine in $s$, so for a unit $t$
$$s=\bar t^{-1}\tau(\Gamma-\bar w^TTw)+ta,\qquad \bar a=-a,\ \tau+\bar\tau=1.$$
- **Jacobians**: multiplication by a hermitian unit $u$ scales the skew Haar measure by a constant $c$ (uniqueness of Haar measure); as $A\cong$ skew × skew, $c^2=|u|^{-1}$.
- **Disintegration formula**: substitute affinely in $s$, split into two skew variables, rescale the second by $t\bar t$; the factors cancel.
- **Continuity in $\Gamma$**: a majorant of the fibre volumes independent of $\Gamma$ is integrable in $(t,w)$; each fibre integral is continuous because $a$ stays in a compact set for $\Gamma$ near $\Gamma_0$; then dominated convergence.
- **Uniqueness**: two continuous families give the same mass to every shell $\{h\in N\}$, hence agree at every point.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| fibre measure of $v\mapsto h(v,v)$ | shell mass / shell volume, explicit chart |
| product-measure injectivity computation of the Jacobian | Haar uniqueness plus one test set |
| a.e. equality of densities | pointwise comparison on an open shell |
| recovering $a$ by its skew part | compactness for $\Gamma$ in a neighbourhood |

No open steps. The class `Place` and all theorems are kept at full generality. The sphere and finite-ring statements are new and are not deduced from the general ones.

## Sources
- A. Weil, Acta Math. 113 (1965), no. 6, fibre measures (from memory).
- S. Cho, smooth integral models and local densities, [arXiv:1412.6218](https://arxiv.org/pdf/1412.6218) (search result only).
- Coarea formula: [Wikipedia](https://www.wikipedia.org/wiki/Coarea_formula) (search result only).
