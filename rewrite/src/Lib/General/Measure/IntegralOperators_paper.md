# Integral operators: coordinates, power tails, Schur and $L^2$ bounds

## Original goal
Tools for convergence of Poincaré-type series and boundedness of integral operators: regrouping product coordinates, $\int u^{-A}<\infty$ under polynomial volume growth, integrability of periodic functions, and $L^2$ norm $\le1$ for tensor products of kernels.

## What the rewrite does
1. Regrouping $\alpha^{\sqcup n_i}\cong\prod_i\alpha^{n_i}$ preserves volume: check on boxes.
2. If $\mathrm{vol}\{u\le R\}\le(KR^e)^dV$ and $A>ed$, write $u^{-A}=A\int_u^\infty R^{-A-1}dR$, apply Tonelli, and integrate the power:
$$\int u^{-A}\le A K^dV\int_1^\infty R^{ed-A-1}dR=\frac{A}{A-ed}K^dV.$$
The degenerate cases $K^d=0$ and $V=\infty$ are separated so that $\sigma$-finiteness holds when Tonelli is used.
3. A continuous $\mathbb Z^n$-periodic function is bounded (values on $[0,1]^n$); likewise for a cocompact subgroup, hence integrable for finite measures.
4. Schur's test for a nonnegative matrix by Cauchy–Schwarz in each row (`schur_test_sum`).
5. Tonelli for finite products, one coordinate at a time.
6. Kernels of $L^2$ norm $\le1$: for a product $k\otimes k'$, apply the first operator on each slice $\varphi(\cdot,y')$, then the second, then swap. $N$ factors by induction.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| layer-cake formula | power-tail integral and Tonelli |
| marginal integrals over finite sets | induction on the number of coordinates |

No open steps. All statements are kept; `schur_test_sum` and `exists_bound_of_int_periodic` are new.

## Sources
I. Schur's test and the layer-cake representation are standard; cited from memory.
