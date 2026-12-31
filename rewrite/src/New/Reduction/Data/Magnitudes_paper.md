# Magnitudes: sizes as exponent vectors

## Original goal
The proof compares dozens of numbers built from the scales $x\le x_1\le b$ (e.g. $m\in[\sqrt x,2\sqrt x]$, $r\sim x^5$, $\Delta\sim x^{40}$,
$M\in[b^{20},b^{22}]$, the number of places $f\sim x^{11}$). The original file packages "$|F|\le e^{l}$ / $e^{l}\le F$" as a
type class whose instances are found by instance search and propagated through $\times,+,\wedge,\sqrt{\ }$, then proves
$F\le G$ by `grind` on the five scale inequalities. It also records parities and inequalities of $m,k,r,t,n_j$.

## What the rewrite does
* A size is a vector. With $u=(\log x,\log x_1,\log b,\log\log b,\log\log x_1)\in\mathbb R^5$ an *exponent* is $e=(c,k)\in\mathbb R^5\times\mathbb R$,
  $e\cdot u:=c\cdot u+k$ (`Expo`, `Data.eval`). `UpperBy F e` is $|F|\le e^{e\cdot u}$, `LowerBy F e` is $e^{e\cdot u}\le F$.
* Calculus: products add exponents (`UpperBy.mul`, `LowerBy.mul`), powers scale (`.pow`), sums cost $+1$ (`UpperBy.add`), a quantity
  between two others inherits their exponents (`Sandwich.of_Icc`).
* Comparing $F\le G$ reduces to the linear inequality $e\cdot u<e'\cdot u$ (`lt_of_bounds`), decided on the cone of scales cut out by the five
  inequalities of `scale_inequalities` ($10^{12}c\le\log\log b$, $100\log\log b\le\log x$, $10^6\log x\le\log x_1$, $10^6\log x_1\le\log b$, $6\log\log x_1\le\log\log b$).
* Proved: $\log x\ge6\cdot10^{15}$, $m\ge10^4$, $500m\le r$, $r+1=k+m$, $100m\le k$, $r\le2k$, parities ($r,t$ odd; $m,k$ even),
  $r+6\le t$, $k+t+1\le r^8$, $b^{20}\le M\le b^{22}$, $a=xb$ and $a/x_1$ sizes, the weight identities $\kappa=b$ or $a/x_1$,
  $q_1\mid\kappa$, $\kappa_j=\kappa+j\Delta+\Delta/2$.
* Stated with `Sandwich` (sorry): the sizes of $m,r,k,t,\Delta/2,\Delta,M,p_i,\mathrm{towerDeg},f,n_m$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| `HasLogBound D u F l` + instance search | `UpperBy`/`LowerBy` with explicit `Expo` vectors |
| `grind [scale_inequalities]` | `lt_of_bounds` + `linarith` on the cone in $\mathbb R^5$ |
| `Real.exp`-instances for sums/products | lemmas `mul`, `pow`, `add`, `of_Icc` |

Open: the `Sandwich` lemmas (routine inequalities $\log2\le 2$, $3^{\lfloor\log_3 s\rfloor}\le s$ etc.), `levelPrime_modEq_one`.

## Sources
* Standard estimates $e^y\ge1+y$; Hardy–Wright for $\varphi(n)\le n$. The vector-exponent device is a tropical (max-plus) bookkeeping of growth rates (cf. Maclagan–Sturmfels, *Introduction to Tropical Geometry*, ch. 1).
