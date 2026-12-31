# Growth of $L(s,\chi)$ near $\operatorname{Re}s=1$

## Original goal
Let $\chi$ be a character mod $N$ and $\mathsf f(s)=L(s,\chi)$, multiplied by $(s-1)/s$ if $\chi$ is principal. The original showed $|\mathsf f(s)|\le 1+4N|s|$ for $\operatorname{Re}s\ge\frac12$, $|\mathsf f(s)|\le l^2$ for $\operatorname{Re}s\ge 1-1/l$, $|s|\le 3e^l$ (with $l\ge 10^{10}$, $N\le e^l$), and $|\mathsf f'(s)|\le 2l^3$ on a slightly smaller region. These feed the zero-free region.

## What the rewrite does
**Model.** Draw the step function $S(\lfloor t\rfloor)=\sum_{n\le t}\chi(n)$ and the line $\kappa t$, $\kappa=\frac1N\sum_{a \bmod N}\chi(a)$. The strip between them has height at most $2N$. Its area over the unit cell $[k+1,k+2]$, weighted by $t^{-s-1}$, is `stepCell`, and $\Phi(s)=\sum_k \mathrm{cell}_k(s)$.

1. $\int_a^{a+1}t^{-\sigma-1}dt=(a^{-\sigma}-(a+1)^{-\sigma})/\sigma$ telescopes, so the cells after the first $m$ total at most $\frac{2N}{\sigma}(m+1)^{-\sigma}$.
2. Each cell is holomorphic (differentiate under the integral); uniform convergence gives $\Phi$ holomorphic on $\operatorname{Re}s>0$.
3. Summation by parts gives the first $m$ cells in closed form. Letting $m\to\infty$ for $\operatorname{Re}s>1$ gives $L(s,\chi)=s\,(\Phi(s)+\kappa/(s-1))$.
4. Hence $\mathsf f(s)=\kappa+(s-\delta)\Phi(s)$ ($\delta=1$ iff principal), extended to $\operatorname{Re}s>0$ by the identity theorem. The linear bound is immediate.
5. **Square-of-log bound.** Cut the series after $m\approx4e^{2l}\ge N|s|$ cells: $|\mathsf f(s)|\le\sum_{n\le m}n^{-\sigma}+6(m+1)^{1-\sigma}$. Since $(m+1)^{1/l}\le 27$, the right side is at most $27(2l+3)+162\le l^2$. This replaces the original's three-lines theorem.
6. The derivative bound is Cauchy's estimate on a circle of radius $1/(2l)$.

Also: $\sum_{n\ge2}n^{-\sigma}\le 1/(\sigma-1)$ (each term is below the area of a cell), so $|L(s,\chi)-1|\le 1/(\sigma-1)$.

## Original vs. rewrite

| original | rewrite |
|---|---|
| Mellin transform, library partial-summation formula | sum of cell areas `stepCell`, `stepTransform` |
| three-lines theorem on a strip | truncation of the cell series at $\approx e^{2l}$ |
| zeta asymptotics for $\sum n^{-\sigma}$ | telescoping areas |

No `sorry`. Not compiled.

## Sources
- H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, 2007, Theorem 1.3 and Lemma 10.15 (from memory).
