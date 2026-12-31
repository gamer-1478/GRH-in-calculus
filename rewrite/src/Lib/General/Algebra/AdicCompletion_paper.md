# π-adic numbers as digit sequences

## Original goal
Provide the p-adic tools used later: normed fields over $\mathbb Q_p$, the unit disc of $\mathbb C_p$, complete rings, maps of completions, extension of linear maps by continuity, and "topological bases" of a module over a ring complete for $(p,z)$, with the consequence that a separated module of bounded rank is finite free.

## What the rewrite does
A $\pi$-adic number is a sequence $d_n$ with $d_n-d_m\in(\pi^m)$ for $m\le n$; two are equal when all residues agree.

1. The unit disc is defined as $\{\|x\|\le1\}$; it is closed under sums by the ultrametric inequality, integrally closed because a root with $\|x\|>1$ makes the leading term strictly largest, and $\|n\|=1$ for $p\nmid n$ by Bezout.
2. $\pi^n\mid x$ iff $d_n\equiv0$: write $d_n=\pi^na$ and $d_{n+k+1}-d_{n+k}=\pi^{n+k}c_k$; the quotient is $a+\sum_k\pi^kc_k$.
3. Completeness is diagonal: the $n$-th digit of the limit is the $n$-th digit of the $n$-th term. $a_j-\pi a_{j+1}=b_j$ is solved by $a_j=\sum_k\pi^kb_{j+k}$.
4. If $\beta:F\to M$ is dense modulo $I$ it is dense modulo every $I^n$ (one digit at a time), and $G(x)=\lim g(f_n)$ with $\beta f_n\equiv x \pmod{I^{2n}}$.
5. A basis of $M/IM$ is lifted; a cancellation argument shows that combinations in $(p^n,z^n)M$ have coefficients in $(p^n,z^n)$, so coordinates are continuous. With finitely many basis vectors, $x=\sum_i c_i(x)b_i$ because the difference lies in every $I^nM$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| inverse limit, kernel of the $n$-th projection | digit sequences, explicit quotient series |
| completion functor applied to a map | the map applied to each digit |
| tensor products and completed maps for extension | explicit limits of approximants |
| valuation subring | closed unit disc |

No open steps.

## Sources
* Stacks Project, [Section 10.96, completion](https://stacks.math.columbia.edu/tag/00M9).
