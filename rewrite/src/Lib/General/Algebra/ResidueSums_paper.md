# Sums of residues at simple real poles

## Original goal
For $p(t)=\prod_i(t-x_i)$ with distinct real roots, compute $\sum_i F(x_i)/p'(x_i)$ and find the sign of $p'(x_i)$. These enter the discrete-series computations of the GRH proof.

## What the rewrite does
1. $p'(x_i)=\prod_{j\ne i}(x_i-x_j)$ by the product rule.
2. Partial fractions $F/p=\sum_i r_i/(t-x_i)$ with $r_i=F(x_i)/p'(x_i)$ (interpolation).
3. $\sum r_i=\lim_{t\to\infty} tF(t)/p(t)$, which is $1$ if $\deg F+1=\deg p$, else $0$: the residue at infinity.
4. With an extra pole $c$, evaluate step 2 at $t=c$.
5. Signs: count the negative factors.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Lagrange coefficient comparison | limit at infinity |

Open: the leading-term limit of $tF(t)/p(t)$ (one sorry).

## Sources
* [A. Vidras, A. Yger, On some generalizations of Jacobi's residue formula](https://arxiv.org/pdf/math/9905044)
