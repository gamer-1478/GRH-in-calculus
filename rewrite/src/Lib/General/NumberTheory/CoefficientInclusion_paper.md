# Coefficient rings inside the unit disc of $\bar{\mathbb Q}_\ell$

## Original goal
Small facts used to pass between the integers $O$ of a finite extension of $\mathbb Q_\ell$ and all integral elements of $\bar{\mathbb Q}_\ell$: the inclusion preserves and reflects divisibility, finitely many integral elements lie in one $O$, lengths match valuations, and $\ell^M$ divides a geometric sum of length $\ell^N$ when $\alpha$ is close to $1$.

## What the rewrite does
- Both rings are discs, so $x\mid y\iff|y|\le|x|$ in each.
- The length of $P(x)$ is computed from the absolute value of its image.
- Geometric sum: pick $\pi$ with $v(\pi)=r\le1$. Then $\pi\mid\alpha-1$, $\pi\mid\ell$, so $\pi^N\mid\sum_{i<\ell^N}\alpha^i$; and $\ell^M\mid\pi^N$ as $M\le Nr$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| valuation estimate for the sum | explicit divisor $\pi^N$ |

No sorries. Not compiled.

## Sources
- J.-P. Serre, *Local Fields*, Ch. II (cited from memory).
