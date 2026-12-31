# A Tauberian theorem with a power of the logarithm

## Original goal
$R$ is Lipschitz on $[0,\infty)$ and $\int_0^\infty R(v)e^{(1-s)v}dv=(F(s)-F(1))/(s-1)$ for $\operatorname{Re}s>2$. If for all large $l$, $F$ is holomorphic and $|F|\le l^A$ on $\operatorname{Re}s\ge1-l^{-A}$, $|s|\le e^l$, then $R(u)=O(u^{-B})$ for every $B$. This turns a zero-free region into the error term of the prime number theorem.

## What the rewrite does
The same theorem, by Gaussian smoothing and one application of Cauchy's theorem. Let $g_\sigma$ be the Gaussian density of width $\sigma$, $z=s-1$, $\Phi(z)=\int_0^\infty R(v)e^{-zv}dv$.

1. $g_\sigma(w)=\frac1{2\pi}\int_{\mathbb R}e^{\sigma^2z^2/2-zw}\,d\tau$ on $z=c+i\tau$ (complete the square).
2. Fubini on $c=2$: $\int_0^\infty R(v)g_\sigma(v-u)\,dv=\frac1{2\pi}\int\Phi(z)e^{zu+\sigma^2z^2/2}d\tau$.
3. Take $\sigma=u^{-(B+1)}$, $T=u^{2B+4}$, $l=(2B+5)\log u$, $\eta=l^{-A}$, and move $|\tau|\le T$ to $\operatorname{Re}z=-\eta$. There $|(F(1+z)-F(1))/z|\le 2l^{2A}\le 2u$.
4. Left side: $|e^{zu}|=e^{-\eta u}\le e^{-\sqrt u}$. Horizontal sides and tails: $e^{-\sigma^2T^2/4}$ beats $e^{2u}$. All are $O(u^{-(B+1)})$.
5. Removing the smoothing: $|1_{v>0}R(v)-R(u)|\le K|v-u|$ and $\int|w|g_\sigma(w)\,dw\le4\sigma$ (from the exponential moments), so the error is $\le 4K\sigma$.

## Original vs. rewrite

| original | rewrite |
|---|---|
| one high Taylor coefficient at $1+H$, mean against a Gamma density | Gaussian mean, Fourier integral on $\operatorname{Re}s=3$ |
| Cauchy's estimate on a large disc | Cauchy's theorem on a rectangle |

The exported theorem `eventually_abs_le_inv_pow_of_transform` is unchanged. The helper lemmas of the original (used nowhere else) are replaced. No `sorry`. Not compiled.

## Sources
- H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, 2007, §6.2 (contour method; from memory).
- M. R. Murty et al., notes on Tauberian theorems with error term, https://mast.queensu.ca/~murty/tauberian.pdf (search result only; not used in the proof).
