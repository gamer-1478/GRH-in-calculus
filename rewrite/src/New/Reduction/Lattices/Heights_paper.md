# Heights and the product formula

## Original goal
The proof compares two things about a nonzero number: how small it is as a complex number (and as
each of its conjugates), and how divisible it can be by primes. A "height at most $c$" for a family
$y_\iota$, one number for each prime $l$ and embedding of $\mathbb C$ into $\overline{\mathbb Q}_l$, records
the total of both. Since a nonzero integer has absolute value at least 1, a small number cannot be
very divisible.

## What the rewrite does
`HeightLe c y`: there are $H\ne0$, $\alpha$, $h_l$ with
$$\log|\sigma H|\le\alpha,\qquad \log|H y_\iota|_{\iota}\le h_{l},\qquad \alpha+\sum_{l\in T}h_l\le c$$
for all conjugations $\sigma$, all $\iota$, and all finite sets of primes $T$. The $h_l$ are plain
logarithms of any sign, so products of heights are sums of numbers.

1. **Product formula.** For $q\in\mathbb Q$, $\log|q|+\sum_p\log|q|_p=0$, from
   $\log n=\sum_p v_p(n)\log p$.
2. **Conjugates.** The minimal polynomial of an algebraic $H$ of degree $n$ has constant term
   $q=\pm\prod_{r}r$ over its roots; each root is $\iota H$ for a field isomorphism $\iota$, so
   $|q|\le e^{nb}$ if every $|\iota H|\le e^b$.
3. **Positivity.** If $1$ has height $\le c$, then $H$ is algebraic (bounded $2$-adic size), and
   adding step 2 at all places in step 1 gives $0\le nc$.
4. **Liouville.** If $z\neq0$ has height $\le c$ and $|\sigma z|\le e^{c'}$, apply step 3 to
   $z^{-1}\cdot z=1$ to get $-c\le c'$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| exponents $l^{h_l}$ with $h_l\ge0$ | logarithms $h_l$ of any sign |
| field norm from $\mathbb Q(H)$, sum over embeddings | constant term of the minimal polynomial as product of roots |

Renamed: `norm_algebraMap_norm_gen_le` became `norm_coeff_zero_minpoly_le`. No sorries.

## Sources
- E. Bombieri, W. Gubler, *Heights in Diophantine Geometry*, Cambridge, 2006, Ch. 1 (heights,
  product formula, Liouville inequality, Thm. 1.5.21).
- É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*,
  <https://arxiv.org/abs/math/0605408>.
