# A tube lemma and procyclic images of ℓ-adic characters

## Original goal
Auxiliary facts: a uniform-continuity statement over compact sets, and the fact that a continuous character $\kappa:\Gamma\to\mathbb Z_\ell^\times$ of a compact group with $\kappa\equiv1\pmod 4$ has an image generated (topologically) by one element. The latter is used to bound denominators and to construct auxiliary primes.

## What the rewrite does
**Tube lemma.** Cover $\{x_0\}\times K$ by finitely many boxes $U_y\times V_y$ and intersect the $U_y$. A metric $\varepsilon$–$\delta$ version is added: if it failed, there would be $x_n\to x_0$ and $y_n\in K$ with $d(f(x_n,y_n),f(x_0,y_n))\ge\varepsilon$, and a convergent subsequence of $y_n$ contradicts continuity.

**Residues.** Replace $\kappa$ by the compatible sequence $\kappa_k(g)=\kappa(g)\bmod\ell^{k+2}$. Each $\kappa_k$ is locally constant.

- A unit mod $2^{k+2}$ that is $\equiv1\pmod4$ is a power of $5$: $5$ has index $2$, $-1$ is not a power of $5$, and $-5^m\equiv3\pmod4$. For odd $\ell$ the whole unit group mod $\ell^{k+2}$ is cyclic. So each $\kappa_k(\Gamma)$ is cyclic.
- Let $F_k$ be the set of $\gamma$ whose residue generates level $k$. The $F_k$ are closed, nonempty and nested, so by compactness some $\gamma$ lies in all of them.
- If $S$ is an open subgroup containing $\ker\kappa$, nested compactness shows that $S$ contains all $x$ with $\kappa_k(x)=1$ for some $k$. Writing $\kappa_k(g)=\kappa_k(\gamma)^m$ then gives $g\in S$.
- If $S$ is a closed subgroup containing $\gamma$ and $\ker\kappa$, the sets $\{x\in S:\kappa_k(x)=\kappa_k(g)\}$ are nonempty, closed and nested. A common point $x$ has $\kappa(x)=\kappa(g)$, so $g\in S$.

**Divisibility.** With $d=\kappa(\gamma)^a-1$, the set $\{x: d\mid\kappa(x)^a-1\}$ is a subgroup, by $(xy)^a-1=x^a(y^a-1)+(x^a-1)$. It is closed because $d\mathbb Z_\ell$ is the continuous image of the compact $\mathbb Z_\ell$. Hence it is everything.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| neighbourhood filter lemma | finite cover by boxes; sequential $\varepsilon$–$\delta$ version |
| $\mu=\kappa^2$ when $\ell=2$ | $\kappa$ itself; residues $\equiv1\pmod4$ are powers of $5$ |
| cluster point of level generators and a closed map | nested nonempty closed sets of generators |
| closed subgroup as intersection of open subgroups | nested closed sets inside $S$ |

The general topological types of the public statements are unchanged, because later files apply them to Galois groups and adelic matrices.

Open steps: none marked `sorry` (nothing has been compiled).

## Sources
- Profinite and procyclic groups, background: https://en.wikipedia.org/wiki/Pro-p_group
- The nested-compact-sets argument is standard; no specific source was used.
