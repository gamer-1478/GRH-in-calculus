# Galois groups as permutations of roots

## Original goal
Infinite Galois theory for an abstract profinite group $\Gamma$ acting on $\Omega/K$: continuity,
restriction maps between Galois groups, and the correspondence closed subgroups $\leftrightarrow$
intermediate fields, degree = index.

## What the rewrite does
1. **Closeness = agreement on finitely many numbers.** $g\mapsto gx$ is locally constant. By
   compactness every neighbourhood of $\sigma$ contains all $\tau$ agreeing with $\sigma$ on a finite
   set. Continuity of any map $\varphi$ with $j(\varphi(g)x)=g\,j(x)$ follows at once.
2. **One number.** The orbit of $\alpha$ is finite; $P=\prod_{\beta\in\Gamma\alpha}(X-\beta)$ has
   coefficients in $K$. If $j,j'$ agree on $K$ then $j'(\alpha)$ is a root of $jP$, so
   $j'(\alpha)=j(g\alpha)$.
3. **Finitely many numbers** are rational functions of a primitive element; **all numbers** by
   compactness (finite intersection property).
4. Surjectivity onto $\mathrm{Aut}(\Omega/K)$, the restriction maps and their images are corollaries.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| embedding of $\Gamma$ in the space of maps $\Omega\to\Omega$ | finite test sets (`exists_finset_smul_eq_subset`) |
| closed image + infinite Galois correspondence for surjectivity | orbit polynomial, primitive element, compactness |
| normality of $\Omega/K$ for lifting | the same orbit polynomial |

Degree = index and the fixed field of $\mathrm{Gal}(\Omega/L)$ still use Mathlib's correspondence.
No sorries.

## Sources
E. Artin, *Galois Theory* (orbit polynomial), cited from memory. Krull topology by finite layers:
https://users.math.msu.edu/users/ruiterj2/math/Documents/Notes%20and%20talks/Infinite%20Galois%20Theory.pdf
(search result only).
