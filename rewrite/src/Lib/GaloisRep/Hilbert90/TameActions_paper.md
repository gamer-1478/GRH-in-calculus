# Hilbert 90 and norms of units for tame actions

## Original goal
For a ring $R$ with an automorphism $\sigma$ of order dividing $p$ that is "free away from $m$" and has an element of trace $\equiv1$ mod $m$: every cocycle $c\equiv1$ mod $m$ ($c\,\sigma c\cdots\sigma^{p-1}c=1$, $c\in GL_n$) is $k\,(\sigma k)^{-1}$ with $k\equiv 1$; every fixed unit $\equiv1$ is a norm of a unit $\equiv1$. $R$ is Artinian, finite or profinite. These feed the base change comparison of unitary groups.

## What the rewrite does
1. **Dual coordinates.** Modulo a prime $P\not\ni m$ the maps $\sigma^0,\dots,\sigma^{p-1}$ into $\mathrm{Frac}(R/P)$ are distinct, hence linearly independent. So there are $a_j,b_j$ and $r\notin P$ with $\sum_j b_j\,\sigma^i(a_j)=r\,\delta_{i0}$.
2. **Averaging.** For semilinear $\tau$ this gives $r\,v=\sum_j b_j\sum_{i<p}\tau^i(a_jv)$. If $\tau^p=1$ each inner sum is fixed: fixed vectors span modulo $P$.
3. **Frames.** Taking $n$ independent columns of fixed matrices gives a fixed matrix with $\det\notin P$. The average of $e\cdot1$, $\mathrm{tr}\,e=1$, gives a fixed matrix $\equiv1$ mod $m$.
4. **Gluing (Artinian).** By induction on a set of maximal ideals: correct $g$ to $g+N(v-g)$, where $N$ is a fixed scalar, $\equiv 1$ on the orbit of the new ideal, divisible by $m$ and in the other ideals. $N$ is the product $\prod\sigma^i a$ of an element $a$ from the Chinese remainder theorem.
5. **Profinite rings.** The limit along an ultrafilter is a ring homomorphism $\ell:(\mathbb N\to R)\to R$ commuting with $\sigma$. Solve modulo $N!$, lift, apply $\ell$ to every entry.
6. **Norms.** For finite $R$, Hilbert 90 places the kernel of the norm inside the image of $z\mapsto z/\sigma z$; counting kernel and image sizes shows every fixed unit $\equiv 1$ is a norm. Then pass to the limit.

## Original vs. rewrite
| Original step | Rewrite |
|---|---|
| orbit-span argument with an adjoined algebra | explicit dual coordinates $a_j,b_j$ |
| multilinear expansion of a determinant | choose a basis of columns |
| maximal set of primes, repair | induction over maximal ideals |
| limit map on families of residues | limit homomorphism on sequences |

No abstract Galois cohomology is used. No sorries (not compiled). The finite norm theorem is the same counting argument as the original.

## Sources
- J.-P. Serre, *Local Fields*, Ch. X §1 and Ch. V §2; the averaging proof of Hilbert 90 (seen only as search results; [Wikipedia](https://en.wikipedia.org/wiki/Hilbert%27s_Theorem_90)).
- MIT 18.786 lecture notes on norms of units, [Lecture 3](https://ocw.mit.edu/courses/18-786-number-theory-ii-class-field-theory-spring-2016/38d26414f8beaa15932b9d31803cbb90_MIT18_786S16_lec3.pdf) (search result, not opened).
- S. Chase, D. Harrison, A. Rosenberg, *Galois theory and Galois cohomology of commutative rings*, Mem. AMS 52, 1965 (from memory).
