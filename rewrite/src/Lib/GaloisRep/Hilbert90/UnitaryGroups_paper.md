# Hilbert 90 for unitary groups and finite ideles

## Original goal
(a) Over a profinite ring $O$ with involution, and $\tau$ tame of order $p$: a unitary cocycle $s\equiv1$ mod $m$ with twisted norm $1$ is $g(\tau g)^{-1}$ with $g$ unitary and $\equiv1$. (b) An invertible $\tau$-fixed hermitian matrix has a $\tau$-fixed orthonormal frame. (c) Hilbert 90 for finite ideles of a cyclic extension of number fields. These are used in the base change comparison and in Witt's theorem.

## What the rewrite does
1. **Universal ring.** Let $Q$ be the characteristic polynomial. On $O[X]/Q$ take $\theta$ (apply $\tau$ to coefficients) and $\rho$ (apply $*$, send $X\mapsto X(-w)^k$ where $w=(1+mX)^{-1}$). They commute and $\rho^2=1$.
2. In the $\theta$-fixed ring solve $g^{1-k}(1+mX)\,\rho g=g^k$: for $k=0$ it is a norm equation, for $k=1$ Hilbert 90. Then write $g$ as a $\theta$-norm.
3. Evaluate at any root $B$ of $Q$ (Cayley–Hamilton gives the matrix).
4. **Frame.** With $B=h-1$: $T=1+(h-1)V$, $V$ a polynomial in $h-1$, satisfies $ThT^*=1$; put $g=T^*$.
5. **Unitary Hilbert 90.** Split $s$ in $GL_n$ by $k$; $k^*k$ is hermitian and $\tau$-fixed; correct $k$ by its frame.
6. **Ideles.** Orbit averages $A_j$ are fixed and $\sum b_jA_j=r\in L^\times$. Two fixed adeles $a,b$ have a fixed common divisor $ea+(1-e)b$, where $e$ is the indicator of the places with $|b_w|\le|a_w|$. Induction over $j$ gives a fixed $c$ dividing $r$, hence a unit.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| Galois descent and span induction for ideles | explicit average identity, induction over finitely many averages |
| gluing element $b+e(a-b)$ | indicator combination, with $\sigma$-stability of the set |
| $\sigma^i$ on adeles by induction | continuity and density of $L$ |
| norm equations in $O[X]/Q$ | same route (no shorter one found) |

No sorries (not compiled). The statements, including the structure `IsTwistedRoot`, are the original ones, and step 1–4 follow the original's mathematical route with proofs written anew.

## Sources
- R. Jacobowitz, "Hermitian forms over local fields", Amer. J. Math. 84 (1962) (from memory).
- P. Scholze, "The Langlands–Kottwitz approach for some simple Shimura varieties", JAMS 2013, Lemma 2.2, cited by the original for norms in $O[\gamma]$ (from memory).
- J.-P. Serre, *Local Fields*, Ch. X (from memory).
