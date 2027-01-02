# Twisted norms and base change: definitions

## Original goal
Base change compares a unitary group over $E$ with the same group over a cyclic extension of prime degree $q$. The file fixes the vocabulary: the twisted norm $N\delta=\delta\,\tau\delta\cdots\tau^{p-1}\delta$, "tame" actions, profinite rings, the conditions for two test functions to match, and the base change map on finite adelic unitary groups. Much of the path to GRH through Galois representations rests on these names.

## What the rewrite does
The definitions are unchanged (they are already explicit conditions on matrices and polynomials). The proofs use one model: the affine recursion
$$x\mapsto \delta\cdot\tau x .$$
1. After $p$ steps it sends $x$ to $N\delta\cdot\tau^p x$ (`iterate_mul_map`): $N\delta$ is the $p$-step transfer matrix.
2. Splitting off the first step gives $N_{p+1}\delta=\delta\,\tau(N_p\delta)$.
3. Twisted conjugation $\delta\mapsto y^{-1}\delta\,\tau y$ is the coordinate change $x\mapsto yx$; if $\tau^py=y$, the transfer matrices are conjugate by $y$.
4. For a Galois group of prime order $q$ and $\sigma\ne1$, every element is $\sigma^{k}$ with $k$ reduced mod $q$; this gives the bijection $i\mapsto\sigma^i$.

## Original vs. rewrite
| Original object | Model here |
|---|---|
| twisted norm | transfer matrix of $x\mapsto\delta\,\tau x$ |
| twisted conjugacy | change of coordinate of that recursion |
| base change map | the inclusion of finite adeles applied entry by entry (unchanged) |

No sorries. The defining formulas and the statements are the original ones.

## Sources
- J.-P. Serre, *Local Fields*, Ch. X (cocycle and norm conventions; cited from memory).
- R. Kottwitz, "Rational conjugacy classes in reductive groups", Duke Math. J. 49 (1982), for the norm of a twisted conjugacy class (cited from memory).
