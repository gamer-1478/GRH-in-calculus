# Gram–Schmidt, tight frames, polar decomposition, forms representing one

## Original goal
(a) Make the columns of a matrix orthonormal by a block triangular change of basis. (b) Define tight frames in a lattice. (c) Write every $g$ preserving the form $\operatorname{diag}(\pm1)$ as $g=kz$ with $k$ unitary and $z=e^H$ positive. (d) Properties of accretive matrices ($\operatorname{Re}v^*zv>0$). (e) A hermitian form positive somewhere on a subspace takes the value $1$ there.

## What the rewrite does
1. Sort the columns by weight and apply Cholesky factorisation to their Gram matrix; this is Gram–Schmidt.
2. Tight frames are defined as before; repeating each vector $m_i$ times turns a weighted frame into an unweighted one.
3. **Polar decomposition**: diagonalise $g^*g=U\operatorname{diag}(d)U^*$, so $g^*g>0$. The relation $J P J=P^{-1}$ only connects eigenvalues $d$ and $1/d$, so $\log d$ changes sign under $J$. Thus $z=\sqrt{g^*g}=e^{H}$ lies in the group and $k=gz^{-1}$ is unitary.
4. Accretivity is positivity of the real part of the form. It is an open condition: the minimum over the compact unit sphere is positive and survives small changes. It implies that certain weighted products of minors do not vanish, is preserved by $z\mapsto k^*zk$, and passes to inverses (the two forms are complex conjugates).
5. For the block diagonal part $B=(g+JgJ)/2$ one has $g^{-1}B=(1+g^{-1}g^{-*})/2>0$.
6. A form positive at some vector of $S$ takes the value $1$: rescale that vector.

## Original vs. rewrite
| Abstract object | Concrete model |
|---|---|
| Gram–Schmidt | Cholesky of the Gram matrix |
| Cartan (polar) decomposition | diagonalise $g^*g$ and take square roots |
| openness of accretive matrices | minimum on the unit sphere |

This file now also imports `HermitianMatrices`. No sorries. Not compiled.

## Sources
- https://en.wikipedia.org/wiki/Cartan_decomposition (search result).
- MIT 18.755 lecture 18: https://ocw.mit.edu/courses/18-755-lie-groups-and-lie-algebras-ii-spring-2024/mit18_755_s24_lec18.pdf (not opened).
