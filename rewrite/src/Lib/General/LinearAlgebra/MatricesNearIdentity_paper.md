# Matrices near the identity

## Original goal
Facts about matrices close to $1$: the derivative of the determinant, $\det(e^M)=e^{\operatorname{tr}M}$, a logarithm with $e^{\log(1+X)}=1+X$, the fact that the logarithm of an isometry of an indefinite form is an infinitesimal isometry, and several norm bounds.

## What the rewrite does
The length of a matrix is the Euclidean length of its list of entries, $\|X\|^2=\sum|X_{ij}|^2$.

1. **Jacobi's formula**: differentiate the Leibniz expansion of $\det$ at the identity. Only the identity permutation has a first-order term, giving $\operatorname{tr}Y$.
2. $\det e^M=(\det e^{M/k})^k\to e^{\operatorname{tr}M}$, as in the limit $(1+x/k)^k\to e^x$.
3. Cauchy–Schwarz gives $|\operatorname{tr}XY|\le\|X\|\,\|Y\|$. Unitary matrices preserve length.
4. If $\|X\|<1$ then $1+X$ is invertible (a kernel vector would satisfy $v=-Xv$). If $\|X\|\le\frac12$, solving $V=U-TV$ gives $\|V\|\le2\|U\|$.
5. **Logarithm**: $\log(1+X)=\int_0^1(1+sX)^{-1}X\,ds$. Its derivative in the upper limit is the integrand, and $e^{-L(t)}(1+tX)$ is constant, so $e^{\log(1+X)}=1+X$.
6. If $1+X$ preserves $J$, the integrand reflects under $s\mapsto1-s$, so $\log(1+X)$ lies in the Lie algebra.
7. $\|e^X-1\|\le2\|X\|$ for $\|X\|\le1$ (compare series); $\|\log(1+X)\|\le2\|X\|$; projections and deleting entries shorten (Pythagoras).
8. If $\|X-1\|<1$ then $\operatorname{Re}v^*Xv\ge|v|^2(1-\|X-1\|)>0$, so $X+X^*$ is positive.

## Original vs. rewrite
| Abstract object | Concrete model |
|---|---|
| logarithm on the group | a one-variable integral |
| $\det\exp$ | limit of $k$-th powers |
| accretivity near $1$ | lower bound for the quadratic form |

No sorries. Not compiled.

## Sources
- Standard matrix calculus (Jacobi's formula, Neumann series, integral logarithm): cited from memory, no source opened.
