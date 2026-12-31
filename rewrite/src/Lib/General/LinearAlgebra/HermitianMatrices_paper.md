# Determinants of hermitian forms, principal minors, hermitian involutions

## Original goal
Inequalities for determinants of positive semidefinite matrices, a Cholesky factorisation, identities for principal minors (the determinant of the sub-table on a set of indices), and basic facts on the group of matrices preserving a hermitian involution $J$ ($J^*=J$, $J^2=1$).

## What the rewrite does
A semidefinite $H$ is studied through the quadratic form $v\mapsto v^*Hv$.

1. The form of $M^*AM$ at $v$ is the form of $A$ at $Mv$.
2. If $v^*Hv\le c|v|^2$ then each eigenvalue is at most $c$, so $|\det H|\le c^{\dim}$.
3. If $0\le P\le Q$ then $|\det P|\le|\det Q|$: write $Q=R^*R$; in those coordinates $P$ is at most $1$ on the unit sphere.
4. For a semidefinite block matrix $\begin{pmatrix}P&A\\B&Q\end{pmatrix}$, $|\det A|^2\le|\det P|\,|\det Q|$: the value of the form at $(x,v)$ is smallest at $x=-P^{-1}Av$ and is still nonnegative.
5. Cholesky $\Gamma^*G\Gamma=1$ with triangular $\Gamma$ is proved by completing the square, by induction on size.
6. A principal minor equals the full determinant of the matrix whose other rows are replaced by rows of the identity. From this: bounds by $\|x\|^k$, products over blocks, Jacobi's formula for minors of $x^{-1}$, continuity, transpose and conjugate rules, and multiplicativity when paths leaving the index set and returning carry a zero.
7. For $g^*Jg=J$: $|\det g|=1$, $\|g^{-1}\|=\|g\|$, and $\|g\|\ge1$ because $g$ preserves volume. Real coordinates on skew-hermitian matrices split a real matrix into its antisymmetric and symmetric parts.

## Original vs. rewrite
| Abstract object | Concrete model |
|---|---|
| order on hermitian matrices | values of the quadratic form on the unit sphere |
| LDL / Cholesky | completing the square |
| principal minor | determinant with identity rows |
| unitary group of $J$ | volume-preserving matrices |

No sorries. Not compiled.

## Sources
- Horn and Johnson, *Matrix Analysis* (Cholesky, Jacobi minors): cited from memory.
- J. Tropp, matrix analysis lecture notes: https://tropp.caltech.edu/notes/Tro22-Matrix-Analysis-LN.pdf (search result, not opened).
