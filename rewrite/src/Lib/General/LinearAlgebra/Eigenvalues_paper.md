# Eigenvalues, common eigenvectors, trace identities, Amitsur, Sylvester

## Original goal
A toolbox: traces of powers as sums of powers of eigenvalues; the trace of an idempotent is its rank; common eigenvectors of commuting matrices; transfer of a system of eigenvalues through an identity of traces $\operatorname{tr}(ys)=c\,\operatorname{tr}x$; Amitsur's theorem that integrality of characteristic polynomials on a spanning set implies it everywhere; diagonalisation; Sylvester's law of inertia.

## What the rewrite does
Eigenvalues are the roots of $\det(t-A)$.

1. $\det q(-A)=\prod q(-x)$ over the eigenvalues, by exchanging the order of a double product; hence $\operatorname{tr}A^m=\sum x^m$.
2. If $\sum_i w_ix_i^m=0$ for all $m$ with distinct nodes $x_i$, testing against interpolation polynomials gives $w=0$. So traces of powers fix the characteristic polynomial in characteristic zero.
3. An idempotent factors $p=BC$ with $CB=1$, so $\operatorname{tr}p=\operatorname{tr}CB=\operatorname{rank}p$.
4. Adjacent swaps sort a list: the quantity $\sum$ position $\times$ rank strictly drops with each swap, so its minimiser is sorted.
5. Commuting matrices: split the space into generalised eigenspaces of one of them until each matrix has a single eigenvalue there, then pass to a smallest invariant subspace. This gives common eigenvectors, also for families given by words or by a commutative monoid.
6. **Trace transfer**: on a generalised eigenspace the trace is eigenvalue times dimension. The matched pairs of operators generate a commutative algebra; a joint generalised eigenvector with nonzero trace gives the eigensystem on the other side.
7. **Amitsur**: work with polynomials in $t$ cut off at degree $e$. Show $\det(1-t\rho(\beta))$ keeps integral coefficients when a term $t^j\gamma$ is added to $\beta$, by descending induction on $j$, splitting off one factor per spanning element.
8. Distinct eigenvalues give independent eigenvectors, hence diagonalisation. **Sylvester**: a subspace where the form is positive cannot meet one where it is not, so counting dimensions shows the numbers of plus signs agree.

## Original vs. rewrite
| Abstract object | Concrete model |
|---|---|
| Newton identities | interpolation on distinct eigenvalues |
| weight spaces | repeated splitting into generalised eigenspaces |
| tensor-product extension in Amitsur | truncated polynomials |
| signature | dimension count of coordinate subspaces |

Removed (unused elsewhere): `traceIdentityMultipliers`, `mk_mul_mem_traceIdentityMultipliers`, `zero_sub_mul_mem_traceIdentityMultipliers`. No sorries. Not compiled.

## Sources
- S. A. Amitsur, *On the characteristic polynomial of a sum of matrices*, Linear and Multilinear Algebra 8 (1980), 177–182: cited from memory.
- G. Chenevier, on pseudocharacters, in LMS Lecture Note Series 414 (2014): cited from memory.
