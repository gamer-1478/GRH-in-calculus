# Rows, columns and partner functions

## Original goal
Split the indices of $k\in\mathrm{GL}_n$ into two blocks. The local functional equation needs pairs
of functions $\Phi$ on rows of $k^{-1}$ and $\Psi$ on columns of $k$, $k$ integral, related by
$\Phi=\chi(\det k)\,\Psi$, with their transformation laws and their lifting from a residue ring.

## What the rewrite does
1. All identities are blocks of the linear equations $k^{-1}k=1$ and $kk^{-1}=1$.
2. Multiplying $k$ by $\mathrm{diag}(g,f^{-1})$ changes the columns by $g$, the rows of $k^{-1}$ by
   $f$, and the determinant by $\det g/\det f$.
3. A matrix is a block of columns of an integral invertible matrix iff it has an integral left
   inverse (via the Hermite form).
4. Lifting: lift the remaining columns arbitrarily; locality makes the determinant a unit.
5. The two transformation laws follow from item 2, and from vanishing outside the supports.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| reindexed block unit | explicit block matrix with explicit inverse |
| integral points as a subgroup image | entrywise integrality |

Open steps: none (`sorry` count 0; not compiled).

## Sources
- W. Scharlau, *Quadratic and Hermitian Forms*, ch. on primitive sublattices; cited from memory.
