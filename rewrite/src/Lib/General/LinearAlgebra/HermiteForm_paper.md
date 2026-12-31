# Hermite forms by shears

## Original goal
Fix a ring of numbers $A$ with a measure of size, and a smaller ring $R$ inside it such that of any two numbers one can be cleared by the other using entries of $R$ (a "valuation pair"). The original shows that any matrix with entries in $A$ can be brought to a block triangular shape by an invertible change of basis with entries in $R$ (a Hermite form), and draws consequences: primitive matrices, clearing of columns, and a determinant test for integral invertible matrices.

## What the rewrite does
A matrix in $GL_n(R)$ is a change of basis of the lattice $R^n$. The only moves used are **shears** $1+cE_{ij}$, which slide one coordinate by $c$ times another and keep volume.

1. `MovesOnly S W` says that $W$ changes only the coordinates in the set $S$ and fixes every vector vanishing on $S$. It is closed under products.
2. Two shears in the plane of coordinates $(i_0,i)$ move a vector onto the first axis. Repeating this sweeps a whole set of coordinates into the pivot $i_0$.
3. **Hermite form.** The columns are listed by increasing weight and made upper triangular one at a time. Each step only moves coordinates not yet used as pivots, so earlier columns are untouched.
4. **Primitive matrices.** If $X$ has a left inverse then the triangular factor $D$ is invertible, and the columns of $XD^{-1}$ are columns of an integral basis.
5. The transposed statement clears the columns of $MV$ outside a chosen set.
6. **Ultrametric test.** The entries of $AB$ are bounded by the product of the bounds. $g\in GL_n(\mathcal O)$ exactly when its entries are integral and $v(\det g)=1$, since $g^{-1}=\operatorname{adj}(g)/\det g$.

## Original vs. rewrite
| Abstract object | Concrete model |
|---|---|
| change of basis in $GL_n(R)$ | product of shears |
| Hermite reduction | successive sweeping of coordinates, column by column |
| integrality of the inverse | adjugate divided by a volume of size $1$ |

The two helper statements `exists_row_op` and `exists_clear_col` now act on a single vector. No sorries. Not compiled.

## Sources
- Hermite normal form, Archive of Formal Proofs: https://isa-afp.org/entries/Hermite.html (found by search, not used for any proof step)
- *Linear algebra over $\mathbb Z_p[[u]]$*: https://arxiv.org/pdf/1212.1053 (search result, not opened)
