# Colength as a determinant

## Original goal
Several later steps need to know that a sublattice is "not much smaller" than a lattice: the number of
times a prime $p$ divides the index must be at most some bound $c$. The original file defined this
without choosing bases, proved that bounds multiply under chains, maps and composition of operators,
that the image of a matrix $A$ has index dividing $\det A$, and that the bound controls a length.

## What the rewrite does
Model: a family $\Phi_1,\dots,\Phi_n$ of vectors and row operations on it,
$(m\Phi)_i=\sum_k m_{ik}\Phi_k$. `ColengthDvd M N z` means: every family in $M$ can be moved into $N$
by a matrix $m$ with $\det m \mid z$. For $\mathbb Z^n$ this is the statement that the index (ratio of
volumes of fundamental boxes, $|\det|$) divides $z$.

Steps:
1. $(ab)\Phi = a(b\Phi)$, so chaining conditions multiplies matrices and $\det(ab)=\det a\det b$.
2. Linear maps: the same matrix works before and after the map (pull back, push forward).
3. Operators onto modulo $p^n$: exponents add under products.
4. One congruence $a\mid f(x)$: choose a pivot $\Phi_p$ whose value divides all others (smallest
   valuation); subtract multiples of it (matrix $I-c\,e_p^{T}$, determinant $1$); multiply the pivot
   by $a$ (diagonal matrix, determinant $a$).
5. $A=g\,\mathrm{diag}(d)\,g'$ (Smith normal form): the image of $A$ is a box in the coordinates
   $g^{-1}x$; impose its sides one at a time, total cost $\prod d_j$, which divides $\det A$.
6. Over a discrete valuation ring: after a change of generators $a_j\Psi_j\in N$, so $M/(M\cap N)$ is a
   quotient of $\prod_j O/a_j$, of length $v(\prod a_j)\le v(z)$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| colength of a module | divisibility of $\det$ of a row-operation matrix |
| ad hoc `updateCol` matrix | elementary matrix times diagonal matrix |
| map from a product of cyclic modules | linear combination $c\mapsto\sum c_j\Psi_j$ modulo the box $\prod (a_j)$ |

Exported names and statements are unchanged. No sorries. Smith normal form and the length lemmas are
imported from `Lib.General.Algebra.FittingIdealsAndLengths`.

## Sources
- Index of a sublattice as a determinant: the index of $A\mathbb Z^n$ in
  $\mathbb Z^n$ is $|\det A|$; see J. W. S. Cassels, *An Introduction to the Geometry of Numbers*,
  Springer, 1959, Ch. I.
