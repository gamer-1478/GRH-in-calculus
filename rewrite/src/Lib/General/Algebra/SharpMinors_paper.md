# Kernels modulo $a$ and the smallest maximal minor

## Original goal
Let $O$ be a ring with one prime $\pi$ (for instance the $p$-adic integers), $v(x)$ the power of $\pi$ in $x$, $A$ a
matrix with $k$ columns and $a\ne0$. The solutions $w\in(O/a)^k$ of $Aw\equiv0$ form a finite-size module. The original
file showed that its length (the exponent $e$ in "number of solutions $=q^{e}$") is the least $v(\det)$ over all
$k\times k$ submatrices of $M=\binom{A}{a\cdot 1}$. In the proof of GRH this bounds the size of Selmer groups by the
values of polynomials.

## What the rewrite does
Rows of $M$ are vectors in $O^k$; a maximal minor is the signed volume of $k$ of them.

1. **Minimal frame** (`exists_minimal_frame`). Choose rows $N$ with $v(\det N)$ smallest; it is finite since $a\cdot 1$
   has determinant $a^k$. For any other row $t$, Cramer's rule gives the coordinates $c_j=\det N_{j\to t}/\det N$, and
   each is in $O$ by minimality. So the rows of $N$ span the whole row lattice $\Lambda$.
2. **Index = volume**: the number of cosets $O^k/\Lambda$ is measured by $v(\det N)$
   (`length_quotient_span_row`, from `length_coker_eq_addVal_det`).
3. **Every minor is a multiple** of $\det N$, giving the "least" statement.
4. **Parametrising the kernel** (`length_matrixKernel_eq_addVal`). Since $aO^k\subset\Lambda$, $P=aN^{-1}$ has entries
   in $O$. Then $Nw\equiv0 \pmod a$ iff $w\equiv Pu$, and $Pu\equiv0$ iff $u\in NO^k$. So the kernel is
   $\cong O^k/NO^k$, of length $v(\det N)$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Smith normal form of a square matrix | volume-maximising frame and Cramer's rule |
| duality $\ker\cong\mathrm{Hom}(Q,O/a)$ and structure theorem | explicit parametrisation by $P=aN^{-1}$ |
| multilinearity argument for minors | Cauchy–Binet expansion |

No sorries in this file. It relies on `length_coker_eq_addVal_det` (still `sorry` in `FittingIdealsAndLengths`).

## Sources
- Number of solutions of linear congruence systems, <https://arxiv.org/pdf/1208.3550> (background).
