# Discriminants as determinants: CM fields over their real subfields

## Original goal
A CM field $E$ is a number field whose vector of complex embeddings is closed under conjugation, and
it is a quadratic extension of its real part $F=E^+$. The original file collected facts on the
*different* (the failure of the ring of integers $\mathcal O$ to be its own dual lattice for the
pairing $\mathrm{Tr}(xy)$) and on the discriminant. Its key outputs for GRH: if $E$ contains a
5040-th root of unity then $E/F$ has trivial different and $|d_E| = d_F^2$, and formulas for the
volume of the integral adeles and for the Minkowski space of $F$.

## What the rewrite does
* **Plane coordinates.** Pick $\delta\neq0$ with $\bar\delta=-\delta$. Then every $x$ is $a+b\delta$
  with $a,b\in F$ and multiplication by $x$ is $\begin{pmatrix}a&b\delta^2\\ b&a\end{pmatrix}$.
  Trace and norm are its trace $x+\bar x$ and determinant $x\bar x$.
* **Unimodularity.** If $x$ pairs integrally with $\mathcal O_E$, Cramer's rule for
  $x+\bar x=t_0,\ yx+\bar y\bar x=t_1$ shows $(y-\bar y)x$ is integral. With $y-\bar y=i$ a unit
  the dual lattice equals $\mathcal O_E$.
* **Integral basis.** $(1,y)$ is an $\mathcal O_F$-basis of $\mathcal O_E$:
  $z=a+by$ with $b=-i(z-\bar z)$.
* **Discriminant.** In the basis $(c_k, c_ky)$ the Gram matrix is
  $\mathrm{diag}(G,G)\begin{pmatrix}M_2&M_t\\M_t&M_{t^2-2n}\end{pmatrix}$, where $G$ is the Gram
  matrix of $F$, $M_a$ the multiplication matrix and $y^2=ty-n$. Since $t^2-4n=(y-\bar y)^2=-1$,
  the second determinant is $\pm1$, so $|d_E|=(\det G)^2=d_F^2$.
* **Embeddings in pairs.** Index set $\{\text{places}\}\times\{\Phi,\bar\Phi\}$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| Galois automorphisms $\{1,c\}$ | $2\times2$ multiplication matrix |
| different via $\mathrm{coeSubmodule}$ membership | self-duality of the lattice |
| tower formula for discriminants | explicit block Gram determinant |
| conductor divisibility chain | one cancellation $\mathfrak c J (g) = 1$ |

No sorries. `pair_complexConj_eq_univ` was removed; new: `exists_skew_element`,
`exists_coords_maximalRealSubfield`, `exists_basis_of_skew_unit`, `det_fromBlocks_two_eq`.

## Sources
* K. Conrad, *The different ideal*, https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf
  (located by web search; dual lattices for the trace form).
* A. Sutherland, MIT 18.785 lecture 12,
  https://math.mit.edu/classes/18.785/2025/LectureNotes12.pdf (located by web search).
