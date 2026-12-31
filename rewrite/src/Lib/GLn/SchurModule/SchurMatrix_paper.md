# Schur matrices

## Original goal

Show that the standard products of minors are a basis of $\nabla(\lambda)$ over every ring; define and study the matrix $S_\kappa(z)$ of $f(y)\mapsto f(zy)$: characterisation, base change, multiplicativity, diagonal matrices, Weyl's character formula, the representation of $\prod GL_{n_\tau}$, continuity.

## What the rewrite does

- **Several places.** The places use disjoint sets of variables, so a relation between products $\prod_\tau b_{\tau}$ is a relation in a tensor product: independence follows place by place from coefficient extraction.
- **Determinant powers.** A leading minor is a regular element: translate the diagonal variables by 1 and it has constant term 1, hence is a unit in power series.
- **Raising the number of rows** adds columns of full height to the shape.
- **Integrality.** The basis over $\mathbb Z$ has a torsion-free cokernel, so there is an integer left inverse of the coefficient matrix.
- **Diagonal matrices** act on a product of minors by the monomial of its filling: these are eigenvectors, and the trace is the character. A one-row shape is a symmetric power.
- **Multiplicativity** is composition of substitutions.

## Original vs. rewrite

| Object | Concrete model | Open sorries |
|---|---|---|
| basis of $\nabla$ | independence by coefficients, spanning from the one-place case | 0 |
| $\det$ powers regular | translation and power-series units | 0 |
| coordinates in a subring | integer left inverse | 0 |
| `schur_diagonal`, `weyl_character` | eigenvalues and trace | 0 |

All exported names and statements are unchanged. Nothing has been compiled.

## Sources

- J. A. Green, *Polynomial Representations of $GL_n$*, LNM 830 (cited from memory).
- [Akin, Buchsbaum, Weyman, Schur functors and Schur complexes, 1982](https://jerzyweyman.com/wp-content/uploads/2022/11/Publ1-Schur-Functors-and-Schur-Complexes.pdf) (seen as a search result only): characteristic-free Schur modules.
