# Gram determinants as squared volumes

## Original goal
To bound determinants of tables of inner products $\langle v_i,v_k\rangle_G$ for a positive semidefinite hermitian form $G$, to compare them under a change of basis, and to complete an independent family to a basis.

## What the rewrite does
The **Gram matrix** of vectors $v_1,\dots,v_n$ has entries $\langle v_i,v_k\rangle$; its determinant is the squared volume of the box with these edges.

1. An independent family is completed to a basis by taking the longest independent extension by members of a spanning set.
2. New edges $\sum_c A_{ca}f_c$ have Gram matrix $A^*\,\mathrm{Gram}(f)\,A$. A linear map scales every full-dimensional squared volume by the same factor $|\det|^2$, computed in orthonormal coordinates.
3. For an ultrametric norm every term of the Leibniz sum of an integral matrix has size at most $1$, so the determinant does too. This gives the bound on volume times the two changes of basis.
4. **Hadamard**: $\det \mathrm{Gram}(w)\le\prod|w_i|^2$. Normalise the edges to length $1$; the eigenvalues $\lambda_i$ then add up to $n$, and $\lambda\le e^{\lambda-1}$ gives $\prod\lambda_i\le e^{\sum(\lambda_i-1)}=1$.
5. A semidefinite form is $G=B^*B$, so $G$-inner products are ordinary inner products of the vectors $Bv$. Hence $\det$ of `formGram` is nonnegative and at most $e^{nh}$ when each $|v_i|_G^2\le e^h$.
6. **Cauchy–Schwarz for boxes**: $|\det(v_i^*Gw_k)|^2\le\det\mathrm{Gram}_G(v)\,\det\mathrm{Gram}_G(w)$. Cauchy–Binet writes each determinant as a sum over coordinate projections of products of projected volumes, and Cauchy–Schwarz applies to that sum.

## Original vs. rewrite
| Abstract object | Concrete model |
|---|---|
| Gram determinant | squared volume of a box |
| semidefinite form | Euclidean length after the linear map $B$ |
| Hadamard | $\lambda\le e^{\lambda-1}$ |
| pairing inequality | Cauchy–Binet plus Cauchy–Schwarz (uses `New.det_mul_eq_sum_minors` from `MinorProducts`) |

No sorries. Not compiled.

## Sources
- R. Horn, C. Johnson, *Matrix Analysis* (Hadamard, Fischer, Cauchy–Binet): cited from memory.
- https://arxiv.org/pdf/2104.06756 and https://arxiv.org/pdf/2112.03758 (Hadamard and Fischer inequalities): search summaries only, not opened.
