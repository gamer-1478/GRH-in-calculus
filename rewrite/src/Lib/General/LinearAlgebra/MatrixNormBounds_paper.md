# Auerbach bases, ultrametric bounds, Gram norms

## Original goal
(a) Given a compact family of linear forms on a finite-dimensional space, find a basis from the family in whose coordinates every member has coefficients of size at most $1$. (b) Bound a matrix times a vector over a field with an ultrametric norm ($|x+y|\le\max(|x|,|y|)$). (c) Prove the triangle inequality and a duality bound for a weighted length $\sqrt{\xi^*G\xi}$.

## What the rewrite does
1. **Auerbach**: among all choices of $\dim U$ forms from the family, take the one with the largest $|\det(\ell_{S_k}(b_j))|$ (compactness gives a maximum). Cramer's rule writes each coefficient of another form as a ratio of two such determinants, hence at most $1$ in size.
2. Over an ultrametric field, entries of size at most $c$ stretch a vector by at most $c$: a sum is no bigger than its biggest term.
3. Write $G=B^*B$; then $\sqrt{\xi^*G\xi}=|B\xi|$, an ordinary Euclidean length.
4. **Duality**: test against the unit linear form pointing in the direction of the vector itself.
5. The triangle inequality for a finite sum is that of $\mathbb C^n$.

## Original vs. rewrite
| Abstract object | Concrete model |
|---|---|
| Auerbach basis | box of largest volume plus Cramer's rule |
| Gram norm on the Weyl module | Euclidean length of $B\xi$ |

The Weyl module definitions still come from `Lib.GLn.SchurModule`. No sorries. Not compiled.

## Sources
- Auerbach's lemma (maximal determinant argument): standard; cited from memory, no source opened.
