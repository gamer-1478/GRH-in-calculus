# The basis of semi-invariants by products of minors

## Original goal

Construct, for every column shape, a set of fillings whose products of minors form a basis of $\nabla(\lambda)$ over every commutative ring, with the alternant identity $(\sum_{T}x^T)\,a_0(x)=a_\lambda(x)$ (Weyl's character formula).

## What the rewrite does

Induction on rows, looking at the top-order behaviour in one row at a time.

1. **Leading terms.** Expand a polynomial by powers of the last row. A minor bordered by that row has a leading coefficient that is again a minor; leading terms multiply.
2. **Which exponents occur.** For $f\in\nabla(\lambda)$ the exponent $\gamma$ of the leading term satisfies $0\le\gamma_i\le\lambda_i-\lambda_{i+1}$. Apply the single column shear $y_i\mapsto y_i+t\,y_{i+1}$: semi-invariance, used with the $2\times2$ block $\begin{pmatrix}p&-1\\0&1/p\end{pmatrix}$ over Laurent polynomials, shows the result has degree in $t$ at most $\lambda_i-\lambda_{i+1}$; the coefficient of $t^{\gamma_i}$ contains the leading coefficient.
3. **Independence** is triangular: among the terms of a vanishing combination take the largest leading exponent.
4. **Spanning** subtracts the matching combination of products of minors and lowers the leading exponent.
5. **Characters.** The alternant recursion over interlacing weights: shear the determinant $\det(x_i^{\lambda_j+N-j})$ against one variable, expand by multilinearity and sum the geometric series.

## Original vs. rewrite

| Object | Concrete model | Open sorries |
|---|---|---|
| bordering of minors | choice of rows giving a prescribed leading exponent | 0 |
| interlacing bound | degree of a polynomial in one shear parameter | 0 |
| independence | maximal leading exponent | 0 |
| `alternant_succ` | determinant manipulations and geometric series | 0 |

All exported names and statements are unchanged.

## Sources

- [Garsia, lecture notes, ch. 13](https://garsia.math.yorku.ca/kenya04/kenya/NIN-cap13.pdf) and [arXiv math/0506088](https://pdf.arxiv.org/pdf/math/0506088): standard monomial theory and straightening (search results only).
- Doubilet–Rota–Stein straightening; De Concini–Eisenbud–Procesi, "Young diagrams and determinantal varieties", 1980 (cited from memory). The rewrite does not use straightening relations.
- Branching by interlacing weights (Gelfand–Tsetlin): classical, from memory; [arXiv 1210.8206](https://arxiv.org/pdf/1210.8206) (search result only). The shear-degree argument is proved here.
