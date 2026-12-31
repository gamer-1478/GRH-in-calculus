# Perfect algebras

## Original goal
Algebras in characteristic $p$ where $x\mapsto x^p$ is bijective, their tensor products and étale extensions, and a blow-up with two charts whose Čech sequence is exact. Used in the descent step of the $p$-adic comparison.

## What the rewrite does
* A perfect algebra is a ring with bijective $p$-th power. Reduced and surjective implies perfect.
* Charts glue in Laurent polynomials: $f-gX$ under $X\mapsto X^{-1}$ becomes $-(\dots)X^{-1}$.
* A Čech cocycle reduces to a polynomial in $T$ equal to a polynomial in $T^{-1}$, hence a constant.

## Original vs. rewrite
| original | rewrite |
|---|---|
| full subcategory of algebras | structure `PerfectAlg` |
| projective-line geometry | coefficient comparison of Laurent polynomials |

Open: coefficient comparisons, the perfection constructions, the gluing lemmas and the étale statements.

## Sources
[Bhatt–Scholze, Projectivity of the Witt vector affine Grassmannian](https://arxiv.org/abs/1507.06490) (perfect schemes).
