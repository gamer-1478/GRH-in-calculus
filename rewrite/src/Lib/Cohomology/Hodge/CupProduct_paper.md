# Cup product on total cohomology

## Original goal
Define the direct sum of the cohomology groups `H^n(N, F)` over all degrees, its composition product, pull-back under exact functors, the long exact sequences, and a cup product `H(N, F) x H(N, G) -> H(N, K)` for a pairing `F (x) G -> K`.

## What the rewrite does
A class in `H^n` is now a cocycle of explicit cochains modulo coboundaries. `TotalH N F` is the set of finitely supported families, one class per degree, and the product is a convolution: `(x y)_n = sum over a + b = n of x_a y_b`. The tensor product of two rules is taken value by value, so `a (x) b` is bilinear algebra in each value group. Exactness of `F (x) -` needs flat values, which is linear algebra over `Z`. The long exact sequences come from short exact sequences of cochain complexes (block triangular matrices).

The cup product is kept as a composite (external product followed by the pairing). A front face / back face formula on cochains, `(x u y)(s) = x(first p+1 vertices) (x) y(last q+1 vertices)`, was not added.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| total `Ext` | `TotalH`, finitely supported families |
| `Ext.toTotalH` | `H.toTotalH` |
| derived category composition | convolution of the Yoneda products of cochain classes |
| `ShortExact` of functors | `IsShortExact`: exact value by value |
| monoidal tensor | bilinear maps of value groups (`abTensor`) |

Open sorries in this file: none. It rests on statements that are still sorry in the files it imports.

## Sources
- Cup product on cochains, front and back faces: A. Hatcher, Algebraic Topology, section 3.2, https://pi.math.cornell.edu/~hatcher/AT/ATpage.html (cited from memory).
- Yoneda product and long exact sequences: Stacks Project, tag 06XP, https://stacks.math.columbia.edu/tag/06XP (cited from memory).
- Seen only as a search result: external products on completed Ext from tensor products, https://arxiv.org/abs/2405.03634
