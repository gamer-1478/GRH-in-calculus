# Test pairs, tangent vectors and the universal point of a chart

## Original goal
Make pairs (algebra `A`, free module `A^I`) into a category, define Hodge cohomology on it, and show that for an etale chart with ring `R` and `d` coordinates the pair `(R, R^d)` represents `(A, M) -> Hom(R, A + M)`.

## What the rewrite does
- A morphism is an algebra map `f` and a matrix `J` with entries in the target. It acts on vectors by `v -> J f(v)`. Composition is the chain rule: `J(g o f) = J(g) g(J(f))`.
- `A + M` with `M M = 0` is the first order Taylor algebra: `p(a + e) = p(a) + p'(a) e`. A map `R -> A + M` is a point of `Spec R` with tangent vectors.
- The exterior algebra has the basis of wedges of standard vectors, indexed by increasing sets of indices.
- The chart ring is polynomials modulo the equations, with one polynomial inverted. The universal point is one Newton step: there is one solution over `R + R^d` which reduces to the generic point and whose `i`-th coordinate is `x_i + e_i`. A map `R -> A + M` is then the same as a map `f : R -> A` and a matrix (its derivative in the coordinates).

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| sigma type of algebra map and semilinear map | structure `ring`, `mat` |
| etale map lifts along square-zero extensions | Newton step `EtaleChart.existsUnique_lift` for a square system with invertible Jacobian |
| chart = algebra with coordinates and a point of `X` | chart = square subsystem of a polynomial system; its ring is `a.coordRing` |
| Hodge cohomology as `Ext` | cochain cohomology `H`, universe lower by one |

Open sorries in this file: none. It rests on sorries in the imported files.

## Sources
- Stacks Project, formally etale and smooth ring maps (infinitesimal lifting), https://stacks.math.columbia.edu/tag/00U0 and https://stacks.math.columbia.edu/tag/00TH (cited from memory).
- Stacks Project, standard smooth presentations, https://stacks.math.columbia.edu/tag/00T5 (cited from memory).
- Seen only as a search result: Formally smooth map, https://en.wikipedia.org/wiki/Formally_smooth_map
