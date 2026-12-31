# Leray-Hirsch as a matrix

## Original goal
Given classes `theta_i` of degrees `d_i` on a total space and an exact pull-back `P`, show that the map `(x_i) -> sum of theta_i P(x_i)` is an isomorphism for every coefficient rule `S`, once it is one for representable rules.

## What the rewrite does
The map is a row matrix of classes applied to a finitely supported column. To compare degree by degree, cut off: `x_i` keeps the degrees `m` with `m + d_i < n`, the image keeps degrees below `n`. Short exact sequences of `S` give long exact sequences of these truncated columns, and the map is a ladder between them. The four and five lemmas then say: the good `S` are closed under extensions and quotients in the needed sense.

To pass from representables to all rules, write `S` as a quotient of the free rule on a disjoint union of representables and induct on the number of degrees checked. On a disjoint union a class is the family of its restrictions, and representables have only degree 0.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| truncation by conjugating with `DFinsupp` | `truncBelow` on each entry |
| `truncMap` from a commuting linear map | `truncMap` from a class and the degree equation |
| `Ext` groups | cochain cohomology `H` |

Open sorries in this file: none. It rests on `H.sigma_bijective`, `H.subsingleton_repr` and the four lemma, which are sorry in imported files.

## Sources
- Leray-Hirsch theorem: A. Hatcher, Algebraic Topology, Theorem 4D.1, https://pi.math.cornell.edu/~hatcher/AT/ATpage.html (cited from memory).
- Projective bundle formula in etale cohomology: J. Milne, Lectures on Etale Cohomology, https://www.jmilne.org/math/CourseNotes/lec.html (cited from memory).
- Seen only as a search result: nLab, Leray-Hirsch theorem, https://ncatlab.org/nlab/show/Leray-Hirsch+theorem
