# Rings where every monic equation is solvable

## Original goal
The comparison theorems used for GRH work over rings in which every equation $x^n+a_{n-1}x^{n-1}+\dots+a_0=0$ has a solution. The file shows this survives passing to quotients, integrally closed subrings and fractions, and defines the map $x\mapsto x^{p^f}$ in characteristic $p$.

## What the rewrite does
* $x\mapsto x^{p^f}$ is additive since $(x+y)^{p^f}=x^{p^f}+y^{p^f}+p\cdot r$.
* Quotients: lift the coefficients. Subrings: a root is integral, hence already in the subring. Fractions: substitute $y=dx$ with a common denominator $d$.
* A monic polynomial splits into linear factors by peeling roots off one at a time; hence in a domain any root of the image of $P$ is the image of a root of $P$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| induction on degree inside the lifting lemma | explicit complete factorisation `exists_eq_prod` |

Open: none.

## Sources
None beyond standard algebra.
