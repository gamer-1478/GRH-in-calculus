# Series $\sum z^{p^i}$ and congruences

## Original goal
Identities for $\sum_{i\in I}z^{p^i}$ and their products, and the fact that congruences modulo $\pi$ survive limits, substitution and differentiation.

## What the rewrite does
* Modulo $z^M$ the series is a finite sum. Additivity of Frobenius on that sum gives $f_{\rm even}^p=f_{\rm odd}$; multiplying two such sums counts the pairs with $p^i+p^{i'}=(p^e+1)p^j$.
* The pair $(e,j)$ is unique for odd $p$: otherwise $p\mid p^e+1$.
* Infinite sums are checked coefficient by coefficient; in each degree only finitely many terms are nonzero.
* $\pi\mid\sum f_i$ because an ultrametric sum is no larger than its largest term.
* If $|(1-t)x-a|\le|\pi|$ then $|x|\le1$, so $tx$ is small and $x\equiv a$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Frobenius and `expand` | truncations |
| closedness of the set of multiples | ultrametric bound on sums |
| orders of power series for summability | finite support in each degree |

No open steps.

## Sources
* Bourbaki, *Algebra II*, ch. IV (cited by the original; not opened).
