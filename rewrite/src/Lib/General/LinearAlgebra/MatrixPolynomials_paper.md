# Polynomials of matrices

## Original goal
Tools for Galois representations and base change: a nonzero generic minor, evaluation determinants
detect linear dependence, $\chi_Y\mid\chi_{q(Y)}\circ q$, $z(Y)$ invertible iff $\gcd(z,\chi_Y)=1$,
descent of fixed invertible matrices and twisted norms of diagonal matrices.

## What the rewrite does
Everything is computed from $q(Y)=\sum_i q_iY^i$.
1. The generic minor is nonzero: at the point with ones on the chosen positions it equals $\det 1$.
2. Independent functions have value vectors spanning $k^n$; a basis among them gives $\det\ne0$.
3. $cx=yc$ passes to powers, so $c\,q(x)=q(y)\,c$; star and ring maps act term by term.
4. $q(X)-q(Y)=\big(\sum_i q_i\sum_{j<i}X^jY^{i-1-j}\big)(X-Y)$; determinants give the divisibility.
5. If $z(Y)$ is invertible, $\chi_{z(Y)}(t)=c_0+t\,r(t)$ with $c_0$ a unit and
   $\chi_Y s=c_0+z\,r(z)$ is an explicit Bézout identity; the converse is Cayley–Hamilton.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| renaming of the generic determinant | evaluation at one point |
| multilinear-map extensionality | choice of a basis of value vectors |
| evaluation of bivariate polynomials at $Y$ | explicit geometric-series quotient |

Open steps: none (`sorry` count 0; not compiled). The companion matrix of the dictionary was not
needed: no export refers to it.

## Sources
- Characteristic polynomial / spectral mapping: <https://en.wikipedia.org/wiki/Characteristic_polynomial>.
- D. Ferrand, notes on endomorphisms over commutative rings,
  <https://perso.imj-prg.fr/daniel-ferrand/wp-content/uploads/ferrand-pub/Endo.pdf> (search result only, not opened).
