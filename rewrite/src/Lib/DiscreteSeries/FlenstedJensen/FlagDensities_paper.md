# Integrals of densities over U(p,q) and over U(n)

## Original goal
For continuous $F$ on $GL_n(\mathbb C)$ with $F(yb)=|\prod_i b_{ii}^{(2\rho)_i}|^2F(y)$ ($b$
triangular), express $\int_{U(p,q)}F(xg)\,dg$ as an integral over the part of $U(n)$ lying in the open
set $x\,U(p,q)B$, deduce that $\int_{U(n)}F(xk)\,dk=\int_{U(n)}F(k)\,dk$, and the same for the
block diagonal group. This invariance is used for the eigenfunctions and characters of discrete series.

## What the rewrite does
1. A factorisation $y=gb$ with $b_{ii}>0$ is unique: the quotient is a diagonal phase, and a positive
   phase is $1$.
2. $G B$ is open (chart $x=e^{L(\psi x)}b$; the diagonal of $b$ is $1+\mathrm{Re}\,\psi_{ii}>0$).
3. **Jacobian.** The map $Y\mapsto J\,\mathrm{proj}(b\,J'Y\,b^{-1})$ is written in real entry
   coordinates. A nonzero off diagonal entry $T_{pq}$ forces $|i-j|_o(p)<|i-j|_o(q)$, so in the Leibniz
   sum only the identity permutation survives (compare the total distances). The diagonal entries are
   $d_i/d_j$ ratios; their product is $\prod_i d_i^{2\cdot 2\rho_i}$, since $2\rho_i$ is a sum of signs.
4. **Change of variables** $g\mapsto$ unitary factor of $xg$, in the Cayley chart of $\mathbb R^{n^2}$.
   It gives one inequality for any two signatures; used both ways it gives equality.
5. Real and imaginary parts are split into positive and negative parts. Taking $\varepsilon=1$ gives
   the invariance over $U(n)$; Fubini on $U(p)\times U(q)$ gives the block diagonal case.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| open orbit on the flag variety | set of matrices frame times triangular |
| triangular matrix for a lexicographic order | Leibniz sum with a distance weight |
| product over pairs of indices | exponent $2\rho$ as a sum of signs |
| positivity of the diagonal from accretivity | diagonal $=1+\mathrm{Re}\,\psi_{ii}$ |
| real dual functionals | real and imaginary parts |

Open steps: none marked `sorry`. Steps 1, 4 and the Fubini step keep the original's strategy.

## Sources
- A. Knapp, *Representation theory of semisimple groups*, 1986: modulus character and the
  $KAN$ integration formula (from memory).
- Barchini-Gindikin-Wong on flag manifolds of $SU(p,q)$,
  https://jolt.centre-mersenne.org/articles/10.5802/jolt.105 (seen as a search result only).
