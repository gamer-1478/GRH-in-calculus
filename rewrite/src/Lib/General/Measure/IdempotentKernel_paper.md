# Fubini lemmas and idempotent kernels as projections

## Original goal
To provide the Fubini-type identities for convolution on a group, and the notion of a kernel $e$ with $e*e=e$, $e(g^{-1})=\overline{e(g)}$, used to cut out a finite-dimensional space of automorphic forms.

## What the rewrite does
On a finite group, $M_{xy}=e(x^{-1}y)$ is a matrix with $M^2=M$ (`kernelMatrix_mul_self`) and $M^*=M$ (`kernelMatrix_isHermitian`): an orthogonal projection. In general $M$ is an integral operator (`IsIdempotentKernel`), and $e*e=e$ is the case $x=1$ of the reproducing identity.

- **Cauchy–Schwarz** for $[0,\infty]$-valued integrals: from $h^2\le fg$ one gets $2h(x)h(y)\le f(x)g(y)+g(x)f(y)$; integrate in both variables. A measurable minorant of $h$ with the same integral handles non-measurable $h$.
- **Substitution $g\mapsto T_kg$**: swap the integrals, then change variables in the inner one for almost every $k$.
- **Convolution**: translate the inner variable by $j(x)$, obtaining $\int k(x)\alpha(j(x)^{-1}g)F(g)\,dg$; this is integrable because the shear preserves the product measure and $F$ is bounded; then swap.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| idempotent in a convolution algebra | hermitian projection matrix (finite), integral kernel (general) |
| Hölder for Cauchy–Schwarz | AM–GM integrated over the square |

No open steps. All statements are kept; `kernelMatrix` and its two lemmas are new.

## Sources
Standard measure theory; no literature used.
