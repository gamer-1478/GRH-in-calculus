# Polynomials in several variables

## Original goal
Taylor coefficients and high-order zeros, a multiplicity form of the Combinatorial Nullstellensatz, homogenisation, the weak Nullstellensatz, a tangent-space criterion and a Hensel lemma $x=p(x)$.

## What the rewrite does
1. **Hermite interpolation.** With the Lagrange product $L_t$ (value 1 at $z_t$, order $d$ elsewhere), $E_t=1-(1-L_t)^d$ is $1$ to order $d$ at $z_t$ and $0$ to order $d$ at the other points; $p=\sum E_tq_t$.
2. **Zeros versus degree.** Division by $X_u^{\kappa_u}-g_u$ shows the matrix "Taylor coefficients of $X^\alpha\psi^\gamma$ at the points" is surjective; a dimension count makes it invertible. A polynomial of weight $<d$ with all jets zero is then zero.
3. **Tangent criterion.** Let $g_j=s_j-x(s_j)$ generate $\ker x$. Evaluate at $o$ all coefficient vectors $c$ with $\sum c_jg_j\in I$. If they span $k^n$, the adjugate gives $\det C\cdot\ker x\subseteq I$ with $o(\det C)\ne0$. If not, a functional $\lambda$ vanishing on them defines $D(\sum c_jg_j)=\lambda(c(o))$, a tangent vector killing $I$; so $D=0$, contradiction.
4. **Hensel, one variable.** Put $x=c_0/w$; then $w$ solves a monic equation whose roots add to a unit, so one root is a unit.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Chinese remainder theorem for ideals | explicit interpolation |
| Nakayama and support of a module | Cramer's rule or an explicit derivation |
| étale algebra structure theory | monic reciprocal equation (one variable only) |

**Open:** `multivariate_hensel` for two or more variables (one `sorry`).

## Sources
* S. Ball, O. Serra, [Punctured combinatorial Nullstellensätze](https://core.ac.uk/download/41756567.pdf) (search result; not opened).
* N. Alon, *Combinatorial Nullstellensatz*, 1999 (from memory, not opened).
