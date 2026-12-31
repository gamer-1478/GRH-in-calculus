# Shears attached to a projection

## Original goal
For a projection $\varepsilon^2=\varepsilon$, the matrices $1+\varepsilon Y(1-\varepsilon)$ form a
unipotent group. If some polynomial $p(g)$ is a projection onto the image of $\varepsilon$, every
two-sided translate $x=u\,g\,u'$ is conjugate to $g$ inside that group. Used for test functions in
trace formulas.

## What the rewrite does
1. "Upper blocks" $Z$ ($\varepsilon Z=Z$, $Z\varepsilon=0$) satisfy $YZ=0$ among themselves, so the
   shears compose by adding parameters.
2. $x^m-g^m$ is an upper block, by induction with
   $x^{m+1}-g^{m+1}=(x^m-g^m)x+g^m(x-g)$; summing with the coefficients of $p$ gives $p(x)-p(g)$.
3. With $Z=x-g$, $D=p(x)-p(g)$: $(1+D)x-g(1+D)=Z\,p(x)-p(g)\,Z=Z-Z=0$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| parabolic subgroup, unipotent radical | explicit shear matrices |
| comparison on image and quotient | induction on powers |

Open steps: none (`sorry` count 0; not compiled).

## Sources
- A. Borel, J. Tits, *Groupes réductifs*, 1965 (parabolic subgroups); cited from memory.
