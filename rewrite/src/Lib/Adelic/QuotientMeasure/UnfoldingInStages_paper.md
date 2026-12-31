# Unfolding in stages

## Original goal
Compare integrals over $\Gamma\backslash G$ with integrals over $\Lambda\backslash H$ for a second group
$H$ mapping to $G$, write them as iterated integrals, and derive two criteria for an integral to vanish
(used to kill terms in period computations).

## What the rewrite does
Everything is computed on fundamental domains: $D\subset H$ for $\Lambda$, $E\subset G$ for $\Gamma$.

1. **Pull-back.** $f\mapsto\int_D\sum_{\gamma}f(\gamma\pi(r))\,dr$ is right invariant ($Da$ is again a
   domain), hence $d\int_G f$. Taking $f$ supported in $E$ gives $\int_D F\circ\pi=d\int_E F$.
2. **Stages.** If $(z,h)\mapsto i(h)T(z)$ parametrises $G$, cut $H$ into translates of $D$; each point
   $i(a)T(z)$ has exactly one translate in $E$. Hence $\int_E F=\int_z\int_D F(i(a)T(z))$, then Fubini.
3. Closed subgroups $H$ and $L\times H$: apply 2 with $T$ the identity, resp. $T(x,l)=i(l,1)x$.
4. **Vanishing by averaging.** On each orbit $I(x)=\int_D F(sx)$: right translation by $t$ multiplies
   $I$ by $d$, averaging over $t$ multiplies it by $a$; $a\ne d$ forces $I=0$.
5. **Vanishing by a twist.** The elements acting on $F$ by a number of modulus one form a closed
   group (projection of a closed set along the compact circle); apply 4 to it.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| law of $F$ transported through a measure-preserving map | strips and translates of fundamental domains |
| contradiction through a nonzero fibre integral | every fibre integral vanishes directly |
| twist group defined by a distance defect | group of unit-scalar actions, closed by compactness of the circle |

Open steps: none (no `sorry`).

## Sources
None beyond those of `Basic`.
