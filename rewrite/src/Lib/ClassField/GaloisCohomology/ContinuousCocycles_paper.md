# Cocycles, the carry class and counting

## Original goal
The part of Galois cohomology used later: $H^2$ of a profinite group, the class attached to a
character and an invariant (cup product $\delta\chi\cup w$), the local Artin map defined through
it, and counting arguments along exact sequences (used for Selmer groups).

## What the rewrite does
- A 1-cocycle is $f$ with $f(gh)=f(g)+g f(h)$; a 2-cocycle is a function of two variables;
  $H^2$ = cocycles / coboundaries. A map of groups and modules acts by composing functions.
- $\mathbb Q/\mathbb Z$ is read as $[0,1)$. The carry $c(a,b)\in\{0,1\}$ of $a+b$ satisfies
  $c(a,b)=\{a\}+\{b\}-\{a+b\}$, hence $c(a{+}b,d)+c(a,b)=c(a,b{+}d)+c(b,d)$.
  So $(g,h)\mapsto c(\chi g,\chi h)\,w$ is a cocycle.
- Additivity in $\chi$: with $x=\chi g, y=\chi h, x'=\psi g, y'=\psi h$,
  $c(x{+}x',y{+}y')-c(x,y)-c(x',y')=c(x{+}y,x'{+}y')-c(y,y')-c(x,x')$, which is the coboundary of
  $g\mapsto -c(\chi g,\psi g)\,w$.
- Counting: $g$ restricted to $W$ has fibres that are translates of $f^{-1}W$, so
  $|W|=|f^{-1}W|\cdot|gW|$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| carry as integer part of $\{a\}+\{b\}$ | carried digit (`QZ.carry_eq_floor` gives the old form) |
| relative index computations | explicit bijections onto kernels |
| continuity of a preimage cocycle by fibres | left inverse composed with the cocycle |

No sorries. The identification of the carry class with the cup product is not proved (as in the
original).

## Sources
J.-P. Serre, *Local Fields*, ch. XIV (the cocycle of a cyclic algebra), cited from memory.
Appendix on cyclic algebras in https://arxiv.org/pdf/1812.06884 (search summary only).
