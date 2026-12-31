# Counting cosets of a product of subgroups

## Original goal
One counting fact: in a finite product of groups $\prod_i G_i$, the index of $\prod_i H_i$ equals
$\prod_i [G_i:H_i]$ (an infinite index is recorded as $0$). It is used later (adjoint theta lift,
filling argument) to compute the size of a set of choices made independently at several places.

## What the rewrite does
The same statement, `New.Seesaw.index_pi_univ`, proved by counting points.

1. To a coset $x$ of $\prod H_i$ assign its coordinate vector $(g_1H_1,\dots,g_nH_n)$
   (`cosetCoords`); changing the representative $g$ does not change any coordinate coset.
2. The map is one-to-one: equal coordinates mean $a_i^{-1}b_i\in H_i$ for all $i$, so $a,b$ give the
   same coset. It is onto: choose a representative in every coordinate.
3. The number of points of a finite box is the product of its side lengths.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| composite of two library equivalences of quotient sets | explicit coordinate map, shown bijective |
| index | number of points of the set of cosets |

No sorries.

## Sources
Elementary; no external source used.
