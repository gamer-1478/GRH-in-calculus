# Line bundles on projective zero sets

## Original goal
The original file set up line bundles on schemes through ring-valued points: an open cover with
transition functions $g_{ij}$, sections, frames, the Picard group, pull-back, gluing and descent.
These are the objects in which the later proof states facts about abelian varieties, theta groups and
the moduli varieties used to build Galois representations for the GRH argument.

## What the rewrite does
**Variety.** A finite list of homogeneous polynomials $q_1,\dots,q_r$ in variables $x_i$ with
coefficients in a ring $k$. A point with values in a local $k$-algebra $A$ is $v\in A^n$ with
$q_a(v)=0$ and some $v_i$ a unit; $v$ and $uv$ ($u\in A^\times$) are the same point. Because the
equations are integral when $k=\mathbb Z[1/N]$, they can be read modulo prime powers.

**Open sets and functions.** $D(h)=\{v: h(v)\in A^\times\}$ for a form $h$. A function is a ratio
$p/q$ of forms of equal degree, so $p(uv)/q(uv)=p(v)/q(v)$ and ring maps commute with it.

**Morphisms.** Charts $D(h_c)$ with tuples of forms $t_c$ of one degree, satisfying the target
equations and agreeing up to a unit on overlaps. Composition is substitution.

**Line bundles.** Charts $D(h_i)$ covering the variety and ratios $g_{ij}$ with $g_{ii}=1$,
$g_{ij}g_{jl}=g_{il}$. Dual: $g_{ji}$. Tensor product: $g_{ij}g'_{ab}$ on $D(h_ih'_a)$. Pull-back:
substitute $t_c$. Sections: ratios $s_i$ with $s_i=g_{ij}s_j$; they form a $k$-module $H^0$.

**Picard group.** $L\cong M$ means there are charts $D(r_c)$ refining both covers and unit ratios
$u_c$ with $u_c\,m_{f(c)f(d)}=g_{e(c)e(d)}\,u_d$.

Main steps: (1) homogeneity gives invariance under rescaling; (2) two unimodular vectors over a local
ring with all $2\times2$ minors zero are proportional; (3) isomorphism is reflexive, symmetric (invert
$u_c$) and transitive ($u_c\,m\,w_d$ on the common refinement); (4) every refinement gives an
isomorphic cocycle, from which associativity, commutativity and the unit law follow;
(5) $L^{-1}\otimes L$ is trivial with frame $u_{(i,j)}=g_{ji}$; (6) pull-back is additive.
Over a point with values in a local ring, $g_{ij}=c_i/c_j$ with $c_i=g_{ii_0}$.

## Original vs. rewrite

| original | rewrite |
|---|---|
| scheme | `ProjVar`: finite list of forms |
| $A$-point | vector in $A^n$ solving them (`IsPoint`), up to units (`Proportional`) |
| open subscheme | `LandsIn v H`: $H(v)$ unit |
| regular function | `Frac`: ratio of forms |
| morphism | `Mor`: tuples of forms on charts |
| line bundle | `LineBundle`: cocycle of ratios |
| frame of $L\otimes M^{-1}$ | `LineBundle.Iso` on a refinement |

Open: only `mem_range_algebraMap_of_tmul_eq` (faithfully flat descent of elements).
The descent theorems for frames and sections are not restated.

## Sources
From memory, not opened:
- Stacks Project, tags [01NE](https://stacks.math.columbia.edu/tag/01NE) (points of projective space),
  [023N](https://stacks.math.columbia.edu/tag/023N) (faithfully flat descent).

Seen through search summaries only:
- Cherubini et al., *Projective space in synthetic algebraic geometry*,
  <https://arxiv.org/html/2405.13916v1> (projective space over a local ring as unimodular vectors modulo units).
