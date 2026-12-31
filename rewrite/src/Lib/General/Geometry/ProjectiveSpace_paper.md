# Projective space, linear systems, Segre and Veronese

## Original goal
The original file built projective space with its bundle $\mathcal O(1)$, homogeneous coordinates,
linear systems and projective embeddings, and showed that tensor products and powers of embeddings
are again embeddings. Abelian varieties and moduli spaces in the later proof are all described
through such embeddings.

## What the rewrite does
Projective space is $\{v\ne0\}/\text{units}$. $\mathcal O(1)$ has charts $x_i\ne0$ and cocycle
$x_j/x_i$. A **linear system** on a cocycle $(h_i,g_{ij})$ is a table $c_{ij}$ of ratios, defined on
all of chart $i$ (think $x_j/x_i$), with $c_{ii}=1$, $c_{ij}=c_{il}c_{lj}$, $c_{ij}=g_{ij}$ on
overlaps, and $h_j$ invertible iff $c_{ij}$ is. It **separates points** if $c_{i\cdot}(a)=c_{i\cdot}(b)$
forces $a,b$ proportional.

Results, with the main step:
- homogeneous coordinates of a point are any row $c_{i\cdot}$; separating systems recover the point;
- $c_{ij}$ are sections of $L$;
- $\mathcal O(1)$ separates: $b=(b_i/a_i)\,a$;
- a finite linear system gives a morphism to projective space with tuples
  $t_{ij}=c_{ij}\prod_l \mathrm{den}(c_{il})$, and $L$ is the pull-back of $\mathcal O(1)$;
- tensor product of a family: $\prod_a g^{(a)}_{i_aj_a}$; its class is the sum of the classes;
  products of linear systems are linear systems;
- **Veronese**: $L^{\otimes m}$ (all degree $m$ monomials) embeds if $L$ does, because changing one
  entry of the multi-index $(i,\dots,i)$ to $j$ gives back $c_{ij}$;
- **Segre**: $V\times W$ is the set of rank one matrices $w_{ab}=v_av'_b$ cut out by $2\times2$
  minors and the equations on columns and rows; both projections are morphisms. Finitely many factors
  give rank one tensors.

## Original vs. rewrite

| original | rewrite |
|---|---|
| `Proj ℤ[X]` | `ProjSpace k ι` (no equations) |
| $\mathcal O(1)$ | `hyperplaneBundle`, cocycle $x_j/x_i$ |
| `IsLinearSystem` | existence of the table `LinearSystem` |
| `IsProjEmbedding L s` (proper over a base) | `Separates`; properness is automatic |
| fibre product / Segre | `ProjVar.prod`, `ProjVar.pi` (rank one) |

Open (2 sorries): unpacking the equations of `prod` (`isSol_prod`); points of the finite product
(`isPoint_pi_iff`).

## Sources
From memory, not opened: Hartshorne, *Algebraic Geometry*, II.7 (linear systems) and Ex. I.2.14
(Segre); Stacks Project, tag [01NE](https://stacks.math.columbia.edu/tag/01NE).
Search summary only: <https://arxiv.org/html/2405.13916v1>.
