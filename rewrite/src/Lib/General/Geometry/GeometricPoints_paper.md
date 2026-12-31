# Geometric points, density and irreducibility

## Original goal
The file collected facts that let one argue on complex points: nonempty fibres contain points over
algebraically closed fields; points dense in the fibres over dense base points are dense; abelian
varieties are integral and have constant dimension; smooth points are dense; products of separating
families are separating.

## What the rewrite does
Points are solutions of polynomial equations.

1. **Geometric points.** If $\{F=0,\ H\ne0\}$ has a point over an extension of $k=\bar k$, then
   $H\notin\sqrt{(F)}$, so by the Nullstellensatz it has a point over $k$. Applied to
   $g_j(x)=t_j$ this gives points in nonempty fibres.
2. **Fibres.** For an open map $p$, a set dense in every fibre over a dense set is dense.
3. **Products.** If polynomials vanishing on $D$ vanish on $X$, and likewise for $E\subset Y$, then the
   same holds for $D\times E\subset X\times Y$: freeze one block of variables at a time.
4. **Translations.** In a group, a translation-invariant property holding somewhere holds everywhere.
5. **Irreducibility.** If $V=u(\mathbb C^g)$ for an entire map $u$ and $pq=0$ on $V$, then where
   $p(u(z))\ne0$ we have $q(u(z))=0$ on a neighbourhood, hence everywhere by the identity theorem.
6. **Smooth points.** If $F$ is irreducible and $\nabla F=0$ on $\{F=0\}$, then $F\mid\partial_iF$ for
   all $i$, impossible by degree. So some zero of $F$ has $\nabla F\ne0$.
7. **Specialisation** $s\rightsquigarrow t$: every polynomial vanishing at $s$ vanishes at $t$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| $k$-point of a locally closed set | Nullstellensatz |
| universally open morphism | open map of topological spaces |
| reduced fibre product, separating family | polynomials vanishing on a product (`IsZeroDense`) |
| abelian scheme is integral | analytic uniformisation and identity theorem |
| density of the smooth locus | a smooth point on an irreducible hypersurface |
| relative dimension of group schemes | translation invariance |

Open step (1 sorry): the degree argument in step 6. Step 6 covers hypersurfaces only, which is weaker
than the original statement for flat families; Zariski density of the smooth points then follows from
step 5 for uniformised varieties but is not stated.

## Sources
- Hilbert's Nullstellensatz, as in Mathlib (`MvPolynomial.vanishingIdeal_zeroLocus_eq_radical`).
- D. Mumford, *Abelian Varieties*, ch. I (complex tori; from memory, not opened).
