# Orbit sums and Iwasawa coordinates

## Original goal
Unfold $\int_{\Gamma\backslash G}\sum_{y}k_y$ to an integral over $S\backslash G$, $S$ the stabiliser, and
write integrals of functions invariant under a unipotent group $N$ in coordinates $g=n\,m\,k$
(for matrices: unipotent, diagonal, orthogonal). Used for Rankin-Selberg style and constant-term
computations.

## What the rewrite does
**Orbit sums.** With domains $E$ for $\Gamma$ and $F$ for $S$: for each $x$ and each index in the orbit
of the block there is exactly one $\gamma$ carrying the index into the block and $x$ into $F$. Tiling
$G$ by $E$ and exchanging sums gives $\int_F\sum_{C}k_y=\int_E\sum_{D}k_y$.

**Iwasawa formula.** As for polar coordinates: translating the point $y=nmk$ costs the factor $w(m)$
of conjugation on $N$; a weight $g$ absorbs it; Tonelli moves all dependence onto
$d(x)=\int g((mn)^{-1}xk)$, which is constant. So $dn\,dm\,dk=d\cdot dx$.

**Unfolding.** $\Gamma$ is the disjoint union of cosets $\delta_d(\Gamma\cap N)$; tiling $N$ by a domain
for $\Gamma\cap N$ gives, for invariant $\varphi\ge0$,
$d\int_E\varphi=\mathrm{vol}(\Gamma\cap N\backslash N)\int\!\!\int w(m)\varphi(mk)$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| equality of laws on $(\Gamma\backslash G)\times D$ and $(S\backslash G)\times C$ | tiling and Fubini for series |
| cutoff sums equal to one | exactly one translate in the domain |
| measure-preserving unfolding in $n,m,k$ | one identity for nonnegative invariant functions |
| Iwasawa formula | same argument (translation, weight, Tonelli), restated |

Open steps: none (no `sorry`). Two original helper lemmas about cutoff sums are replaced by
`existsUnique_smul_mem_block`.

## Sources
None consulted; the unfolding method and Iwasawa integration are classical (from memory: A. Knapp,
*Lie Groups Beyond an Introduction*, Ch. VIII).
