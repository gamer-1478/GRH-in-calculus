# New/Reduction/IntegralTargetForms.lean

## Original goal
Make the target forms a *twisted lattice*: say which target forms are integral (all lifts $\Theta_\vartheta y$, $\vartheta$ prime to $l$, are $l$-integral), identify conjugate norms, and compute volumes. These are the inputs for the Hadamard/integrality squeeze in `MainInequality`.

## What the rewrite does
The twisted lattice is built from explicit matrices (the structure of `Lattices/TwistedLattice`). Fix the basis $b=$ `Module.finBasis ℂ D.targetForms` of the $d_T$ target forms. For a twist $\vartheta$ a form on $Y_m$ has the coordinates `valueCoord` (values at class representatives in the Weyl basis, indexed by `ValueRow ϑ`).

* $\Theta_\vartheta$ is the matrix `thetaMat ϑ` with column $j$ equal to `valueCoord (Θ_ϑ b_j)`; `lift_targetLattice : lift ϑ y = valueCoord (Θ_ϑ y)` (linearity).
* $G_\vartheta=$ `gramT ϑ`, the rational block diagonal Gram matrix `valueMetric` (positive definite, `posDef_gramT`).
* The $\iota$-integral forms are the $\mathcal O_\iota$-combinations of the columns of a matrix `frameT ϑ ι` (block diagonal over classes, the inverse of the matrix of the $p$-adic gauge): `exists_frame` (sorry), `mem_integralForms_iff_frameT`. `integral_frameT` is the original `norm_inner_le_one`: entry $(j,k)$ of $F_{\bar\iota}^* G F_\iota$ is $\langle\varphi_j,\varphi'_k\rangle$ for forms with the columns as coordinates, integral because all class weights are 1 (`valueCoord_surjective`, sorry; `inner_eq_valueCoord`).
* `mem_integralVectors_targetLattice`, `normSqAt_targetLattice` (norm of conjugate = $\sigma$-squared length for `valueMetric`, `normSqAt_eq_coordNormSqAt`), `injective_lift_targetLattice` (`valueCoord_injective`: $\|\varphi\|^2$ is the `valueMetric`-length of the coordinates, so zero coordinates force $\varphi=0$).
* **Volumes.** `volume ϑ = det(Θᴴ G Θ)` is the Gram determinant of the images of $b$ and depends on $b$:
  `volume_targetLattice : volume ϑ = det Gram(b) · chainDeterminant ϑ`, from `det_gram_basis_comp` ($\det(\langle fb_j,fb_k\rangle)=\det\mathrm{Gram}(b)\cdot\det(f^*f)$, via `Matrix.det_mul` and `LinearMap.det_toMatrix`). Only ratios are basis free: `volume_one_div_volume_targetLattice : volume 1 / volume ϑ = chainDeterminant 1 / chainDeterminant ϑ`; `volume_targetLattice_of_orthonormal` recovers the original equation for an orthonormal $b$. `volume_targetLattice_eq_det_gram` is the Gram form: $\det\mathrm{Gram}_{G_\vartheta}(\Theta_\vartheta y)=\det(\Theta_\vartheta^*\Theta_\vartheta)\det\mathrm{Gram}(y)$ for a basis $y$.
* The coordinate model of the earlier version (`coordInner`, `gramOf`, `det_gramOf_square`, `det_gramOf_mul` — square Cauchy–Binet —, `coordLattice`, `coordNormSqAt`) is kept; `coordNormSqAt` is used by `ShortAndEnough`.

| original | rewrite |
|---|---|
| `Space ϑ` (abstract inner product space), `Coord`, `coord`, `inner_eq` | `Row ϑ = ValueRow ϑ`, `Θ ϑ = thetaMat ϑ`, `G ϑ = gramT ϑ` |
| lattice = integral forms | span of columns of `frameT ϑ ι` |
| `volume ϑ = chainDeterminant ϑ` (normDet²) | `volume ϑ = det Gram(b) · chainDeterminant ϑ`; ratio basis free |

Sorries: 2 (`valueCoord_surjective`, `exists_frame`: free orbits, block diagonal gauge matrix). The characters of the lift enter through `D.Θ`/`lastLevelChar` (chosen characters `ChosenChars D` of `Data/LevelAndTwists`); the signatures of those later-chunk objects are used by their original names.

## Sources
Cauchy–Binet / Gram determinant as squared volume: <https://en.wikipedia.org/wiki/Cauchy%E2%80%93Binet_formula>; Cassels, *An Introduction to the Geometry of Numbers*, Ch. 1; Bost 2001, Laurent 1994 (heights).
