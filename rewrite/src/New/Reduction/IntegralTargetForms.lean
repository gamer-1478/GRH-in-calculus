import New.Determinant.Chain.NormOfChain
import New.Reduction.Lattices.TwistedLattice

/-!
# The target forms as a twisted lattice (explicit matrices)

The target forms `D.targetForms` have no evident integral structure, so a target form is called
integral if its lifts are. The maps `Θ_ϑ`, with the inner products, conjugates and integrality of
algebraic forms, make the target a twisted lattice (`New.Data.targetLattice`). Its twists are the
`m`-fold twists `ϑ`, and `ϑ` is allowed at `l` if the norm of its modulus is prime to `l`.

Model (rewrite). Fix the basis `b = Module.finBasis ℂ D.targetForms` of the target forms. For a twist
`ϑ` the coordinates of a form on `Y_m` are its values at class representatives in the Weyl basis
(`valueCoord`, indexed by `D.ValueRow ϑ`). Then
* `Θ_ϑ` is the matrix `thetaMat ϑ = (valueCoord (Θ_ϑ b_j) r)_{r,j}`,
* `G_ϑ` is the positive definite rational Gram matrix `valueMetric`,
* the integral forms at `ι` are the `ι`-integral combinations of the columns of a matrix `frameT ϑ ι`
  (the inverse of the matrix of the `p`-adic gauge, block diagonal over the classes),
* `volume ϑ = det (Θᴴ G Θ)` is a Gram determinant, which equals `det Gram(b) · chainDeterminant ϑ`:
  it depends on the basis, only ratios `volume 1 / volume ϑ` do not.
A form is integral at `ι` when every coordinate lies in the valuation ring `ι.integers`
(`coordLattice`); the Gram determinant of a family is multiplied by `|det T|²` under a square change
of coordinates `T` (`det_gramOf_mul`, the square case of Cauchy–Binet).

Notions from other files:
* `New.TwistedLattice`: matrices `Θ_ϑ`, `G_ϑ` and integral frames for every twist.
* `New.Data.targetForms`: the target forms, the good forms on the space `Y_0`.
* `New.Data.TameChar`: an automorphic character `ϑ` of `U(1)` of weight `0` whose tame part is
  supported on a finite set `Q` of places, its modulus.
* `New.Data.MFoldTwist`: a twist `ϑ` whose tame part `ψ` has `ψ_w^n ≠ 1` for `w ∈ Q`, `1 ≤ n ≤ m`.
* `New.Data.Θ`: the chain of `m` lifts with twist `ϑ`, from the target forms to forms on `Y_m`
  (the chosen characters `ChosenChars D` of `Data/LevelAndTwists` enter through the lift characters).
* `New.Data.lastResidueLevel`: the group of reductions that cuts out the level of the forms on
  `Y_m`.
* `New.LevelPlaces.LevelForm.integralForms`: the forms integral at an embedding `ℂ → ℂ_l`.
-/

noncomputable section

namespace New

open Matrix

/-! ### The coordinate model -/

section Coordinates

variable {Coord : Type} [Fintype Coord] [DecidableEq Coord]

/-- Hermitian form on coordinate vectors with Gram matrix `G`: `⟨u, v⟩ = ∑_{c,c'} conj(u c) G c c' v c'`. -/
def coordInner (G : Matrix Coord Coord ℂ) (u v : Coord → ℂ) : ℂ :=
  ∑ c, ∑ c', star (u c) * G c c' * v c'

lemma coordInner_eq_dotProduct (G : Matrix Coord Coord ℂ) (u v : Coord → ℂ) :
    coordInner G u v = star u ⬝ᵥ (G *ᵥ v) := by
  simp [coordInner, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- The Gram matrix `Yᴴ G Y` of the family of columns of `Y`. -/
def gramOf (G : Matrix Coord Coord ℂ) {n : ℕ} (Y : Matrix Coord (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := Yᴴ * G * Y

/-- Entry `(i, j)` of the Gram matrix is the inner product of columns `i` and `j`. -/
lemma gramOf_apply (G : Matrix Coord Coord ℂ) {n : ℕ} (Y : Matrix Coord (Fin n) ℂ) (i j : Fin n) :
    gramOf G Y i j = coordInner G (fun c ↦ Y c i) (fun c ↦ Y c j) := by
  simp [gramOf, coordInner, Matrix.mul_apply, Finset.sum_mul, mul_assoc, Matrix.conjTranspose_apply,
    Finset.sum_comm]

/-- Square Cauchy–Binet: for `n × n` coordinates `Y` (a basis), `det (Yᴴ G Y) = |det Y|² det G`.
A volume squared is `|det|²` times the Gram determinant. -/
lemma det_gramOf_square {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (Y : Matrix (Fin n) (Fin n) ℂ) :
    (gramOf G Y).det = star Y.det * G.det * Y.det := by
  simp [gramOf, Matrix.det_mul, Matrix.det_conjTranspose, mul_assoc, mul_comm, mul_left_comm]

/-- A change of coordinates `T` multiplies Gram determinants by `|det T|²`: for a square `T` and
square `Y`, `det Gram(T Y) = |det T|² det Gram(Y)` (volume scaling of a linear map). -/
lemma det_gramOf_mul {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (T Y : Matrix (Fin n) (Fin n) ℂ) :
    (gramOf G (T * Y)).det = (star T.det * T.det) * (gramOf G Y).det := by
  have : gramOf G (T * Y) = Yᴴ * (Tᴴ * G * T) * Y := by
    simp [gramOf, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [this, Matrix.det_mul, Matrix.det_mul, gramOf, Matrix.det_mul, Matrix.det_mul]
  simp [Matrix.det_conjTranspose]
  ring

/-- The lattice of integral coordinate vectors at an `l`-adic place: all coordinates in the
valuation ring `ι.integers`. -/
def coordLattice (ι : PrimePadicIso) : Submodule ι.integers (Coord → ℂ) where
  carrier := {v | ∀ c, v c ∈ ι.integers}
  add_mem' := fun ha hb c ↦ (ι.integers).add_mem (ha c) (hb c)
  zero_mem' := fun _ ↦ (ι.integers).zero_mem
  smul_mem' := fun r _ hv c ↦ (ι.integers).mul_mem r.2 (hv c)

lemma mem_coordLattice {ι : PrimePadicIso} {v : Coord → ℂ} :
    v ∈ coordLattice ι ↔ ∀ c, ‖ι.iso (v c)‖ ≤ 1 := Iff.rfl

/-- Squared length of the conjugate `σ v` of a coordinate vector, `σ ∈ Aut ℂ`. -/
def coordNormSqAt (G : Matrix Coord Coord ℚ) (σ : ℂ ≃+* ℂ) (v : Coord → ℂ) : ℝ :=
  (coordInner (G.map (Rat.cast : ℚ → ℂ)) (σ ∘ v) (σ ∘ v)).re

end Coordinates

/-- Gram determinant of the images of a basis: for a linear map `f` between finite-dimensional
hermitian spaces, `det Gram(f b) = det Gram(b) · det (f* f)`. The matrix `(⟨f b_j, f b_k⟩)` is the
product of `Gram(b)` and the matrix of `f* f` in the basis `b`. -/
lemma det_gram_basis_comp {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [FiniteDimensional ℂ X] [FiniteDimensional ℂ Y]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ X) (f : X →ₗ[ℂ] Y) :
    (Matrix.of fun j k ↦ inner ℂ (f (b j)) (f (b k))).det =
      (Matrix.of fun j k ↦ inner ℂ (b j) (b k)).det * (LinearMap.adjoint f ∘ₗ f).det := by
  have h : (Matrix.of fun j k ↦ inner ℂ (f (b j)) (f (b k))) =
      (Matrix.of fun j k ↦ inner ℂ (b j) (b k)) *
        LinearMap.toMatrix b b (LinearMap.adjoint f ∘ₗ f) := by
    ext j k
    rw [Matrix.mul_apply]
    have h1 : inner ℂ (f (b j)) (f (b k)) = inner ℂ (b j) ((LinearMap.adjoint f ∘ₗ f) (b k)) := by
      simp [LinearMap.adjoint_inner_right]
    rw [Matrix.of_apply, h1]
    conv_lhs => rw [← b.sum_repr ((LinearMap.adjoint f ∘ₗ f) (b k))]
    simp [inner_sum, inner_smul_right, LinearMap.toMatrix_apply, mul_comm]
  rw [h, Matrix.det_mul, LinearMap.det_toMatrix]

end New


namespace New.Data

open LevelPlaces.LevelForm Module

variable {P : Parameters}

/-- The level cut out by `lastResidueLevel ϑ` lies in the chosen level: it is `1` at every chosen place. -/
lemma levelOf_lastResidueLevel_le_chosenLevel {D : Data P} (ϑ : D.TameChar) :
    levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ) ≤ D.chosenLevel := by
  refine Subgroup.map_mono fun k hk ↦ ?_
  rw [Subgroup.mem_comap, Subgroup.mem_bot]
  funext w
  exact eq_one_of_mem_lastResidueLevel ϑ hk w

/-- The level is small: every stabiliser `Γ ∩ g K g⁻¹` is trivial, so the class sums have weight `1`
(no division by automorphism counts) and the coordinate Gram matrix is the Weyl metric itself. -/
lemma classAut_lastResidueLevel_eq_bot {D : Data P} (ϑ : D.TameChar) (g : Gf D.E (D.Y D.m)) :
    classAut stdRatPoints (levelOf (D.levelPlaces ϑ).placeAt (lastResidueLevel ϑ)) g = ⊥ :=
  D.classAut_eq_bot_of_le_chosenLevel (levelOf_lastResidueLevel_le_chosenLevel ϑ)
    (by linarith [D.card_Y_le le_rfl]) g

variable (D : Data P)

/-! ### Coordinates of the lifts: the explicit matrices -/

/-- The space of forms on `Y_m` that receives the lift `Θ_ϑ` (level `lastResidueLevel ϑ`). -/
abbrev FormSpace (ϑ : D.MFoldTwist) :=
  (D.levelPlaces ϑ.toTameChar).LevelForm (lastResidueLevel ϑ.toTameChar)
    (lastLevelChar ϑ.toTameChar) D.columnsY (D.lastEntry D.m)

/-- The coordinate labels of a form for the twist `ϑ`: pairs (class, index of the Weyl basis). -/
abbrev ValueRow (ϑ : D.MFoldTwist) := ValueIndex (lastResidueLevel ϑ.toTameChar) D.columnsY

/-- The basis of the target forms in which the matrices are written. -/
abbrev targetBasis : Module.Basis (Fin (finrank ℂ D.targetForms)) ℂ D.targetForms :=
  Module.finBasis ℂ D.targetForms

/-- The matrix `Θ_ϑ`: column `j` is the coordinate vector `valueCoord (Θ_ϑ b_j)`. -/
def thetaMat (ϑ : D.MFoldTwist) : Matrix (D.ValueRow ϑ) (Fin (finrank ℂ D.targetForms)) ℂ :=
  Matrix.of fun r j ↦ valueCoord (D.Θ ϑ (D.targetBasis j)) r

/-- The Gram matrix `G_ϑ` of the hermitian form on the coordinates: the block diagonal rational
matrix `valueMetric` (one Weyl Gram block per class). -/
def gramT (ϑ : D.MFoldTwist) : Matrix (D.ValueRow ϑ) (D.ValueRow ϑ) ℂ :=
  (valueMetric (lastResidueLevel ϑ.toTameChar) D.columnsY).map (Rat.cast : ℚ → ℂ)

lemma posDef_gramT (ϑ : D.MFoldTwist) : (D.gramT ϑ).PosDef := posDef_valueMetric

/-- Coordinates are injective: a form is determined by its values at class representatives
(⟨φ, φ⟩ is the `valueMetric`-norm of the coordinates, since all stabilisers are trivial). -/
lemma valueCoord_injective (ϑ : D.MFoldTwist) {φ ψ : D.FormSpace ϑ}
    (h : valueCoord φ = valueCoord ψ) : φ = ψ := by
  have h0 : valueCoord (φ - ψ) = 0 := by rw [map_sub, h, sub_self]
  have h1 := inner_eq_valueCoord (classAut_lastResidueLevel_eq_bot ϑ.toTameChar) (φ - ψ) (φ - ψ)
  rw [h0] at h1
  have h2 : inner ℂ (φ - ψ) (φ - ψ) = (0 : ℂ) := by rw [h1]; simp
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)

/-- Every coordinate vector is the coordinate vector of a form: define the form on each orbit
`Γ g_c K` by equivariance (the orbits are free, so this is well defined). -/
lemma valueCoord_surjective (ϑ : D.MFoldTwist) (c : D.ValueRow ϑ → ℂ) :
    ∃ φ : D.FormSpace ϑ, valueCoord φ = c := by
  sorry -- free classes: `φ (γ g_c k) := ρ (γ) c_c`, automorphy by `classAut = ⊥`

/-- **Integral frame.** The forms integral at `ι` (all `weylGauge`s at most `1`) are the forms whose
coordinates lie in the `ι`-integral span of the columns of a matrix `F`: at each class representative
the gauge is `‖ι (M_c ξ)‖` for an invertible matrix `M_c`, and `F = diag (M_c⁻¹)`. -/
lemma exists_frame (ϑ : D.MFoldTwist) (ι : PrimePadicIso) :
    ∃ F : Matrix (D.ValueRow ϑ) (D.ValueRow ϑ) ℂ, ∀ φ : D.FormSpace ϑ,
      φ ∈ integralForms ι.place ↔
        valueCoord φ ∈ Submodule.span ι.integers (Set.range fun j i ↦ F i j) := by
  sorry -- `weylGauge` at the representative `g_c` is `‖ι (M_c ξ)‖`, `M_c` invertible; block diagonal

/-- The chosen integral frame at `ι`. -/
def frameT (ϑ : D.MFoldTwist) (ι : PrimePadicIso) : Matrix (D.ValueRow ϑ) (D.ValueRow ϑ) ℂ :=
  (D.exists_frame ϑ ι).choose

lemma mem_integralForms_iff_frameT (ϑ : D.MFoldTwist) (ι : PrimePadicIso) (φ : D.FormSpace ϑ) :
    φ ∈ integralForms ι.place ↔
      valueCoord φ ∈ Submodule.span ι.integers (Set.range fun j i ↦ D.frameT ϑ ι i j) :=
  (D.exists_frame ϑ ι).choose_spec φ

/-- The frame matrices pair integrally: `(frame ῑ)ᴴ G frame ι` has `ι`-integral entries for the
twists allowed at `l`. Entry `(j, k)` is `⟨φ_j, φ'_k⟩` for the forms `φ_j`, `φ'_k` with the columns
of the frames as coordinates, and `⟨φ, φ'⟩` is integral because all class weights are `1`. -/
lemma integral_frameT {ϑ : D.MFoldTwist} (ι : PrimePadicIso) (hϑ : Nat.Coprime ι.prime ϑ.normQ)
    (j k : D.ValueRow ϑ) :
    ‖ι.iso (((D.frameT ϑ ι.conj)ᴴ * D.gramT ϑ * D.frameT ϑ ι) j k)‖ ≤ 1 := by
  obtain ⟨φ, hφ⟩ := D.valueCoord_surjective ϑ (fun i ↦ D.frameT ϑ ι.conj i j)
  obtain ⟨φ', hφ'⟩ := D.valueCoord_surjective ϑ (fun i ↦ D.frameT ϑ ι i k)
  have hφmem : φ ∈ integralForms ι.conj.place :=
    (D.mem_integralForms_iff_frameT ϑ ι.conj φ).2
      (by rw [hφ]; exact Submodule.subset_span ⟨j, rfl⟩)
  have hφ'mem : φ' ∈ integralForms ι.place :=
    (D.mem_integralForms_iff_frameT ϑ ι φ').2
      (by rw [hφ']; exact Submodule.subset_span ⟨k, rfl⟩)
  have hentry : ((D.frameT ϑ ι.conj)ᴴ * D.gramT ϑ * D.frameT ϑ ι) j k = inner ℂ φ φ' := by
    rw [inner_eq_valueCoord (classAut_lastResidueLevel_eq_bot ϑ.toTameChar), hφ, hφ']
    simp [gramT, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_comm, mul_assoc]
  have hconj : φ ∈ integralForms ⟨ι.place.ιₚ.comp (starRingEnd ℂ)⟩ := hφmem
  have hcard (g : Gf D.E (D.Y D.m)) : Nat.card (classAut stdRatPoints
      (levelOf (D.levelPlaces ϑ.toTameChar).placeAt (lastResidueLevel ϑ.toTameChar)) g) ∣ 1 := by
    rw [classAut_lastResidueLevel_eq_bot, Subgroup.card_bot]
  have hb : ‖ι.place.ιₚ ((1 : ℕ) • inner ℂ φ φ')‖ ≤ 1 :=
    norm_nsmul_inner_le_one φ φ' ι.place hcard hconj hφ'mem
  rw [hentry]
  rwa [one_nsmul, ι.norm_place] at hb

/-- The target forms as a twisted lattice with explicit matrices: `Θ_ϑ = thetaMat ϑ`,
`G_ϑ = gramT ϑ` (the `valueMetric` Gram matrix), integral frames `frameT ϑ ι`; twists are the
`m`-fold twists, and `ϑ` is allowed at `l` if the norm `ϑ.normQ` of its modulus is prime to `l`. -/
def targetLattice : TwistedLattice D.targetForms D.MFoldTwist where
  N := finrank ℂ D.targetForms
  basis := D.targetBasis
  Row := D.ValueRow
  fintypeRow := fun _ ↦ inferInstance
  decEqRow := fun _ ↦ Classical.decEq _
  Θ := D.thetaMat
  G := D.gramT
  posDef_G := D.posDef_gramT
  IsAllowed (l : ℕ) (ϑ : D.MFoldTwist) := l.Coprime ϑ.normQ
  frame := D.frameT
  integral_frame := fun ι hϑ j k ↦ D.integral_frameT ι hϑ j k
  gramMatrix := valueMetric (lastResidueLevel (1 : D.MFoldTwist).toTameChar) D.columnsY
  G_one := rfl

/-- The lift of the lattice is the coordinate vector of `Θ_ϑ y`: `Θ_ϑ` applied to the coordinates of
`y` in the basis `b` is `valueCoord (Θ_ϑ y)` by linearity. -/
lemma lift_targetLattice (ϑ : D.MFoldTwist) (y : D.targetForms) :
    D.targetLattice.lift ϑ y = valueCoord (D.Θ ϑ y) := by
  conv_rhs => rw [← D.targetBasis.sum_repr y]
  funext r
  simp [TwistedLattice.lift, targetLattice, thetaMat, Matrix.mulVec, dotProduct, map_sum,
    map_smul, mul_comm]

/-- `normSqAt` is the squared length for `valueMetric` of the conjugate coordinates of `Θ_1 y`. -/
lemma normSqAt_eq_coordNormSqAt (y : D.targetForms) (σ : ℂ ≃+* ℂ) :
    D.targetLattice.normSqAt y σ =
      coordNormSqAt D.targetLattice.gramMatrix σ (D.targetLattice.lift 1 y) := by
  simp [TwistedLattice.normSqAt, TwistedLattice.conjCoord, coordNormSqAt, coordInner_eq_dotProduct]

variable {D} in
/-- A target form is integral at `ι` iff all its lifts `Θ_ϑ y` (twists prime to `l`) are integral:
`Θ_ϑ y` has coordinates in the span of the columns of the frame. -/
lemma mem_integralVectors_targetLattice {ι : PrimePadicIso} {y : D.targetForms} :
    y ∈ D.targetLattice.integralVectors ι ↔
      ∀ ϑ : D.MFoldTwist, Nat.Coprime ι.prime ϑ.normQ → D.Θ ϑ y ∈ integralForms ι.place := by
  rw [TwistedLattice.mem_integralVectors]
  constructor
  · intro h ϑ hϑ
    have := h ϑ hϑ
    rw [D.lift_targetLattice] at this
    exact (D.mem_integralForms_iff_frameT ϑ ι _).2 this
  · intro h ϑ hϑ
    rw [D.lift_targetLattice]
    exact (D.mem_integralForms_iff_frameT ϑ ι _).1 (h ϑ hϑ)

variable {D} in
/-- Conjugate norm of a target form in the lattice equals the conjugate norm of its trivial-twist
lift; in coordinates this is `coordNormSqAt valueMetric σ (valueCoord (Θ₁ y))`, because all
stabilisers are trivial (class weights are `1`). -/
lemma normSqAt_targetLattice (y : D.targetForms) (σ : ℂ ≃+* ℂ) :
    D.targetLattice.normSqAt y σ = (D.Θ 1 y).normSqAt σ := by
  rw [normSqAt_eq_re_valueCoord (classAut_lastResidueLevel_eq_bot _) σ (D.Θ 1 y)]
  simp only [TwistedLattice.normSqAt, TwistedLattice.conjCoord, D.lift_targetLattice] <;> rfl

variable {D} in
/-- The lift `Θ_ϑ` is injective on target forms (it is a lower chain followed by the inclusion,
followed by the injective coordinate map). -/
lemma injective_lift_targetLattice (ϑ : D.MFoldTwist) :
    Function.Injective (D.targetLattice.lift ϑ) := by
  intro y z h
  rw [D.lift_targetLattice, D.lift_targetLattice] at h
  have hΘ : Function.Injective (D.lowerChainAtLevel ϑ ∘ D.targetForms.subtype) :=
    (D.lowerChainAtLevel_injective ϑ).comp D.targetForms.injective_subtype
  exact hΘ (D.valueCoord_injective ϑ h)

/-! ### Volumes -/

/-- The volume `chainDeterminant ϑ = det (Θ_ϑ* Θ_ϑ)` is the determinant of the endomorphism
`Θ_ϑ* Θ_ϑ` of the target forms. -/
lemma chainDeterminant_eq_det_adjoint_comp (ϑ : D.MFoldTwist) :
    D.chainDeterminant ϑ = (LinearMap.adjoint (D.Θ ϑ) ∘ₗ D.Θ ϑ).det := by
  simpa [chainDeterminant] using (D.Θ ϑ).normDet_sq

/-- The Gram matrix of a family of target forms `y` under the lift `Θ_ϑ` is the matrix of inner
products `⟨Θ_ϑ y_i, Θ_ϑ y_k⟩` (since all class weights are `1`). -/
lemma formGram_lift_eq_inner (ϑ : D.MFoldTwist) {S : Type} (y : S → D.targetForms) :
    formGram (D.targetLattice.G ϑ) (D.targetLattice.lift ϑ ∘ y) =
      Matrix.of fun i k ↦ inner ℂ (D.Θ ϑ (y i)) (D.Θ ϑ (y k)) := by
  ext i k
  simp only [formGram, Matrix.of_apply, Function.comp_apply, D.lift_targetLattice]
  exact (inner_eq_valueCoord (classAut_lastResidueLevel_eq_bot ϑ.toTameChar) _ _).symm

/-- The Gram matrix `(⟨b_i, b_k⟩)` of the fixed basis of the target forms. -/
def targetGram : Matrix (Fin (finrank ℂ D.targetForms)) (Fin (finrank ℂ D.targetForms)) ℂ :=
  Matrix.of fun i k ↦ inner ℂ (D.targetBasis i) (D.targetBasis k)

variable {D} in
/-- **Volume.** `volume ϑ = det (Θ_ϑᴴ G_ϑ Θ_ϑ)` is the Gram determinant of the images of the basis
`b`, hence `det Gram(b) · chainDeterminant ϑ`. It depends on the basis; the basis-free statement is
`volume_one_div_volume_targetLattice`. -/
lemma volume_targetLattice (ϑ : D.MFoldTwist) :
    D.targetLattice.volume ϑ = D.targetGram.det * D.chainDeterminant ϑ := by
  have hcols : cols (D.targetLattice.lift ϑ ∘ D.targetBasis) = D.thetaMat ϑ := by
    ext r k
    simp [cols, D.lift_targetLattice, thetaMat]
  have h1 : D.targetLattice.volume ϑ =
      (formGram (D.targetLattice.G ϑ) (D.targetLattice.lift ϑ ∘ D.targetBasis)).det := by
    rw [formGram_eq_cols, hcols]; rfl
  rw [h1, D.formGram_lift_eq_inner, det_gram_basis_comp D.targetBasis (D.Θ ϑ),
    D.chainDeterminant_eq_det_adjoint_comp] <;> rfl

variable {D} in
/-- **Basis-free volume ratio.** `Z(1) / Z(ϑ)` is the same for the lattice volumes `det(Θᴴ G Θ)` and
for the chain determinants `det(Θ* Θ)`: the Gram determinant of the basis cancels. This is the form
in which the volume enters `covolume_add_index_nonneg` (the hypothesis `hZ`). -/
lemma volume_one_div_volume_targetLattice (ϑ : D.MFoldTwist) :
    D.targetLattice.volume 1 / D.targetLattice.volume ϑ =
      D.chainDeterminant 1 / D.chainDeterminant ϑ := by
  have h1 : D.targetLattice.volume 1 ≠ 0 :=
    TwistedLattice.volume_ne_zero (D.injective_lift_targetLattice 1)
  rw [volume_targetLattice (D := D) 1] at h1
  have hg : D.targetGram.det ≠ 0 := left_ne_zero_of_mul h1
  rw [volume_targetLattice (D := D) 1, volume_targetLattice (D := D) ϑ]
  exact mul_div_mul_left _ _ hg

variable {D} in
/-- The volume is the chain determinant up to the Gram determinant of the basis (see
`volume_targetLattice`); in particular `volume_targetLattice` replaces the original identity
`volume ϑ = chainDeterminant ϑ`, which holds for an orthonormal basis `b`. -/
lemma volume_targetLattice_of_orthonormal (ϑ : D.MFoldTwist)
    (hb : D.targetGram = 1) : D.targetLattice.volume ϑ = D.chainDeterminant ϑ := by
  rw [volume_targetLattice, hb, Matrix.det_one, one_mul]

variable {D} in
/-- **Volume = Gram determinant.** For a basis `y` of the target forms, the Gram determinant of the
lifts (for the hermitian form `G_ϑ`) is the chain determinant times the Gram determinant of `y`:
`det Gram(Θ_ϑ y) = det (Θ_ϑ* Θ_ϑ) · det Gram(y)`. -/
lemma volume_targetLattice_eq_det_gram (ϑ : D.MFoldTwist) {n : ℕ} (y : Fin n → D.targetForms)
    (hy : LinearIndependent ℂ y) (hn : n = Module.finrank ℂ D.targetForms) :
    (formGram (D.targetLattice.G ϑ) (D.targetLattice.lift ϑ ∘ y)).det =
      D.chainDeterminant ϑ * (Matrix.of fun i j ↦ inner ℂ (y i) (y j)).det := by
  subst hn
  let bb : Module.Basis (Fin (Module.finrank ℂ D.targetForms)) ℂ D.targetForms :=
    basisOfLinearIndependentOfCardEqFinrank hy (by simp)
  have hbb : ∀ i, bb i = y i := fun i ↦ by simp [bb]
  rw [D.formGram_lift_eq_inner]
  have := det_gram_basis_comp bb (D.Θ ϑ)
  simp only [hbb] at this
  rw [this, D.chainDeterminant_eq_det_adjoint_comp, mul_comm]

end New.Data

end
