import Lib.General.LinearAlgebra.GramDeterminant
import New.Reduction.Lattices.Colength
import New.Reduction.Lattices.Heights

/-!
# Twisted lattices as explicit matrices

Model: `V` has coordinates `c(y) ∈ ℂ^N`; for each twist `ξ` there is a matrix `Θ_ξ` and a positive
hermitian matrix `G_ξ`; the `ι`-integral vectors for `ξ` are the combinations, with `l`-integral
coefficients, of the columns of a matrix `frame ξ ι`.  The trivial twist has a rational `G_1`.
`Gram(w) = det (w_i* G w_k)` is a squared volume, `Z(ξ) = det (Θ_ξ* G_ξ Θ_ξ)` the squared volume
factor of `Θ_ξ`, and `Gram_ξ(basis) = Z(ξ) · |det C|²` for the coordinate matrix `C`.

The main theorem `covolume_add_index_nonneg` is: (size at infinity) + (denominators at the primes)
`≥ 0` for the nonzero number `Gram_1`, by the product formula.
-/

noncomputable section

namespace New

open Finset Matrix Module Real Submodule ComplexOrder

namespace PrimePadicIso

variable (ι : PrimePadicIso)

/-- The embedding `ῑ z = ι z̄`. -/
abbrev conj : PrimePadicIso := ⟨ι.prime, starRingAut.trans ι.iso⟩

/-- The embedding `ℂ → ℂ_l` given by `ι`. -/
abbrev place : PadicPlace ι.prime := ⟨complexToCp ι.iso⟩

/-- The complex numbers that are `l`-integral under `ι`: `‖ι x‖ ≤ 1`. -/
def integers : ValuationSubring ℂ where
  carrier := {x | ‖ι.iso x‖ ≤ 1}
  mul_mem' ha hb := by
    simp only [Set.mem_setOf_eq, map_mul, norm_mul] at ha hb ⊢
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' ha hb := by
    simp only [Set.mem_setOf_eq, map_add] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_setOf_eq, map_inv₀, norm_inv]
    rcases le_or_gt ‖ι.iso x‖ 1 with h | h
    exacts [Or.inl h, Or.inr (inv_le_one_of_one_le₀ h.le)]

lemma mem_integers {x : ℂ} : x ∈ ι.integers ↔ ‖ι.iso x‖ ≤ 1 := Iff.rfl

lemma conj_snd_apply (z : ℂ) : ι.conj.iso z = ι.iso (starRingEnd ℂ z) := rfl

lemma norm_place (x : ℂ) : ‖ι.place.ιₚ x‖ = ‖ι.iso x‖ := norm_algebraMap' ℂ_[ι.prime] (ι.iso x)

/-- If `x` divides `l ^ j` among the `l`-integers then `x` is at most `j` times divisible by `l`. -/
lemma inv_pow_le_norm_of_dvd {x : ι.integers} {j : ℕ} (hx : x ∣ ((ι.prime : ℕ) : ι.integers) ^ j) :
    (((ι.prime : ℕ) : ℝ) ^ j)⁻¹ ≤ ‖ι.iso (x : ℂ)‖ := by
  obtain ⟨c, hc⟩ := hx
  have hC : ((ι.prime : ℕ) : ℂ) ^ j = (x : ℂ) * (c : ℂ) := by
    simpa using congrArg (fun t : ι.integers ↦ (t : ℂ)) hc
  have hl : ‖((ι.prime : ℕ) : PadicAlgCl ι.prime)‖ = (((ι.prime : ℕ)) : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[ι.prime] (PadicAlgCl ι.prime)), PadicAlgCl.norm_extends,
      Padic.norm_p]
  have h := congrArg (fun t ↦ ‖ι.iso t‖) hC
  simp only [map_pow, map_natCast, map_mul, norm_pow, norm_mul, hl, inv_pow] at h
  rw [h]
  exact mul_le_of_le_one_right (norm_nonneg _) c.2

/-- `u` carries the family `y` into `M` losing at most `a` powers of `l`: the combinations
`∑ u_ik y_k` lie in `M` and `‖ι (det u)‖ ≥ l^{-a}`. -/
structure Carries {S W : Type} [Fintype S] [DecidableEq S] [AddCommGroup W] [Module ι.integers W]
    (u : Matrix S S ι.integers) (y : S → W) (M : Submodule ι.integers W) (a : ℝ) : Prop where
  le_norm_det : ((ι.prime : ℕ) : ℝ) ^ (-a) ≤ ‖ι.iso (u.det : ℂ)‖
  sum_smul_mem (i : S) : ∑ k : S, u i k • y k ∈ M

/-- Block diagonal matrices: losses add. -/
lemma Carries.fromBlocks {ι : PrimePadicIso} {S S' W : Type} [Fintype S] [Fintype S']
    [DecidableEq S] [DecidableEq S'] [AddCommGroup W] [Module ι.integers W]
    {M : Submodule ι.integers W} {u : Matrix S S ι.integers} {u' : Matrix S' S' ι.integers}
    {y : S → W} {y' : S' → W} {a a' : ℝ}
    (hu : ι.Carries u y M a) (hu' : ι.Carries u' y' M a') :
    ι.Carries (Matrix.fromBlocks u 0 0 u') (Sum.elim y y') M (a + a') := by
  refine ⟨?_, ?_⟩
  · rw [det_fromBlocks_zero₂₁, neg_add, rpow_add (mod_cast ι.prime.prop.pos), MulMemClass.coe_mul,
      map_mul, norm_mul]
    exact mul_le_mul hu.le_norm_det hu'.le_norm_det (by positivity) (norm_nonneg _)
  · rintro (i | i)
    · simpa [Fintype.sum_sum_type] using hu.sum_smul_mem i
    · simpa [Fintype.sum_sum_type] using hu'.sum_smul_mem i

end PrimePadicIso

/-- The conjugate automorphism `σ' z = conj (σ (conj z))`. -/
abbrev conjAut (σ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := (starRingAut.trans σ).trans starRingAut

/-! ### Families of vectors as matrices -/

/-- The matrix whose `k`-th column is `φ k`. -/
def cols {I S : Type} (φ : S → I → ℂ) : Matrix I S ℂ := of fun r k ↦ φ k r

lemma formGram_eq_cols {I S : Type} [Fintype I] (G : Matrix I I ℂ) (φ : S → I → ℂ) :
    formGram G φ = (cols φ)ᴴ * G * cols φ := by
  rw [Matrix.mul_assoc]
  ext i k
  simp [formGram, cols, mul_apply, dotProduct, mulVec]

lemma cols_sum_smul {I S : Type} [Fintype S] (u : Matrix S S ℂ) (φ : S → I → ℂ) :
    cols (fun i ↦ ∑ k, u i k • φ k) = cols φ * uᵀ := by
  ext r i
  simp [cols, mul_apply, mul_comm]

/-! ### The structure -/

/-- Matrices `Θ_ξ`, hermitian forms `G_ξ`, and integral frames, for every twist `ξ`. -/
structure TwistedLattice (V T : Type) [AddCommGroup V] [Module ℂ V] [One T] where
  /-- Dimension of `V`. -/
  N : ℕ
  /-- Coordinates on `V`. -/
  basis : Module.Basis (Fin N) ℂ V
  /-- Coordinate labels of the space of the twist `ξ`. -/
  Row : T → Type
  [fintypeRow (ξ : T) : Fintype (Row ξ)]
  [decEqRow (ξ : T) : DecidableEq (Row ξ)]
  /-- The matrix of `Θ_ξ`. -/
  Θ (ξ : T) : Matrix (Row ξ) (Fin N) ℂ
  /-- The matrix of the inner product for `ξ`. -/
  G (ξ : T) : Matrix (Row ξ) (Row ξ) ℂ
  posDef_G (ξ : T) : (G ξ).PosDef
  /-- The twist `ξ` is allowed at the prime `l`. -/
  IsAllowed : ℕ → T → Prop
  /-- Columns spanning the `ι`-integral vectors. -/
  frame (ξ : T) (ι : PrimePadicIso) : Matrix (Row ξ) (Row ξ) ℂ
  /-- For allowed `ξ`, the products of the columns for `ῑ` with those for `ι` are `ι`-integral. -/
  integral_frame {ξ : T} (ι : PrimePadicIso) (hξ : IsAllowed ι.prime ξ) (j k : Row ξ) :
    ‖ι.iso (((frame ξ ι.conj)ᴴ * G ξ * frame ξ ι) j k)‖ ≤ 1
  /-- The rational matrix of the inner product for the trivial twist. -/
  gramMatrix : Matrix (Row 1) (Row 1) ℚ
  G_one : G 1 = gramMatrix.map (↑)

namespace TwistedLattice

attribute [instance] fintypeRow decEqRow

section Index

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- `Θ_ξ y`, a column vector. -/
def lift (ξ : T) : V →ₗ[ℂ] (L.Row ξ → ℂ) := (L.Θ ξ).mulVecLin ∘ₗ L.basis.equivFun.toLinearMap

/-- The `ι`-integral vectors for the twist `ξ`. -/
def lattice (ξ : T) (ι : PrimePadicIso) : Submodule ι.integers (L.Row ξ → ℂ) :=
  span ι.integers (Set.range fun j i ↦ L.frame ξ ι i j)

lemma mem_lattice {ξ : T} {ι : PrimePadicIso} {x : L.Row ξ → ℂ} :
    x ∈ L.lattice ξ ι ↔ ∃ c : L.Row ξ → ℂ, (∀ j, ‖ι.iso (c j)‖ ≤ 1) ∧ L.frame ξ ι *ᵥ c = x := by
  rw [lattice, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ (c j : ℂ), fun j ↦ (c j).2, ?_⟩
    funext i
    simp [mulVec, dotProduct, Finset.sum_apply, Subring.smul_def, ValuationSubring.smul_def,
      mul_comm]
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun j ↦ ⟨c j, hc j⟩, ?_⟩
    funext i
    simp [mulVec, dotProduct, Finset.sum_apply, Subring.smul_def, ValuationSubring.smul_def,
      mul_comm]

/-- The product of a vector integral at `ῑ` with a vector integral at `ι` is integral at `ι`. -/
lemma norm_inner_le_one {ξ : T} (ι : PrimePadicIso) (hξ : L.IsAllowed ι.prime ξ)
    {x x' : L.Row ξ → ℂ} (hx : x ∈ L.lattice ξ ι.conj) (hx' : x' ∈ L.lattice ξ ι) :
    ‖ι.iso (star x ⬝ᵥ L.G ξ *ᵥ x')‖ ≤ 1 := by
  obtain ⟨c, hc, rfl⟩ := L.mem_lattice.1 hx
  obtain ⟨c', hc', rfl⟩ := L.mem_lattice.1 hx'
  set M := (L.frame ξ ι.conj)ᴴ * L.G ξ * L.frame ξ ι with hM
  have h : star (L.frame ξ ι.conj *ᵥ c) ⬝ᵥ L.G ξ *ᵥ (L.frame ξ ι *ᵥ c')
      = star c ⬝ᵥ M *ᵥ c' := by
    simp [hM, star_mulVec, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
  rw [h]
  have hstar (j) : star c j ∈ ι.integers := hc j
  show (∑ j, star c j * ∑ k, M j k * c' k) ∈ ι.integers
  exact sum_mem fun j _ ↦ mul_mem (hstar j) (sum_mem fun k _ ↦
    mul_mem (L.integral_frame ι hξ j k) (hc' k))

/-- `y` is integral at `ι` if `Θ_ξ y` is, for every twist allowed at `l`. -/
def integralVectors (ι : PrimePadicIso) : Submodule ι.integers V :=
  ⨅ (ξ : T) (_ : L.IsAllowed ι.prime ξ),
    (L.lattice ξ ι).comap ((L.lift ξ).restrictScalars ι.integers)

lemma mem_integralVectors {L : TwistedLattice V T} {ι : PrimePadicIso} {y : V} :
    y ∈ L.integralVectors ι ↔ ∀ ξ : T, L.IsAllowed ι.prime ξ → L.lift ξ y ∈ L.lattice ξ ι := by
  simp [integralVectors]

variable {S S' : Type} [Fintype S] [Fintype S'] [DecidableEq S] [DecidableEq S']

/-- Index at most `δ`: at each `ι ∣ l` a matrix carries `y` into the integral vectors with loss
`e l`, and `∑ e l log l ≤ δ`. -/
def IndexLe (y : S → V) (δ : ℝ) : Prop :=
  ∃ e : ℕ → ℝ,
    (∀ l : ℕ, 0 ≤ e l) ∧
    (∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ) ∧
    ∀ ι : PrimePadicIso, ∃ u : Matrix S S ι.integers,
      ι.Carries u y (L.integralVectors ι) (e ι.prime)

variable {L}

lemma IndexLe.mono {y : S → V} {δ δ' : ℝ} (hy : L.IndexLe y δ) (hδ : δ ≤ δ') : L.IndexLe y δ' := by
  obtain ⟨e, h0, hsum, hu⟩ := hy
  exact ⟨e, h0, fun U hU ↦ (hsum U hU).trans hδ, hu⟩

/-- Renumbering the family permutes rows and columns, leaving the determinant unchanged. -/
lemma IndexLe.of_comp_equiv {y : S → V} {δ : ℝ} (f : S' ≃ S) (hy : L.IndexLe (y ∘ f) δ) :
    L.IndexLe y δ := by
  obtain ⟨e, h0, hsum, h⟩ := hy
  refine ⟨e, h0, hsum, fun ι ↦ ?_⟩
  obtain ⟨u, hu⟩ := h ι
  refine ⟨u.submatrix f.symm f.symm, by rw [det_submatrix_equiv_self]; exact hu.le_norm_det,
    fun i ↦ ?_⟩
  have := hu.sum_smul_mem (f.symm i)
  rw [← f.symm.sum_comp] at this
  simpa using this

/-- Congruences with determinant dividing `l ^ j`, `j ≤ e l`, give index at most `δ`. -/
lemma indexLe_of_colengthDvd {n : ℕ} {y : Fin n → V} {δ : ℝ} {e : ℕ → ℝ}
    (he_nonneg : ∀ l : ℕ, 0 ≤ e l)
    (he_sum : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, e l * log l ≤ δ)
    (h_local : ∀ ι : PrimePadicIso, ∃ (j : ℕ) (M : Submodule ι.integers V),
      j ≤ e ι.prime ∧ (∀ i : Fin n, y i ∈ M) ∧ ColengthDvd M (L.integralVectors ι)
        ((ι.prime : ℕ) ^ j)) :
    L.IndexLe y δ := by
  refine ⟨e, he_nonneg, he_sum, fun ι ↦ ?_⟩
  obtain ⟨j, M, hj, hy, h⟩ := h_local ι
  obtain ⟨u, hdvd, hmem⟩ := h n y hy
  refine ⟨u, le_trans ?_ (ι.inv_pow_le_norm_of_dvd hdvd), hmem⟩
  rw [← rpow_natCast, ← rpow_neg (Nat.cast_nonneg _)]
  exact rpow_le_rpow_of_exponent_le (mod_cast ι.prime.prop.one_le) (neg_le_neg hj)

lemma IndexLe.sumElim {y : S → V} {y' : S' → V} {δ δ' : ℝ} (hy : L.IndexLe y δ)
    (hy' : L.IndexLe y' δ') : L.IndexLe (Sum.elim y y') (δ + δ') := by
  obtain ⟨e, h0, hsum, h⟩ := hy
  obtain ⟨e', h0', hsum', h'⟩ := hy'
  refine ⟨fun l ↦ e l + e' l, fun l ↦ add_nonneg (h0 l) (h0' l), fun U hU ↦ ?_, fun ι ↦ ?_⟩
  · simp only [add_mul, sum_add_distrib]
    exact add_le_add (hsum U hU) (hsum' U hU)
  · obtain ⟨u, hu⟩ := h ι
    obtain ⟨u', hu'⟩ := h' ι
    exact ⟨fromBlocks u 0 0 u', hu.fromBlocks hu'⟩

/-- A family spread over `#t` sets, each of index at most `δ`, has index at most `#t · δ`. -/
lemma indexLe_card_mul {y : S → V} {δ : ℝ} {κ : Type} {A : κ → Set V} (t : Finset κ)
    (hA : ∀ s ∈ t, ∀ (n : ℕ) (z : Fin n → V), (∀ i : Fin n, z i ∈ A s) → L.IndexLe z δ)
    (hy : ∀ i : S, ∃ s ∈ t, y i ∈ A s) :
    L.IndexLe y (#t * δ) := by
  induction t using Finset.cons_induction generalizing S with
  | empty =>
    have : IsEmpty S := ⟨fun i ↦ by simpa using hy i⟩
    exact ⟨0, fun _ ↦ le_rfl, by simp, fun ι ↦ ⟨1, by simp, isEmptyElim⟩⟩
  | cons s t hs ih =>
    classical
    let p (i : S) : Prop := y i ∈ A s
    let f : Fin (Fintype.card {i : S // p i}) ≃ {i : S // p i} := (Fintype.equivFin _).symm
    have first : L.IndexLe (fun i : {i : S // p i} ↦ y i) δ :=
      .of_comp_equiv f (hA s (mem_cons_self s t) _ _ fun i ↦ (f i).prop)
    have rest : L.IndexLe (fun i : {i : S // ¬p i} ↦ y i) (#t * δ) := by
      refine ih (fun s' hs' ↦ hA s' (mem_cons_of_mem hs')) fun i ↦ ?_
      obtain ⟨s', hs', h⟩ := hy i
      rcases mem_cons.1 hs' with rfl | hs'
      exacts [absurd h i.prop, ⟨s', hs', h⟩]
    refine .of_comp_equiv (Equiv.sumCompl p) ?_
    rw [card_cons, Nat.cast_succ, add_one_mul, add_comm,
      ← Sum.elim_comp_inl_inr (y ∘ Equiv.sumCompl p)]
    exact first.sumElim rest

end Index

section Covolume

variable {V T S : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)
  [Fintype S] [DecidableEq S]

lemma posDef_gramMatrix : (L.gramMatrix.map (↑) : Matrix (L.Row 1) (L.Row 1) ℂ).PosDef :=
  L.G_one ▸ L.posDef_G 1

/-- `σ` applied to the coordinates of `Θ_1 y`. -/
def conjCoord (σ : ℂ ≃+* ℂ) (y : V) : L.Row 1 → ℂ := σ ∘ L.lift 1 y

/-- `‖Θ_1 y‖_σ²`. -/
def normSqAt (y : V) (σ : ℂ ≃+* ℂ) : ℝ :=
  (star (L.conjCoord σ y) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ y).re

/-- Covolume at most `c`: every conjugate Gram determinant has size at most `e^c`. -/
def CovolumeLe (y : S → V) (c : ℝ) : Prop :=
  ∀ σ : ℂ ≃+* ℂ, ‖(formGram (L.gramMatrix.map (↑)) (L.conjCoord σ ∘ y)).det‖ ≤ exp c

variable {L}

/-- As `G_1` is rational, `σ` passes through the form, turning the left vector by `σ'`. -/
lemma map_inner_lift_one (σ : ℂ ≃+* ℂ) (v w : V) :
    σ (star (L.lift 1 v) ⬝ᵥ L.G 1 *ᵥ L.lift 1 w) =
      star (L.conjCoord (conjAut σ) v) ⬝ᵥ L.gramMatrix.map (↑) *ᵥ L.conjCoord σ w := by
  simp [L.G_one, conjCoord, conjAut, dotProduct, mulVec, map_sum, map_mul]

/-- A conjugate of a Gram determinant pairs two conjugate families; Cauchy–Schwarz for volumes. -/
lemma CovolumeLe.norm_map_det_gram_le {y : S → V} {c : ℝ} (hy : L.CovolumeLe y c) (σ : ℂ ≃+* ℂ) :
    ‖σ (formGram (L.G 1) (L.lift 1 ∘ y)).det‖ ≤ exp c := by
  let Q : Matrix (L.Row 1) (L.Row 1) ℂ := L.gramMatrix.map (↑)
  let v : S → L.Row 1 → ℂ := L.conjCoord (conjAut σ) ∘ y
  let w : S → L.Row 1 → ℂ := L.conjCoord σ ∘ y
  have hpair : σ (formGram (L.G 1) (L.lift 1 ∘ y)).det
      = (of fun i k : S ↦ star (v i) ⬝ᵥ Q *ᵥ w k).det := by
    rw [σ.map_det]
    exact congrArg det (Matrix.ext fun i k ↦ map_inner_lift_one σ (y i) (y k))
  refine le_of_sq_le_sq ?_ (exp_nonneg c)
  rw [hpair, sq (exp c)]
  exact (norm_det_pairing_sq_le L.posDef_gramMatrix.posSemidef v w).trans
    (mul_le_mul (hy (conjAut σ)) (hy σ) (norm_nonneg _) (exp_nonneg c))

/-- Hadamard: a box with `n` edges of squared length `≤ e^h` has squared volume `≤ e^{nh}`. -/
lemma covolumeLe_of_normSqAt_le {n : ℕ} {z : Fin n → V} {h : ℝ}
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe z (n * h) :=
  fun σ ↦ norm_det_formGram_le L.posDef_gramMatrix.posSemidef fun i ↦ hz i σ

/-- Fischer: adjoining `n` short edges multiplies the volume bound. -/
lemma CovolumeLe.sumElim {y : S → V} {n : ℕ} {z : Fin n → V} {c h : ℝ} (hy : L.CovolumeLe y c)
    (hz : ∀ (i : Fin n) (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp h) :
    L.CovolumeLe (Sum.elim y z) (c + n * h) := by
  intro σ
  rw [Sum.comp_elim, exp_add]
  set M : Matrix (S ⊕ Fin n) (S ⊕ Fin n) ℂ :=
    formGram (L.gramMatrix.map (↑)) (Sum.elim (L.conjCoord σ ∘ y) (L.conjCoord σ ∘ z))
  exact (New.fischer_det_inequality
      (posSemidef_formGram L.posDef_gramMatrix.posSemidef _)).trans
    (mul_le_mul (hy σ) (covolumeLe_of_normSqAt_le hz σ) (norm_nonneg _) (exp_nonneg c))

end Covolume

section Twist

variable {V T : Type} [AddCommGroup V] [Module ℂ V] [One T] (L : TwistedLattice V T)

/-- `Z(ξ) = det (Θ_ξ* G_ξ Θ_ξ)`, the squared volume factor of `Θ_ξ` in the coordinates of `V`. -/
def volume (ξ : T) : ℂ := ((L.Θ ξ)ᴴ * L.G ξ * L.Θ ξ).det

variable {L}

lemma volume_ne_zero {ξ : T} (h_inj : Function.Injective (L.lift ξ)) : L.volume ξ ≠ 0 := by
  have hΘ : Function.Injective (L.Θ ξ).mulVec := by
    intro a b hab
    have := h_inj (a₁ := L.basis.equivFun.symm a) (a₂ := L.basis.equivFun.symm b)
      (by simpa [lift] using hab)
    exact L.basis.equivFun.symm.injective this
  exact ((L.posDef_G ξ).conjTranspose_mul_mul_same hΘ).det_pos.ne'

/-- Gram determinant of a family indexed like a basis: `Z(ξ) · |det C|²`. -/
lemma det_formGram_lift {S : Type} [Fintype S] [DecidableEq S] (e : Fin L.N ≃ S) (v : S → V)
    (ξ : T) :
    (formGram (L.G ξ) (L.lift ξ ∘ v)).det =
      L.volume ξ * (star ((L.basis.reindex e).toMatrix v).det *
        ((L.basis.reindex e).toMatrix v).det) := by
  set C := (L.basis.reindex e).toMatrix v with hC
  set A : Matrix (L.Row ξ) S ℂ := (L.Θ ξ).submatrix id e.symm with hA
  have hcols : cols (L.lift ξ ∘ v) = A * C := by
    ext r j
    change (L.Θ ξ *ᵥ L.basis.equivFun (v j)) r = ∑ s, A r s * C s j
    simp only [mulVec, dotProduct]
    rw [← e.symm.sum_comp]
    simp [hA, hC, Module.Basis.toMatrix_apply, Module.Basis.repr_reindex_apply]
  have hAA : Aᴴ * L.G ξ * A = ((L.Θ ξ)ᴴ * L.G ξ * L.Θ ξ).submatrix e.symm e.symm := by
    ext i j
    rfl
  have h : formGram (L.G ξ) (L.lift ξ ∘ v) = Cᴴ * (Aᴴ * L.G ξ * A) * C := by
    rw [formGram_eq_cols, hcols, conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [h, det_mul, det_mul, det_conjTranspose, hAA, det_submatrix_equiv_self, volume]
  ring

/-- Integral vectors have integral inner products, hence an integral Gram determinant. -/
lemma norm_det_mul_det_gram_le_one {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ)
    {S : Type} [Fintype S] [DecidableEq S] {w : S → V} {u u' : Matrix S S ℂ}
    (hu : ∀ i : S, ∑ k : S, u i k • L.lift ξ (w k) ∈ L.lattice ξ ι)
    (hu' : ∀ i : S, ∑ k : S, u' i k • L.lift ξ (w k) ∈ L.lattice ξ ι.conj) :
    ‖ι.conj.iso u'.det‖ * ‖ι.iso (formGram (L.G ξ) (L.lift ξ ∘ w)).det‖ * ‖ι.iso u.det‖ ≤ 1 := by
  set φ : S → L.Row ξ → ℂ := L.lift ξ ∘ w with hφ
  set a : S → L.Row ξ → ℂ := fun i ↦ ∑ k, u i k • φ k with ha
  set b : S → L.Row ξ → ℂ := fun i ↦ ∑ k, u' i k • φ k with hb
  set M : Matrix S S ℂ := (cols b)ᴴ * L.G ξ * cols a with hM
  have hentry (i k : S) : M i k = star (b i) ⬝ᵥ L.G ξ *ᵥ a k := by
    rw [hM, Matrix.mul_assoc]
    simp [cols, mul_apply, dotProduct, mulVec]
  let Mi : Matrix S S ι.integers := of fun i k ↦
    ⟨M i k, by rw [hentry]; exact L.norm_inner_le_one ι hξ (hu' i) (hu k)⟩
  have hint : M.det ∈ ι.integers := by
    have : ι.integers.subtype Mi.det = M.det := by
      rw [ι.integers.subtype.map_det]
      rfl
    exact this ▸ Mi.det.2
  have hdet : M.det = star u'.det * (formGram (L.G ξ) φ).det * u.det := by
    have h : M = (u'ᵀ)ᴴ * formGram (L.G ξ) φ * uᵀ := by
      rw [hM, ha, hb, cols_sum_smul, cols_sum_smul, conjTranspose_mul, formGram_eq_cols]
      simp only [Matrix.mul_assoc]
    rw [h, det_mul, det_mul, det_conjTranspose, det_transpose, det_transpose]
  have := (ι.mem_integers).1 hint
  rwa [hdet, map_mul, map_mul, norm_mul, norm_mul] at this

/-- Block matrix `diag(u, γ I)` for the family `(y, z)`. -/
lemma exists_matrix_elim_mem_lattice {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {u : Matrix (Fin n) (Fin n) ι.integers}
    (hu : ∀ i : Fin n, ∑ k : Fin n, u i k • y k ∈ L.integralVectors ι) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι) :
    ∃ v : Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') ℂ,
      v.det = u.det * γ ^ n' ∧
      ∀ i : Fin n ⊕ Fin n',
        ∑ k : Fin n ⊕ Fin n', v i k • L.lift ξ (Sum.elim y z k) ∈ L.lattice ξ ι := by
  have hdet : (u.map (↑) : Matrix (Fin n) (Fin n) ℂ).det = u.det :=
    (ι.integers.subtype.map_det u).symm
  refine ⟨fromBlocks (u.map (↑)) 0 0 (γ • 1), by simp [hdet], ?_⟩
  rintro (i | i)
  · have h := mem_integralVectors.1 (hu i) ξ hξ
    have e : ∑ k : Fin n ⊕ Fin n', (fromBlocks (u.map (↑)) 0 0 (γ • 1) :
          Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') ℂ) (.inl i) k • L.lift ξ (Sum.elim y z k)
        = L.lift ξ (∑ k, u i k • y k) := by
      rw [map_sum, Fintype.sum_sum_type]
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.zero_apply, zero_smul, sum_const_zero,
        add_zero, Matrix.map_apply, Sum.elim_inl]
      exact sum_congr rfl fun k _ ↦ (map_smul (L.lift ξ) (u i k : ℂ) (y k)).symm
    exact e ▸ h
  · simpa [Fintype.sum_sum_type, Matrix.one_apply, ite_smul] using hz i

/-- Local estimate at `ι ∣ l`: the Gram determinant of `(y, z)` has at most `2a` powers of `l` in
its denominator. -/
lemma norm_pow_mul_det_gram_le {n n' : ℕ} {y : Fin n → V}
    {z : Fin n' → V} {ι : PrimePadicIso} {ξ : T} (hξ : L.IsAllowed ι.prime ξ) {a : ℝ}
    {u : Matrix (Fin n) (Fin n) ι.integers} {u' : Matrix (Fin n) (Fin n) ι.conj.integers}
    (hu : ι.Carries u y (L.integralVectors ι) a)
    (hu' : ι.conj.Carries u' y (L.integralVectors ι.conj) a) {γ : ℂ}
    (hz : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz' : ∀ i : Fin n', γ • L.lift ξ (z i) ∈ L.lattice ξ ι.conj) :
    ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' *
        (formGram (L.G ξ) (L.lift ξ ∘ Sum.elim y z)).det)‖ ≤ exp (2 * (a * log ι.prime)) := by
  obtain ⟨v, hv, hv_mem⟩ := exists_matrix_elim_mem_lattice hξ hu.sum_smul_mem hz
  obtain ⟨v', hv', hv'_mem⟩ := exists_matrix_elim_mem_lattice (ι := ι.conj) hξ hu'.sum_smul_mem hz'
  set Gram : ℂ := (formGram (L.G ξ) (L.lift ξ ∘ Sum.elim y z)).det
  have hint : ‖ι.conj.iso v'.det‖ * ‖ι.iso Gram‖ * ‖ι.iso v.det‖ ≤ 1 :=
    norm_det_mul_det_gram_le_one hξ hv_mem hv'_mem
  set β : ℝ := a * log ι.prime with hβ
  have hexp : exp (-β) = ((ι.prime : ℕ) : ℝ) ^ (-a) := by
    rw [rpow_def_of_pos (mod_cast ι.prime.prop.pos), mul_neg, mul_comm, hβ]
  have h1 : exp (-β) ≤ ‖ι.iso (u.det : ℂ)‖ := hexp.trans_le hu.le_norm_det
  have h2 : exp (-β) ≤ ‖ι.conj.iso (u'.det : ℂ)‖ := hexp.trans_le hu'.le_norm_det
  have key : exp (-β) * exp (-β) * (‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n') ≤ 1 := by
    refine le_trans ?_ hint
    rw [hv, hv', map_mul, map_mul, map_pow, map_pow, norm_mul, norm_mul, norm_pow, norm_pow]
    calc exp (-β) * exp (-β) * (‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n')
        = (exp (-β) * ‖ι.conj.iso γ‖ ^ n') * ‖ι.iso Gram‖ * (exp (-β) * ‖ι.iso γ‖ ^ n') := by ring
      _ ≤ _ := by gcongr
  have hsplit : ‖ι.iso (((‖γ‖ : ℂ) ^ 2) ^ n' * Gram)‖
      = ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n' := by
    rw [← Complex.conj_mul', mul_pow]
    simp [mul_right_comm]
  rw [hsplit, two_mul, exp_add]
  set X := ‖ι.conj.iso γ‖ ^ n' * ‖ι.iso Gram‖ * ‖ι.iso γ‖ ^ n'
  calc X = exp β * exp β * (exp (-β) * exp (-β) * X) := by
        rw [exp_neg]
        field_simp
    _ ≤ exp β * exp β * 1 := mul_le_mul_of_nonneg_left key (by positivity)
    _ = exp β * exp β := mul_one _

/-- The local estimates together: the height of `|γ|^{2n'} Gram(ξ_ι)` is at most `2δ`. -/
lemma heightLe_pow_mul_det_gram {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V} {δ : ℝ}
    (hδ : L.IndexLe y δ) {θ : PrimePadicIso → T}
    (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι)) {γ : PrimePadicIso → ℂ}
    (hz : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι)
    (hz' : ∀ (ι : PrimePadicIso) (i : Fin n'), γ ι • L.lift (θ ι) (z i) ∈ L.lattice (θ ι) ι.conj) :
    HeightLe (2 * δ) fun ι : PrimePadicIso ↦ ((‖γ ι‖ : ℂ) ^ 2) ^ n' *
      (formGram (L.G (θ ι)) (L.lift (θ ι) ∘ Sum.elim y z)).det := by
  obtain ⟨e, -, hsum, h⟩ := hδ
  refine .of_le (e := fun l ↦ 2 * (e l * log l)) (fun U hU ↦ ?_) fun ι ↦ ?_
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsum U hU) zero_le_two
  · obtain ⟨u, hu⟩ := h ι
    obtain ⟨u', hu'⟩ := h ι.conj
    exact norm_pow_mul_det_gram_le (hθ ι) hu hu' (hz ι) (hz' ι)

/-- **Size plus denominators is nonnegative**, choosing a twist `ξ_ι = θ ι` at each prime. -/
theorem covolume_add_index_nonneg {n n' : ℕ} {y : Fin n → V} {z : Fin n' → V}
    (h_inj : ∀ ξ : T, Function.Injective (L.lift ξ))
    (h_indep : LinearIndependent ℂ (Sum.elim y z)) (h_card : finrank ℂ V = n + n')
    {θ : PrimePadicIso → T} (hθ : ∀ ι : PrimePadicIso, L.IsAllowed ι.prime (θ ι))
    {c δ b_volume b_short b_denom : ℝ} (hc : L.CovolumeLe y c) (hδ : L.IndexLe y δ)
    {γ : T → ℂ} (hγ_ne : ∀ ξ : T, γ ξ ≠ 0)
    (hz_int : ∀ (i : Fin n') (ι : PrimePadicIso) (ξ : T), L.IsAllowed ι.prime ξ →
      γ ξ • L.lift ξ (z i) ∈ L.lattice ξ ι)
    (hz_short : ∀ (i : Fin n') (σ : ℂ ≃+* ℂ), L.normSqAt (z i) σ ≤ exp b_short)
    (hγ : HeightLe b_denom fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹)
    (hZ : HeightLe b_volume fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) :
    0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume := by
  have hN : L.N = n + n' := by
    rw [← h_card, finrank_eq_card_basis L.basis, Fintype.card_fin]
  let e : Fin L.N ≃ Fin n ⊕ Fin n' := (finCongr hN).trans finSumFinEquiv.symm
  let Gram (ξ : T) : ℂ := (formGram (L.G ξ) (L.lift ξ ∘ Sum.elim y z)).det
  set C := (L.basis.reindex e).toMatrix (Sum.elim y z) with hC
  have hCdet : C.det ≠ 0 := by
    have h := h_indep.map' (L.basis.reindex e).equivFun.toLinearMap (LinearEquiv.ker _)
    have hu : IsUnit C := Matrix.linearIndependent_cols_iff_isUnit.1 h
    exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero
  have h_gram (ξ : T) : Gram ξ = L.volume ξ * (star C.det * C.det) :=
    det_formGram_lift e _ ξ
  have h_factor (ι : PrimePadicIso) : Gram 1 = ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) *
      ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹ ^ n' * (L.volume 1 / L.volume (θ ι)) := by
    have hγ_norm : (‖γ (θ ι)‖ : ℂ) ≠ 0 := by simpa using hγ_ne (θ ι)
    have hZ_ne : L.volume (θ ι) ≠ 0 := volume_ne_zero (h_inj (θ ι))
    rw [h_gram, h_gram, inv_pow]
    field_simp
  have h_index : HeightLe (2 * δ) fun ι ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι) :=
    heightLe_pow_mul_det_gram hδ hθ (fun ι i ↦ hz_int i ι (θ ι) (hθ ι))
      fun ι i ↦ hz_int i ι.conj (θ ι) (hθ ι)
  have h_height : HeightLe (2 * δ + n' * b_denom + b_volume) fun _ ↦ Gram 1 := by
    have h := (h_index.mul (hγ.pow n')).mul hZ
    have e' : (fun ι ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2) ^ n' * Gram (θ ι)) *
        (fun ι : PrimePadicIso ↦ ((‖γ (θ ι)‖ : ℂ) ^ 2)⁻¹) ^ n' *
        (fun ι : PrimePadicIso ↦ L.volume 1 / L.volume (θ ι)) = fun _ ↦ Gram 1 := by
      funext ι
      simpa only [Pi.mul_apply, Pi.pow_apply] using (h_factor ι).symm
    rwa [e'] at h
  have h_ne : Gram 1 ≠ 0 := by
    rw [h_gram]
    exact mul_ne_zero (volume_ne_zero (h_inj 1)) (mul_ne_zero (star_ne_zero.2 hCdet) hCdet)
  have h_conj (σ : ℂ ≃+* ℂ) : ‖σ (Gram 1)‖ ≤ exp (c + n' * b_short) :=
    (hc.sumElim hz_short).norm_map_det_gram_le σ
  linarith [h_height.neg_le_of_norm_map_le h_ne h_conj]

end Twist

end TwistedLattice

end New

end
