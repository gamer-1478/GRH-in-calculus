import Lib.Adelic.Adeles.IdeleModulus
import Lib.GaloisRep.Hilbert90.UnitaryGroups

/-!
# Witt's theorem over fields and over Ô, by explicit matrices

`h(u, v) = uᴴ J v`. Over a field two frames with the same Gram matrix differ by an isometry, built one
vector at a time from the rank one reflections `x ↦ x − σ⁻¹ h(v, x) v`. Over `Ô` (all finite places)
hermitian units have orthonormal bases, units fixed by conjugation are norms, and an invertible
matrix carrying `X` to `Y` is found over each residue field separately and then corrected to a unitary
one. The last two sections are block computations for the split form: the unipotent group acting
on the frame `(e₁, …, e_ϱ, z)`, and Eichler maps.
-/

/-! ## Isometries tested on vectors; quasi-reflections -/

section QuasiReflection

open Matrix IsLocalRing

namespace New

variable {R n k : Type*} [DecidableEq k] [CommRing R] [Fintype n] [DecidableEq n]
  (O : Subring R) (X : Matrix n k R) [StarRing R] {J : Matrix n n R}

/-- `X` has a left inverse. -/
abbrev HasLeftInv : Prop := ∃ L : Matrix k n R, L * X = 1

/-- The span of the columns of `X`. -/
abbrev colSpan [Fintype k] : Submodule R (n → R) := X.mulVecLin.range

/-- `X` and some left inverse of it have entries in `O`. -/
def IsPrimitiveMatrix : Prop := IsIntMatrix O X ∧ ∃ L : Matrix k n R, IsIntMatrix O L ∧ L * X = 1

noncomputable instance [IsLocalRing R] : StarRing (ResidueField R) where
  star := ResidueField.mapEquiv starRingAut
  star_involutive := by
    rintro ⟨x⟩
    exact congrArg (residue R) (star_star x)
  star_mul := by
    rintro ⟨x⟩ ⟨y⟩
    exact congrArg (residue R) (star_mul x y)
  star_add := by
    rintro ⟨x⟩ ⟨y⟩
    exact congrArg (residue R) (star_add x y)

omit [DecidableEq n] in
lemma star_dotProduct_mulVec_comm (hJ : Jᴴ = J) (u v : n → R) :
    star (star u ⬝ᵥ J *ᵥ v) = star v ⬝ᵥ J *ᵥ u := by
  rw [star_dotProduct, star_star, star_mulVec, hJ, ← dotProduct_mulVec]

/-- A matrix preserving `h` on all pairs of vectors satisfies `gᴴ J g = J`. -/
private lemma gram_eq_of_form_vec {J g : Matrix n n R}
    (h : ∀ x y : n → R, star (g *ᵥ x) ⬝ᵥ J *ᵥ (g *ᵥ y) = star x ⬝ᵥ J *ᵥ y) : gᴴ * J * g = J := by
  have hM (x y : n → R) :
      star (g *ᵥ x) ⬝ᵥ J *ᵥ (g *ᵥ y) = star x ⬝ᵥ (gᴴ * J * g) *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  ext i j
  have h1 := (hM (Pi.single i 1) (Pi.single j 1)).symm.trans (h _ _)
  simpa [← Pi.single_star] using h1

/-- Action of the rank one perturbation `1 − τ v (vᴴ J)`. -/
private lemma one_sub_rankOne_mulVec (τ : R) (v x : n → R) :
    (1 - τ • vecMulVec v (star v ᵥ* J)) *ᵥ x = x - (τ * (star v ⬝ᵥ J *ᵥ x)) • v := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, ← dotProduct_mulVec,
    op_smul_eq_smul, smul_smul]

/-- The quasi-reflection `x ↦ x − σ⁻¹ h(v, x) v`, where `σ + σ̄ = h(v, v)`. -/
noncomputable def quasiReflection (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (h : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) : U J :=
  U.of hJ' (1 - (↑σ⁻¹ : R) • vecMulVec v (star v ᵥ* J)) <| by
    refine gram_eq_of_form_vec fun x y ↦ ?_
    set τ : R := ↑σ⁻¹ with hτ_def
    have hτ : τ * σ = 1 := σ.inv_mul
    have hτ_star : star τ * star (σ : R) = 1 := by rw [← star_mul', hτ, star_one]
    have h_coeff : τ * star τ * (star v ⬝ᵥ J *ᵥ v) = star τ + τ := by
      rw [← h]
      linear_combination star τ * hτ + τ * hτ_star
    have h_xv : star x ⬝ᵥ J *ᵥ v = star (star v ⬝ᵥ J *ᵥ x) :=
      (star_dotProduct_mulVec_comm hJ v x).symm
    simp only [one_sub_rankOne_mulVec, star_sub, star_smul, star_mul', mulVec_sub, mulVec_smul,
      sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, h_xv]
    linear_combination star (star v ⬝ᵥ J *ᵥ x) * (star v ⬝ᵥ J *ᵥ y) * h_coeff

lemma quasiReflection_mulVec (hJ : Jᴴ = J) (hJ' : IsUnit J) (v : n → R) (σ : Rˣ)
    (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v) (x : n → R) :
    quasiReflection hJ hJ' v σ hσ *ᵥ x = x - ((↑σ⁻¹ : R) * star v ⬝ᵥ J *ᵥ x) • v :=
  one_sub_rankOne_mulVec _ v x

end New

end QuasiReflection

namespace New

/-! ## Witt's theorem over a field with involution -/

section Witt

open Matrix Finset

variable {R n k : Type _} [Field R] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
variable {X Y : Matrix n k R}

omit [DecidableEq n] in
lemma HasLeftInv.injective_mulVec (hX : HasLeftInv X) : X.mulVec.Injective := by
  obtain ⟨L, hL⟩ := hX
  intro x y h
  have h' := congrArg (L *ᵥ ·) h
  simpa [mulVec_mulVec, hL] using h'

/-- Independent columns: rows can be recovered, which is a left inverse. -/
lemma HasLeftInv.of_ker_le_bot (h_ker : X.mulVecLin.ker ≤ ⊥) : HasLeftInv X := by
  have h_inj : Function.Injective X.mulVec :=
    LinearMap.ker_eq_bot.1 (le_bot_iff.1 h_ker)
  have h_ind : LinearIndependent R X.col := mulVec_injective_iff.1 h_inj
  exact vecMul_surjective_iff_exists_left_inverse.1 h_ind.vecMul_surjective

lemma HasLeftInv.of_ne_zero {x : n → R} (h_ne : x ≠ 0) : HasLeftInv (replicateCol Unit x) := by
  refine .of_ker_le_bot fun c hc ↦ ?_
  have h : c () • x = 0 := by
    funext i
    have := congrFun (show replicateCol Unit x *ᵥ c = 0 from hc) i
    simpa [mulVec, dotProduct, mul_comm] using this
  rw [Submodule.mem_bot]
  exact funext fun _ ↦ (smul_eq_zero.1 h).resolve_right h_ne

omit [Fintype k] in
/-- A linear form, read through the invertible matrix `A`, that picks out one column of `X`. -/
lemma HasLeftInv.exists_dotProduct_mulVec_col_eq_ite (hX : HasLeftInv X) {A : Matrix n n R}
    (hA : IsUnit A) (j : k) :
    ∃ a : n → R, ∀ i : k, a ⬝ᵥ A *ᵥ X.col i = if j = i then 1 else 0 := by
  obtain ⟨L, hL⟩ := hX
  refine ⟨L j ᵥ* (↑hA.unit⁻¹ : Matrix n n R), fun i ↦ ?_⟩
  rw [dotProduct_mulVec, vecMul_vecMul, IsUnit.val_inv_mul hA, vecMul_one]
  exact (congrFun₂ hL j i).trans (one_apply ..)

/-- A basis of `L` as the columns of a matrix. -/
lemma Filling.exists_hasLeftInv_colSpan_eq (L : Submodule R (n → R)) :
    ∃ x : Matrix n (Fin (Module.finrank R L)) R, HasLeftInv x ∧ colSpan x = L := by
  let b := Module.finBasis R L
  let x : Matrix n (Fin (Module.finrank R L)) R := Matrix.of fun i a ↦ (b a : n → R) i
  have h_col : x.col = fun a ↦ (b a : n → R) := rfl
  have h_ind : LinearIndependent R x.col := b.linearIndependent.map' L.subtype L.ker_subtype
  refine ⟨x, vecMul_surjective_iff_exists_left_inverse.1 h_ind.vecMul_surjective, ?_⟩
  have h_range : Set.range (fun a ↦ (b a : n → R)) = L.subtype '' Set.range b := by
    rw [← Set.range_comp]
    rfl
  rw [colSpan, range_mulVecLin, h_col, h_range, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [StarRing R] {J : Matrix n n R}

omit [DecidableEq n] in
lemma HasLeftInv.of_isUnit_gram (h_gram : IsUnit (Xᴴ * J * X)) : HasLeftInv X :=
  ⟨(↑h_gram.unit⁻¹ : Matrix k k R) * Xᴴ * J, by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Xᴴ, IsUnit.val_inv_mul]⟩

/-- A fixed `c` is a trace `σ + σ̄` with `σ ≠ 0`: scale the element `z / (z − z̄)` of trace one, or
take the skew element `z − z̄` when `c = 0`. -/
lemma exists_units_add_star_eq (hz : ∃ z : R, IsUnit (z - star z)) {c : R} (hc : star c = c) :
    ∃ σ : Rˣ, (σ : R) + star (σ : R) = c := by
  obtain ⟨z, hz⟩ := hz
  have h_skew : z - star z ≠ 0 := hz.ne_zero
  by_cases hc0 : c = 0
  · refine ⟨.mk0 _ h_skew, ?_⟩
    rw [Units.val_mk0, star_sub, star_star, hc0]
    ring
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact h_skew (by rw [star_zero, sub_zero])
  have h_trace : z / (z - star z) + star (z / (z - star z)) = 1 := by
    rw [star_div₀, star_sub, star_star, ← neg_sub z (star z), div_neg, ← sub_eq_add_neg,
      ← sub_div, div_self h_skew]
  refine ⟨.mk0 (c * (z / (z - star z))) (mul_ne_zero hc0 (div_ne_zero hz0 h_skew)), ?_⟩
  rw [Units.val_mk0, star_mul', hc, ← mul_add, h_trace, mul_one]

/-- A quasi-reflection along `x − y` moves `x` to `y`, with `σ = h(y, y − x)`. -/
lemma exists_quasiReflection_mulVec_eq {J : Matrix n n R} (hJ : Jᴴ = J) (hJ' : IsUnit J)
    {x y : n → R} (hxy : star x ⬝ᵥ J *ᵥ x = star y ⬝ᵥ J *ᵥ y)
    (h_ne : star y ⬝ᵥ J *ᵥ (y - x) ≠ 0) :
    ∃ (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star (x - y) ⬝ᵥ J *ᵥ (x - y)),
      quasiReflection hJ hJ' (x - y) σ hσ *ᵥ x = y := by
  obtain ⟨σ, hσ⟩ := h_ne.isUnit
  have h_x : star (x - y) ⬝ᵥ J *ᵥ x = (σ : R) := by
    rw [hσ, mulVec_sub, dotProduct_sub, star_sub, sub_dotProduct, hxy]
  have h_y : star (x - y) ⬝ᵥ J *ᵥ y = -star (σ : R) := by
    simp only [hσ, star_dotProduct_mulVec_comm hJ, star_sub, sub_dotProduct, neg_sub]
  have h_trace : (σ : R) + star (σ : R) = star (x - y) ⬝ᵥ J *ᵥ (x - y) := by
    rw [mulVec_sub, dotProduct_sub, h_x, h_y, sub_neg_eq_add]
  exact ⟨σ, h_trace, by rw [quasiReflection_mulVec, h_x, σ.inv_mul, one_smul, sub_sub_cancel]⟩

omit [Fintype k] in
/-- `w = J⁻¹ Lᴴ e_j` is dual to the columns of `Z`. -/
private lemma exists_dual_vector {Z : Matrix n k R} (hZ : HasLeftInv Z) (hJ' : IsUnit J) (j : k) :
    ∃ w : n → R, ∀ i : k, star (Z.col i) ⬝ᵥ J *ᵥ w = if i = j then 1 else 0 := by
  obtain ⟨L, hL⟩ := hZ
  set M : Matrix n k R := (↑hJ'.unit⁻¹ : Matrix n n R) * Lᴴ with hM
  have h : Zᴴ * J * M = 1 := by
    rw [hM, Matrix.mul_assoc, ← Matrix.mul_assoc J, IsUnit.mul_val_inv hJ', Matrix.one_mul,
      ← conjTranspose_mul, hL, conjTranspose_one]
  refine ⟨M.col j, fun i ↦ ?_⟩
  rw [dotProduct_mulVec]
  exact (congrFun₂ h i j).trans (one_apply ..)

/-- A subspace on which two linear forms are both non-zero has a vector where both are non-zero. -/
private lemma exists_apply_ne_zero_of_two {V : Type*} [AddCommGroup V] [Module R V]
    (W : Submodule R V) (f g : V →ₗ[R] R) (hf : ∃ w ∈ W, f w ≠ 0) (hg : ∃ w ∈ W, g w ≠ 0) :
    ∃ w ∈ W, f w ≠ 0 ∧ g w ≠ 0 := by
  obtain ⟨a, haW, ha⟩ := hf
  obtain ⟨b, hbW, hb⟩ := hg
  by_cases hga : g a ≠ 0
  · exact ⟨a, haW, ha, hga⟩
  by_cases hfb : f b ≠ 0
  · exact ⟨b, hbW, hfb, hb⟩
  rw [not_not] at hga hfb
  exact ⟨a + b, add_mem haW hbW, by rwa [map_add, hfb, add_zero],
    by rwa [map_add, hga, zero_add]⟩

/-- Witt's theorem, one column at a time, by at most two quasi-reflections fixing the columns
already matched. -/
lemma witt_of_quasiReflection_mem (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R}
    (hJ : Jᴴ = J) (hJ' : IsUnit J) (hX : HasLeftInv X) (hY : HasLeftInv Y)
    (h_gram : Xᴴ * J * X = Yᴴ * J * Y) (H : Subgroup (U J))
    (hH : ∀ (v : n → R) (σ : Rˣ) (hσ : (σ : R) + star (σ : R) = star v ⬝ᵥ J *ᵥ v),
      quasiReflection hJ hJ' v σ hσ ∈ H) :
    ∃ g ∈ H, (g : Matrix n n R) * X = Y := by
  have h_col (i j : k) : star (X.col i) ⬝ᵥ J *ᵥ X.col j = star (Y.col i) ⬝ᵥ J *ᵥ Y.col j := by
    rw [dotProduct_mulVec, dotProduct_mulVec]
    exact congrFun₂ h_gram i j
  have mul_act (g₁ g₂ : U J) (x : n → R) :
      (g₁ * g₂ : U J) *ᵥ x = (g₁ : Matrix n n R) *ᵥ ((g₂ : Matrix n n R) *ᵥ x) := by
    rw [mulVec_mulVec]
    rfl
  have h_all (s : Finset k) : ∃ g ∈ H, ∀ i ∈ s, (g : Matrix n n R) *ᵥ X.col i = Y.col i := by
    induction s using Finset.induction with
    | empty => exact ⟨1, one_mem H, by simp⟩
    | insert j s hj ih =>
      obtain ⟨g, hg, hs⟩ := ih
      -- a matched column set plus a good position of column `j` is finished by one reflection
      have finish (g : U J) (hg : g ∈ H)
          (hs : ∀ i ∈ s, (g : Matrix n n R) *ᵥ X.col i = Y.col i)
          (h_ne : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (g : Matrix n n R) *ᵥ X.col j) ≠ 0) :
          ∃ g' ∈ H, ∀ i ∈ insert j s, (g' : Matrix n n R) *ᵥ X.col i = Y.col i := by
        obtain ⟨σ, hσ, h_map⟩ :=
          exists_quasiReflection_mulVec_eq hJ hJ' (by rw [U.form_mulVec_mulVec, h_col]) h_ne
        refine ⟨quasiReflection hJ hJ' _ σ hσ * g, mul_mem (hH _ σ hσ) hg, fun i hi ↦ ?_⟩
        rw [mul_act]
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact h_map
        have h_orth : star ((g : Matrix n n R) *ᵥ X.col j - Y.col j) ⬝ᵥ J *ᵥ
            ((g : Matrix n n R) *ᵥ X.col i) = 0 := by
          rw [star_sub, sub_dotProduct, U.form_mulVec_mulVec, h_col, hs i hi, sub_self]
        rw [quasiReflection_mulVec, h_orth, mul_zero, zero_smul, sub_zero, hs i hi]
      by_cases h_good : star (Y.col j) ⬝ᵥ J *ᵥ (Y.col j - (g : Matrix n n R) *ᵥ X.col j) ≠ 0
      · exact finish g hg hs h_good
      rw [not_not] at h_good
      set x' : n → R := (g : Matrix n n R) *ᵥ X.col j with hx'
      -- the orthogonal complement of the matched columns
      let W : Submodule R (n → R) :=
        { carrier := {w | ∀ i ∈ s, star (Y.col i) ⬝ᵥ J *ᵥ w = 0}
          zero_mem' := fun i _ ↦ by rw [mulVec_zero, dotProduct_zero]
          add_mem' := fun ha hb i hi ↦ by
            rw [mulVec_add, dotProduct_add, ha i hi, hb i hi, add_zero]
          smul_mem' := fun c w hw i hi ↦ by
            rw [mulVec_smul, dotProduct_smul, hw i hi, smul_zero] }
      let form (u : n → R) : (n → R) →ₗ[R] R :=
        { toFun := fun w ↦ star u ⬝ᵥ J *ᵥ w
          map_add' := fun a b ↦ by rw [mulVec_add, dotProduct_add]
          map_smul' := fun c w ↦ by rw [mulVec_smul, dotProduct_smul]; rfl }
      have h_Y : ∃ w ∈ W, form (Y.col j) w ≠ 0 := by
        obtain ⟨w, hw⟩ := exists_dual_vector hY hJ' j
        refine ⟨w, fun i hi ↦ ?_, ?_⟩
        · rw [hw, if_neg (ne_of_mem_of_not_mem hi hj)]
        · change star (Y.col j) ⬝ᵥ J *ᵥ w ≠ 0
          rw [hw, if_pos rfl]
          exact one_ne_zero
      have h_X : ∃ w ∈ W, form x' w ≠ 0 := by
        have hgX : HasLeftInv ((g : Matrix n n R) * X) := by
          obtain ⟨L, hL⟩ := hX
          refine ⟨L * ((g.val⁻¹ : GL n R) : Matrix n n R), ?_⟩
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc (((g.val⁻¹ : GL n R) : Matrix n n R)),
            g.val.inv_mul, Matrix.one_mul, hL]
        obtain ⟨w, hw⟩ := exists_dual_vector hgX hJ' j
        have h_cols (i : k) : ((g : Matrix n n R) * X).col i = (g : Matrix n n R) *ᵥ X.col i := rfl
        refine ⟨w, fun i hi ↦ ?_, ?_⟩
        · rw [← hs i hi, ← h_cols, hw, if_neg (ne_of_mem_of_not_mem hi hj)]
        · change star x' ⬝ᵥ J *ᵥ w ≠ 0
          rw [hx', ← h_cols, hw, if_pos rfl]
          exact one_ne_zero
      obtain ⟨w, hwW, hwY, hwX⟩ := exists_apply_ne_zero_of_two W _ _ h_Y h_X
      change star (Y.col j) ⬝ᵥ J *ᵥ w ≠ 0 at hwY
      change star x' ⬝ᵥ J *ᵥ w ≠ 0 at hwX
      obtain ⟨σ, hσ⟩ := exists_units_add_star_eq hz (star_dotProduct_mulVec_comm hJ w w)
      set ρ : U J := quasiReflection hJ hJ' w σ hσ with hρ
      have hρ_act (v : n → R) :
          (ρ : Matrix n n R) *ᵥ v = v - ((↑σ⁻¹ : R) * star w ⬝ᵥ J *ᵥ v) • w :=
        quasiReflection_mulVec hJ hJ' w σ hσ v
      refine finish (ρ * g) (mul_mem (hH w σ hσ) hg) (fun i hi ↦ ?_) ?_
      · have h0 : star w ⬝ᵥ J *ᵥ Y.col i = 0 := by
          rw [← star_dotProduct_mulVec_comm hJ, hwW i hi, star_zero]
        rw [mul_act, hs i hi, hρ_act, h0, mul_zero, zero_smul, sub_zero]
      · have h_back : Y.col j - (x' - ((↑σ⁻¹ : R) * star w ⬝ᵥ J *ᵥ x') • w) =
            (Y.col j - x') + ((↑σ⁻¹ : R) * star w ⬝ᵥ J *ᵥ x') • w := by abel
        have h_wx : star w ⬝ᵥ J *ᵥ x' ≠ 0 := by
          rw [← star_dotProduct_mulVec_comm hJ]
          exact star_ne_zero.2 hwX
        rw [mul_act, ← hx', hρ_act, h_back, mulVec_add, dotProduct_add, h_good, zero_add,
          mulVec_smul, dotProduct_smul, smul_eq_mul]
        exact mul_ne_zero (mul_ne_zero σ⁻¹.ne_zero h_wx) hwY
  obtain ⟨g, hg, h⟩ := h_all univ
  exact ⟨g, hg, Matrix.ext fun i j ↦ congrFun (h j (mem_univ j)) i⟩

/-- **Witt's theorem** for invertible hermitian `J` over a field with non-trivial involution. -/
lemma witt (hz : ∃ z : R, IsUnit (z - star z)) {J : Matrix n n R} (hJ : Jᴴ = J) (hJ' : IsUnit J)
    (hX : HasLeftInv X) (hY : HasLeftInv Y) (h_gram : Xᴴ * J * X = Yᴴ * J * Y) :
    ∃ g : U J, (g : Matrix n n R) * X = Y := by
  obtain ⟨g, -, hg⟩ := witt_of_quasiReflection_mem hz hJ hJ' hX hY h_gram ⊤ fun _ _ _ ↦ trivial
  exact ⟨g, hg⟩

end Witt

end New

/-! ## Orthonormal bases and norms over Ô -/

section OrthonormalFrame

open Matrix NumberField

namespace New

variable {E n : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype n] [DecidableEq n]

lemma exists_isUnit_sub_star_Ô [HasPrimitiveRoot5040 E] : ∃ z : Ô E, IsUnit (z - star z) := by
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 E, IsUnit (z - star z) := HasPrimitiveRoot5040.exists_isUnit_sub_star
  have h_star : star (algebraMap (𝓞 E) (Ô E) z) = algebraMap (𝓞 E) (Ô E) (star z) :=
    Subtype.ext (star_algebraMap_finAdele (z : E))
  refine ⟨algebraMap (𝓞 E) (Ô E) z, ?_⟩
  rw [h_star, ← map_sub]
  exact hz.map _

/-- Gram–Schmidt over `Ô`: an invertible hermitian matrix has an orthonormal frame `≡ 1` modulo
`b − 1`. -/
lemma exists_orthonormal_frame_Ô [HasPrimitiveRoot5040 E] {b : Matrix n n (Ô E)}
    (hb_unit : IsUnit b) (hb_herm : bᴴ = b) :
    ∃ g W : Matrix n n (Ô E), g = 1 + W * (b - 1) ∧ gᴴ * b * g = 1 := by
  obtain ⟨z, hz⟩ := exists_isUnit_sub_star_Ô (E := E)
  obtain ⟨g, W, h_level, -, h_orth⟩ := exists_fixed_orthonormal_frame isProfiniteRing_intAdeles
    isTameAtLevel_one rfl hz (by simp) hb_unit hb_herm rfl
  exact ⟨g, W, h_level, h_orth⟩

end New

end OrthonormalFrame

section OrthonormalAdelic

open Matrix NumberField New

variable {E : Type _} {n : Type _} [Field E] [NumberField E] [Fintype n]
variable [IsCMField E] [HasPrimitiveRoot5040 E]

lemma New.exists_orthonormal_Ô [DecidableEq n] {b : Matrix n n (𝔸f E)}
    (hb : IsUnimodular (Ô E) b) : ∃ k ∈ intGL n (Ô E), k.valᴴ * b * k.val = 1 := by
  obtain ⟨hb_herm, u, hu, rfl⟩ := hb
  -- the same matrix with entries in `Ô`
  let K : intGL n (Ô E) := ⟨u, hu⟩
  let B : Matrix n n (Ô E) := intGL.toMatrix K
  have hB_unit : IsUnit B := IsUnit.of_mul_eq_one (intGL.toMatrix K⁻¹)
    (by rw [← intGL.toMatrix_mul, mul_inv_cancel, intGL.toMatrix_one])
  have hB_herm : Bᴴ = B := by
    ext i j : 1
    exact Subtype.ext (congrFun₂ hb_herm i j)
  obtain ⟨g, -, -, hg⟩ := exists_orthonormal_frame_Ô hB_unit hB_herm
  let G : GL n (Ô E) := ⟨g, gᴴ * B, mul_eq_one_comm.1 hg, hg⟩
  refine ⟨GeneralLinearGroup.map (Ô E).subtype G,
    mem_intGL.2 ⟨fun i j ↦ (g i j).2, fun i j ↦ ((gᴴ * B) i j).2⟩, ?_⟩
  change (g.map (Ô E).subtype)ᴴ * B.map (Ô E).subtype * g.map (Ô E).subtype = 1
  rw [← map_conjTranspose_mul_mul (Ô E).subtype (fun _ ↦ rfl), hg]
  exact Matrix.map_one _ (map_zero _) (map_one _)

/-- A unit fixed by conjugation is a norm: take an orthonormal basis of the `1 × 1` form `u`. -/
lemma New.exists_unit_star_mul_self_eq {u : 𝔸f E} (hu_star : star u = u)
    (hu_val : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 E), Valued.v (u w) = 1) :
    ∃ x : (Ô E)ˣ, star (x : 𝔸f E) * x = u := by
  let u' : Ô E := ⟨u, mem_Ô.2 fun w ↦ (hu_val w).le⟩
  obtain ⟨t, ht⟩ := (isUnit_Ô.2 hu_val : IsUnit u').exists_right_inv
  have h_ut : u * (t : 𝔸f E) = 1 := congrArg Subtype.val ht
  have h_tu : (t : 𝔸f E) * u = 1 := (mul_comm _ _).trans h_ut
  let D : GL Unit (𝔸f E) :=
    ⟨diagonal fun _ ↦ u, diagonal fun _ ↦ (t : 𝔸f E),
      by rw [diagonal_mul_diagonal, h_ut, diagonal_one],
      by rw [diagonal_mul_diagonal, h_tu, diagonal_one]⟩
  have h_int (a : 𝔸f E) (ha : a ∈ Ô E) : ∀ i j : Unit, diagonal (fun _ ↦ a) i j ∈ Ô E := by
    intro i j
    rw [Subsingleton.elim j i, diagonal_apply_eq]
    exact ha
  have hD : IsUnimodular (Ô E) (diagonal fun _ : Unit ↦ u) :=
    ⟨by rw [diagonal_conjTranspose]; exact congrArg diagonal (funext fun _ ↦ hu_star),
      D, mem_intGL.2 ⟨h_int u u'.2, h_int _ t.2⟩, rfl⟩
  obtain ⟨k, hk, h_orth⟩ := New.exists_orthonormal_Ô hD
  obtain ⟨hk_int, hk_inv_int⟩ := mem_intGL.1 hk
  set c : 𝔸f E := k.val () () with hc
  set d : 𝔸f E := (k⁻¹).val () () with hd
  have hcd : c * d = 1 := by
    have h := congrFun₂ k.mul_inv () ()
    rwa [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at h
  have h_cuc : star c * u * c = 1 := by
    have h := congrFun₂ h_orth () ()
    rwa [Matrix.mul_apply, Fintype.sum_unique, Matrix.mul_apply, Fintype.sum_unique,
      conjTranspose_apply, Matrix.one_apply_eq] at h
  have h_star : star c * star d = 1 := by rw [← star_mul', hcd, star_one]
  have h_norm : star d * d = u := by
    calc star d * d = star d * d * (star c * u * c) := by rw [h_cuc, mul_one]
      _ = (star c * star d) * u * (c * d) := by ring
      _ = u := by rw [h_star, hcd, one_mul, mul_one]
  exact ⟨.mkOfMulEqOne ⟨d, hk_inv_int () ()⟩ ⟨c, hk_int () ()⟩
    (Subtype.ext ((mul_comm d c).trans hcd)), h_norm⟩

end OrthonormalAdelic

/-! ## Witt's theorem over Ô -/

section WittAdelic

open Matrix NumberField

/-- Over a field, some `c` makes `a + (1 − a x) c (1 − y a)` injective: send `ker a` to a complement
of the range of `a`, through a retraction `r` onto `ker a`. -/
private lemma New.exists_isUnit_add_field {F n : Type*} [Field F] [Fintype n] [DecidableEq n]
    (a x y : Matrix n n F) : ∃ c : Matrix n n F, IsUnit (a + (1 - a * x) * c * (1 - y * a)) := by
  let A : (n → F) →ₗ[F] (n → F) := a.mulVecLin
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl A.range
  have h_dim : Module.finrank F A.ker = Module.finrank F C := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A
    have h2 := Submodule.finrank_add_eq_of_isCompl hC
    omega
  let φ : A.ker ≃ₗ[F] C := LinearEquiv.ofFinrankEq _ _ h_dim
  obtain ⟨r, hr⟩ := A.ker.subtype.exists_leftInverse_of_injective A.ker.ker_subtype
  have hr_id (z : A.ker) : r (z : n → F) = z := LinearMap.congr_fun hr z
  set c : Matrix n n F := LinearMap.toMatrix' (C.subtype ∘ₗ φ.toLinearMap ∘ₗ r) with hc
  have hc_act (w : n → F) : c *ᵥ w = (φ (r w) : n → F) := by
    rw [hc, LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨c, mulVec_injective_iff_isUnit.1 ?_⟩
  set M : Matrix n n F := a + (1 - a * x) * c * (1 - y * a) with hM
  suffices h_ker : ∀ v : n → F, M *ᵥ v = 0 → v = 0 by
    intro v v' h
    refine sub_eq_zero.1 (h_ker _ ?_)
    rw [mulVec_sub, h, sub_self]
  intro v hv
  set w : n → F := (1 - y * a) *ᵥ v with hw
  set u : n → F := (φ (r w) : n → F) with hu
  have h_split : M *ᵥ v = a *ᵥ (v - x *ᵥ u) + u := by
    have h1 : M *ᵥ v = a *ᵥ v + (u - a *ᵥ (x *ᵥ u)) := by
      rw [hM, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← hw, hc_act, ← hu, sub_mulVec,
        one_mulVec, ← mulVec_mulVec]
    rw [h1, mulVec_sub]
    abel
  have h_u_range : u ∈ A.range := by
    have h : u = -(a *ᵥ (v - x *ᵥ u)) := by
      refine eq_neg_of_add_eq_zero_right ?_
      rw [← h_split, hv]
    rw [h]
    exact neg_mem (LinearMap.mem_range_self A _)
  have h_u : u = 0 :=
    Submodule.disjoint_def.1 hC.disjoint u h_u_range (φ (r w)).2
  have h_rw : r w = 0 := φ.map_eq_zero_iff.1 (Subtype.ext h_u)
  have h_av : a *ᵥ v = 0 := by
    have h := h_split
    rw [hv, h_u, mulVec_zero, sub_zero, add_zero] at h
    exact h.symm
  have h_wv : w = v := by
    rw [hw, sub_mulVec, one_mulVec, ← mulVec_mulVec, h_av, mulVec_zero, sub_zero]
  have h := hr_id ⟨v, h_av⟩
  rw [show ((⟨v, h_av⟩ : A.ker) : n → F) = w from h_wv.symm, h_rw] at h
  exact congrArg Subtype.val h.symm

namespace New

variable {E n k : Type*} [Field E] [NumberField E] [IsCMField E]
variable [Fintype n] [DecidableEq n]
variable [Fintype k] [DecidableEq k]

omit [DecidableEq n] [Fintype k] in
lemma IsPrimitiveMatrix.exists_map_subtype_eq {R : Type*} [CommRing R] {O : Subring R}
    {X : Matrix n k R} (h : IsPrimitiveMatrix O X) :
    ∃ Y : Matrix n k O, HasLeftInv Y ∧ Y.map O.subtype = X := by
  obtain ⟨hX, L, hL, hLX⟩ := h
  refine ⟨Matrix.of fun i j ↦ ⟨X i j, hX i j⟩, ⟨Matrix.of fun i j ↦ ⟨L i j, hL i j⟩, ?_⟩, rfl⟩
  refine Matrix.map_injective O.subtype_injective ?_
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
  exact hLX

/-- For square matrices a left inverse is two-sided. -/
lemma isPrimitiveMatrix_iff {R : Type*} [CommRing R] {O : Subring R} {g : Matrix n n R} :
    IsPrimitiveMatrix O g ↔ ∃ x ∈ intGL n O, x.val = g := by
  constructor
  · rintro ⟨hg, L, hL, hLg⟩
    exact ⟨⟨g, L, mul_eq_one_comm.1 hLg, hLg⟩, mem_intGL.2 ⟨hg, hL⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(mem_intGL.1 hx).1, (x⁻¹).val, (mem_intGL.1 hx).2, x.inv_mul⟩

omit [IsCMField E] in
/-- Invertibility over `Ô` is invertibility modulo every place. -/
lemma isUnit_of_forall_isUnit_reduceAt {M : Matrix n n (Ô E)}
    (hM : ∀ w : FinPlace E, IsUnit ((reduceAt w).mapMatrix M)) : IsUnit M := by
  rw [isUnit_iff_isUnit_det, isUnit_Ô]
  intro w
  have h := (isUnit_iff_isUnit_det _).1 (hM w)
  rw [← RingHom.map_det] at h
  exact le_antisymm (mem_Ô.1 M.det.2 w) (not_lt.1 fun hlt ↦ h.ne_zero (reduceAt_eq_zero.2 hlt))

omit [IsCMField E] in
/-- Choose `c` over each residue field and assemble the lifts: one matrix over `Ô`. -/
lemma exists_isUnit_add_Ô (a x y : Matrix n n (Ô E)) :
    ∃ c : Matrix n n (Ô E), IsUnit (a + (1 - a * x) * c * (1 - y * a)) := by
  let r (w : FinPlace E) : Matrix n n (Ô E) →+* Matrix n n (ResField w) :=
    (reduceAt w).mapMatrix
  have h_res (w : FinPlace E) : ∃ c : Matrix n n (ResField w),
      IsUnit (r w a + (1 - r w a * r w x) * c * (1 - r w y * r w a)) :=
    New.exists_isUnit_add_field _ _ _
  choose c hc using h_res
  choose e he using fun (w : FinPlace E) (i j : n) ↦
    IsLocalRing.residue_surjective (R := LocInt w) (c w i j)
  let C : Matrix n n (Ô E) := Matrix.of fun i j ↦
    ⟨(RestrictedProduct.structureMap LocField (fun w ↦ LocInt w) .cofinite fun w ↦ e w i j : 𝔸f E),
      mem_Ô.2 fun w ↦ (e w i j).2⟩
  have hC (w : FinPlace E) : r w C = c w := by
    ext i j
    exact he w i j
  refine ⟨C, isUnit_of_forall_isUnit_reduceAt fun w ↦ ?_⟩
  change IsUnit (r w (a + (1 - a * x) * C * (1 - y * a)))
  rw [map_add, map_mul, map_mul, map_sub, map_sub, map_mul, map_mul, map_one, hC]
  exact hc w

lemma exists_isUnit_mul_eq_and_conjTranspose_mul_eq {X Y : Matrix n k (Ô E)} (hX : HasLeftInv X)
    (hY : HasLeftInv Y) (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ a : Matrix n n (Ô E), IsUnit a ∧ a * X = Y ∧ aᴴ * Y = X := by
  obtain ⟨L, hL⟩ := hX
  obtain ⟨M, hM⟩ := hY
  -- a first solution, then a correction which kills `X` and whose adjoint kills `Y`
  set a₀ : Matrix n n (Ô E) := Y * L + Mᴴ * Xᴴ * (1 - X * L) with ha₀
  have h_X : a₀ * X = Y := by
    have h_kill : (1 - X * L) * X = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hL, Matrix.mul_one, sub_self]
    rw [ha₀, Matrix.add_mul, Matrix.mul_assoc, hL, Matrix.mul_one, Matrix.mul_assoc (Mᴴ * Xᴴ),
      h_kill, Matrix.mul_zero, add_zero]
  have h_Y : a₀ᴴ * Y = X := by
    have h_adj : a₀ᴴ = Lᴴ * Yᴴ + (1 - Lᴴ * Xᴴ) * (X * M) := by
      simp only [ha₀, conjTranspose_add, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
        conjTranspose_conjTranspose]
    simp [h_adj, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc, hM, ← h_gram]
  obtain ⟨c, hc⟩ := exists_isUnit_add_Ô a₀ (Lᴴ * Yᴴ) (X * M)
  set P : Matrix n n (Ô E) := 1 - a₀ * (Lᴴ * Yᴴ) with hP
  set Q : Matrix n n (Ô E) := 1 - X * M * a₀ with hQ
  have hQX : Q * X = 0 := by
    rw [hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h_X, Matrix.mul_assoc, hM,
      Matrix.mul_one, sub_self]
  have hPY : Pᴴ * Y = 0 := by
    have hLX : Xᴴ * Lᴴ = 1 := by rw [← conjTranspose_mul, hL, conjTranspose_one]
    have h : Pᴴ = 1 - Y * L * a₀ᴴ := by
      rw [hP, conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_mul,
        conjTranspose_conjTranspose, conjTranspose_conjTranspose]
    rw [h, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h_Y, Matrix.mul_assoc, hL,
      Matrix.mul_one, sub_self]
  refine ⟨a₀ + P * c * Q, hc, ?_, ?_⟩
  · rw [Matrix.add_mul, h_X, Matrix.mul_assoc, hQX, Matrix.mul_zero, add_zero]
  · rw [conjTranspose_add, Matrix.add_mul, h_Y, conjTranspose_mul, conjTranspose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hPY, Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- Witt's theorem over `Ô` for the standard form. -/
lemma witt_Ô [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
    (hX : IsPrimitiveMatrix (Ô E) X) (hY : IsPrimitiveMatrix (Ô E) Y) (h_gram : Xᴴ * X = Yᴴ * Y) :
    ∃ g ∈ stdLevel E n, (g : Matrix n n (𝔸f E)) * X = Y := by
  obtain ⟨X, hX_inv, rfl⟩ := hX.exists_map_subtype_eq
  obtain ⟨Y, hY_inv, rfl⟩ := hY.exists_map_subtype_eq
  have h_gram' : Xᴴ * X = Yᴴ * Y := by
    ext i j : 1
    refine Subtype.ext ?_
    have h := congrFun₂ h_gram i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.map_apply] at h ⊢
    simpa using h
  obtain ⟨a, ha_unit, ha_X, ha_Y⟩ :=
    exists_isUnit_mul_eq_and_conjTranspose_mul_eq hX_inv hY_inv h_gram'
  have h_fix : (aᴴ * a - 1) * X = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, ha_X, ha_Y, Matrix.one_mul, sub_self]
  obtain ⟨T, W, hT, hT_orth⟩ := exists_orthonormal_frame_Ô (b := aᴴ * a)
    ((isUnit_conjTranspose a |>.2 ha_unit).mul ha_unit)
    (by rw [conjTranspose_mul, conjTranspose_conjTranspose])
  have hTX : T * X = X := by
    rw [hT, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc, h_fix, Matrix.mul_zero, add_zero]
  have h_unitary : (a * T)ᴴ * 1 * (a * T) = 1 := by
    rw [Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc aᴴ,
      ← Matrix.mul_assoc]
    exact hT_orth
  let g : U (1 : Matrix n n (Ô E)) := U.of isUnit_one (a * T) h_unitary
  refine ⟨U.map (Ô E).subtype (by simp) (by simp) g, ⟨g.val, rfl⟩, ?_⟩
  change (a * T).map (Ô E).subtype * X.map (Ô E).subtype = Y.map (Ô E).subtype
  rw [← Matrix.map_mul, Matrix.mul_assoc, hTX, ha_X]

lemma witt_Ô_of_orthonormal [HasPrimitiveRoot5040 E] {X Y : Matrix n k (𝔸f E)}
    (hX_gram : Xᴴ * (1 : Matrix n n (𝔸f E)) * X = 1)
    (hY_gram : Yᴴ * (1 : Matrix n n (𝔸f E)) * Y = 1)
    (hX_int : IsIntMatrix (Ô E) X) (hY_int : IsIntMatrix (Ô E) Y) :
    ∃ g ∈ stdLevel E n, (g : Matrix n n (𝔸f E)) * X = Y := by
  rw [Matrix.mul_one] at hX_gram hY_gram
  have h_adj {Z : Matrix n k (𝔸f E)} (h_int : IsIntMatrix (Ô E) Z) : IsIntMatrix (Ô E) Zᴴ :=
    fun i j ↦ star_mem_Ô (h_int j i)
  exact witt_Ô ⟨hX_int, Xᴴ, h_adj hX_int, hX_gram⟩ ⟨hY_int, Yᴴ, h_adj hY_int, hY_gram⟩
    (hX_gram.trans hY_gram.symm)

end New

end WittAdelic

/-! ## The unipotent Bessel group acting on the frame -/

namespace New

section FrameAction

open Matrix Fin Sum Function BesselIndex

variable {A : Type*} [CommRing A] {𝔰 : Shape}
variable {T : 𝔰.Form A} [StarRing A]
variable {x x' γ : T.G}

@[simp]
lemma besselFrame_castSucc (a : Fin 𝔰.ϱ) : 𝔰.besselFrame (castSucc a) = inl a := by
  simp [besselFrame]

@[simp]
lemma besselFrame_top : 𝔰.besselFrame 𝔰.top = 𝔰.z := by simp [besselFrame]

lemma level_besselFrame (a : Fin (𝔰.ϱ + 1)) : level (𝔰.besselFrame a) = a := by
  refine lastCases ?_ (fun i ↦ ?_) a <;> simp [level]

/-- The frame vectors have distinct levels. -/
lemma besselFrame_injective : 𝔰.besselFrame.Injective := fun a b h ↦
  Fin.ext (by rw [← level_besselFrame a, ← level_besselFrame b, h])

lemma le_level_inr (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) : 𝔰.ϱ ≤ level (inr i : 𝔰.BesselIndex) := by
  rcases i with i | a
  · exact le_rfl
  · have := a.isLt
    change 𝔰.ϱ ≤ 2 * 𝔰.ϱ - a
    omega

lemma frameMatrix_unitriangular (hx : x ∈ T.besselU) (a b : Fin (𝔰.ϱ + 1)) (hba : b ≤ a) :
    frameMatrix x a b = (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A) a b := by
  change x.val.val (𝔰.besselFrame a) (𝔰.besselFrame b) = _
  rw [mem_besselU.1 hx (𝔰.besselFrame a) (𝔰.besselFrame b)
    (by rw [level_besselFrame, level_besselFrame]; exact hba)]
  simp [Matrix.one_apply, besselFrame_injective.eq_iff]

/-- In the frame columns, the entries below the level are automatic; the others lie in the frame
rows. -/
lemma mem_besselU0_iff : x ∈ T.besselU0 ↔ x ∈ T.besselU ∧ frameMatrix x = 1 := by
  have h_fixer : x ∈ T.besselFixer ↔ ∀ (i : 𝔰.BesselIndex) (b : Fin (𝔰.ϱ + 1)),
      x.val.val i (𝔰.besselFrame b) = if i = 𝔰.besselFrame b then 1 else 0 := by
    simp [besselFixer, Subgroup.mem_subgroupOf, Matrix.one_apply]
  rw [besselU0, Subgroup.mem_inf, h_fixer]
  refine and_congr_right fun hx ↦ ⟨fun h ↦ ?_, fun h i b ↦ ?_⟩
  · ext a b
    change x.val.val (𝔰.besselFrame a) (𝔰.besselFrame b) = _
    rw [h]
    simp [Matrix.one_apply, besselFrame_injective.eq_iff]
  by_cases hl : level (𝔰.besselFrame b) ≤ level i
  · rw [mem_besselU.1 hx i _ hl, Matrix.one_apply]
  obtain ⟨a, rfl⟩ : ∃ a, 𝔰.besselFrame a = i := by
    rcases i with a | i
    · exact ⟨castSucc a, besselFrame_castSucc a⟩
    · exact absurd ((level_besselFrame b).trans_le (b.is_le.trans (le_level_inr i))) hl
  have h_entry : x.val.val (𝔰.besselFrame a) (𝔰.besselFrame b) =
      (1 : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) A) a b := congrFun₂ h a b
  rw [h_entry]
  simp [Matrix.one_apply, besselFrame_injective.eq_iff]

lemma apply_inr_of_mem_besselU (hx' : x' ∈ T.besselU) (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ)
    (j : 𝔰.BesselIndex) (hj : ∀ a : Fin 𝔰.ϱ, j ≠ eStar a) :
    (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (inr i) j = if inr i = j then 1 else 0 := by
  have h_low : level j ≤ 𝔰.ϱ := by
    rcases j with a | c | a
    · exact a.isLt.le
    · exact le_rfl
    · exact absurd rfl (hj a)
  rw [mem_besselU.1 hx' (inr i) j (h_low.trans (le_level_inr i)), Matrix.one_apply]

/-- The middle and dual rows are fixed by `h_fix`; the rows `e_a` then follow from
`J x' = (x'⁻¹)ᴴ J`. -/
lemma eq_one_of_mem_besselU_of_fix (hx' : x' ∈ T.besselU) {B : Matrix 𝔰.BesselIndex (Fin 𝔰.ϱ) A}
    (h_fix : (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) * B = B)
    (hB : B.toRows₂.toRows₂ = 1) : x' = 1 := by
  set g : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)
    with hg
  set g' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A :=
    ((x'⁻¹ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) with hg'
  have hB_star (a b : Fin 𝔰.ϱ) : B (eStar a) b = if a = b then 1 else 0 := congrFun₂ hB a b
  -- a row that is right off the dual columns is right everywhere
  have h_row (i : 𝔰.BesselIndex)
      (hi : ∀ j : 𝔰.BesselIndex, (∀ a : Fin 𝔰.ϱ, j ≠ eStar a) → g i j = if i = j then 1 else 0)
      (j : 𝔰.BesselIndex) : g i j = if i = j then 1 else 0 := by
    by_cases hj : ∀ a : Fin 𝔰.ϱ, j ≠ eStar a
    · exact hi j hj
    push Not at hj
    obtain ⟨b, rfl⟩ := hj
    have h0 : ((g - 1) * B) i b = 0 := by
      rw [Matrix.sub_mul, h_fix, Matrix.one_mul, sub_self]
      rfl
    rw [Matrix.mul_apply, Finset.sum_eq_single (eStar b)] at h0
    · rwa [hB_star, if_pos rfl, mul_one, Matrix.sub_apply, sub_eq_zero, Matrix.one_apply] at h0
    · intro l _ hl
      by_cases h : ∀ a : Fin 𝔰.ϱ, l ≠ eStar a
      · rw [Matrix.sub_apply, hi l h, Matrix.one_apply, sub_self, zero_mul]
      push Not at h
      obtain ⟨c, rfl⟩ := h
      rw [hB_star, if_neg (fun e : c = b ↦ hl (e ▸ rfl)), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have h_inr (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
      g (inr i) j = if inr i = j then 1 else 0 :=
    h_row (inr i) (apply_inr_of_mem_besselU hx' i) j
  have h_inv (i : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) :
      g' (inr i) j = (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (inr i) j := by
    have h_mul : g * g' = 1 := x'.val.mul_inv
    have h : ((1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) * g') (inr i) j = (g * g') (inr i) j := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [h_inr i l, Matrix.one_apply]
    rwa [Matrix.one_mul, h_mul] at h
  have h_inl (a : Fin 𝔰.ϱ) (j : 𝔰.BesselIndex) : g (inl a) j = if inl a = j then 1 else 0 := by
    refine h_row (inl a) (fun l hl ↦ ?_) j
    have h_left : (T.splitGram * g) (eStar a) l = g (inl a) l := by
      simp [splitGram, Floors.hyperbolicGram, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply]
    have h_form : T.splitGram * g = g'ᴴ * T.splitGram := by
      have h := U.form_mul_inv_eq (x'⁻¹ : T.G)
      rwa [inv_inv] at h
    have h_J_inl (c : Fin 𝔰.ϱ) : T.splitGram (inl c) l = 0 := by
      rcases l with b | m | b
      · simp [splitGram, Floors.hyperbolicGram]
      · simp [splitGram, Floors.hyperbolicGram]
      · exact absurd rfl (hl b)
    have h_J_star : T.splitGram (eStar a) l = if inl a = l then 1 else 0 := by
      rcases l with b | m | b
      · simp [splitGram, Floors.hyperbolicGram, Matrix.one_apply]
      · simp [splitGram, Floors.hyperbolicGram]
      · exact absurd rfl (hl b)
    rw [← h_left, h_form, ← h_J_star, Matrix.mul_apply, Fintype.sum_sum_type,
      Finset.sum_eq_zero (fun c _ ↦ by rw [h_J_inl c, mul_zero]), zero_add,
      Finset.sum_eq_single (inr a : 𝔰.MiddleIndex ⊕ Fin 𝔰.ϱ)]
    · rw [conjTranspose_apply, h_inv, Matrix.one_apply_eq, star_one, one_mul]
    · intro i _ hi
      rw [conjTranspose_apply, h_inv, Matrix.one_apply_ne (fun e ↦ hi (Sum.inr_injective e)),
        star_zero, zero_mul]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  refine Subtype.ext (Units.ext ?_)
  ext (a | i) j
  · exact (h_inl a j).trans (Matrix.one_apply ..).symm
  · exact (h_inr i j).trans (Matrix.one_apply ..).symm

/-- The frame columns of `x'` vanish outside the frame rows. -/
lemma submatrix_mul_besselFrame {m n : Type*} (hx' : x' ∈ T.besselU)
    (M : Matrix m 𝔰.BesselIndex A) (e : n → m) :
    (M * (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A)).submatrix e 𝔰.besselFrame =
      M.submatrix e 𝔰.besselFrame * frameMatrix x' := by
  classical
  have h_zero (l : 𝔰.BesselIndex) (b : Fin (𝔰.ϱ + 1)) (hl : l ∉ Set.range 𝔰.besselFrame) :
      (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) l (𝔰.besselFrame b) = 0 := by
    rcases l with a | i
    · exact absurd ⟨castSucc a, besselFrame_castSucc a⟩ hl
    have h_ne (a : Fin 𝔰.ϱ) : 𝔰.besselFrame b ≠ eStar a := fun h ↦ by
      have h' := congrArg level h
      rw [level_besselFrame] at h'
      change (b : ℕ) = 2 * 𝔰.ϱ - a at h'
      have := b.is_le
      have := a.isLt
      omega
    rw [apply_inr_of_mem_besselU hx' i _ h_ne, if_neg (fun h ↦ hl ⟨b, h.symm⟩)]
  ext i b
  change ∑ l, M (e i) l * (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) l (𝔰.besselFrame b) =
    ∑ a, M (e i) (𝔰.besselFrame a) *
      (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) (𝔰.besselFrame a) (𝔰.besselFrame b)
  rw [← Finset.sum_image (f := fun l ↦ M (e i) l *
    (x' : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) l (𝔰.besselFrame b))
    (besselFrame_injective (𝔰 := 𝔰)).injOn]
  exact (Finset.sum_subset (Finset.subset_univ _) fun l _ hl ↦ by
    rw [h_zero l b (by simpa using hl), mul_zero]).symm

lemma frameMatrix_mul (hx' : x' ∈ T.besselU) :
    frameMatrix (x * x') = frameMatrix x * frameMatrix x' :=
  submatrix_mul_besselFrame hx' (x : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) 𝔰.besselFrame

/-- `Z(x'⁻¹ γ x) = m'ᴴ Z(γ) m`, from `J x'⁻¹ = x'ᴴ J`. -/
lemma frameGram_inv_mul_mul (hx' : x' ∈ T.besselU) (hx : x ∈ T.besselU) :
    T.frameGram (x'⁻¹ * γ * x).val = (frameMatrix x')ᴴ * T.frameGram γ * frameMatrix x := by
  set a : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := x' with ha
  set c : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := γ with hc
  set d : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A := x with hd
  have h_left (N : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
      (aᴴ * N).submatrix 𝔰.besselFrame 𝔰.besselFrame =
        (frameMatrix x')ᴴ * N.submatrix 𝔰.besselFrame 𝔰.besselFrame := by
    have h := congrArg conjTranspose (submatrix_mul_besselFrame hx' Nᴴ 𝔰.besselFrame)
    simpa [ha, conjTranspose_mul, conjTranspose_submatrix] using h
  have h_form : T.splitGram * (((x'⁻¹ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) * c * d) =
      aᴴ * (T.splitGram * c) * d := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, U.form_mul_inv_eq, ← ha, Matrix.mul_assoc aᴴ]
  change (T.splitGram * (((x'⁻¹ : T.G) : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) * c * d)).submatrix
    𝔰.besselFrame 𝔰.besselFrame = _
  rw [h_form, hd, submatrix_mul_besselFrame hx (aᴴ * (T.splitGram * c)) 𝔰.besselFrame, h_left]
  rfl

end FrameAction

end New

/-! ## Eichler isometries and leading minors of the frame matrix -/

section EichlerMaps

open Matrix Fintype Fin

namespace New

variable {A : Type*} [CommRing A] [StarRing A]
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The matrix of `v ↦ v + h(u, v) x − h(x, v) (u + ς x)`. -/
noncomputable def eichlerMap (J : Matrix n n A) (x : n → A) (u : n → A) (ς : A) : Matrix n n A :=
  1 + vecMulVec x (star u ᵥ* J) - vecMulVec (u + ς • x) (star x ᵥ* J)

lemma eichlerMap_mulVec {J : Matrix n n A} {x u : n → A} {ς : A} (v : n → A) :
    eichlerMap J x u ς *ᵥ v = v + (star u ⬝ᵥ J *ᵥ v) • x - (star x ⬝ᵥ J *ᵥ v) • (u + ς • x) := by
  rw [eichlerMap, sub_mulVec, add_mulVec, one_mulVec, vecMulVec_mulVec, vecMulVec_mulVec,
    ← dotProduct_mulVec, ← dotProduct_mulVec, op_smul_eq_smul, op_smul_eq_smul]

/-- Isometry: `e` keeps `h(x, ·)` and shifts `h(u, ·)`; its inverse is the map of `(−u, ς̄)`. -/
lemma exists_unitary_eq_eichlerMap {J : Matrix n n A} {x u : n → A} {ς : A} (hJ : Jᴴ = J)
    (hxx : star x ⬝ᵥ J *ᵥ x = 0) (hux : star u ⬝ᵥ J *ᵥ x = 0)
    (hς : ς + star ς = star u ⬝ᵥ J *ᵥ u) :
    ∃ e : U J, e = eichlerMap J x u ς := by
  set e : Matrix n n A := eichlerMap J x u ς with he
  set e' : Matrix n n A := eichlerMap J x (-u) (star ς) with he'
  have hxu : star x ⬝ᵥ J *ᵥ u = 0 := by rw [← star_dotProduct_mulVec_comm hJ, hux, star_zero]
  have he_act (v : n → A) :
      e *ᵥ v = v + (star u ⬝ᵥ J *ᵥ v) • x - (star x ⬝ᵥ J *ᵥ v) • (u + ς • x) :=
    eichlerMap_mulVec v
  have h_x (v : n → A) : star x ⬝ᵥ J *ᵥ (e *ᵥ v) = star x ⬝ᵥ J *ᵥ v := by
    rw [he_act]
    simp [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
      hxx, hxu]
  have h_u (v : n → A) : star u ⬝ᵥ J *ᵥ (e *ᵥ v) =
      star u ⬝ᵥ J *ᵥ v - (star x ⬝ᵥ J *ᵥ v) * (star u ⬝ᵥ J *ᵥ u) := by
    rw [he_act]
    simp [mulVec_add, mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_sub, dotProduct_smul,
      hux]
  have h_inv : e' * e = 1 := by
    refine ext_iff_mulVec.2 fun v ↦ ?_
    rw [← mulVec_mulVec, one_mulVec, he', eichlerMap_mulVec, h_x, star_neg, neg_dotProduct, h_u,
      he_act, ← hς]
    module
  have h_form (v w : n → A) : star (e *ᵥ v) ⬝ᵥ J *ᵥ (e *ᵥ w) = star v ⬝ᵥ J *ᵥ w := by
    have h_yx : star (e *ᵥ v) ⬝ᵥ J *ᵥ x = star (star x ⬝ᵥ J *ᵥ v) := by
      rw [← star_dotProduct_mulVec_comm hJ x, h_x]
    have h_yu : star (e *ᵥ v) ⬝ᵥ J *ᵥ u =
        star (star u ⬝ᵥ J *ᵥ v) - star (star x ⬝ᵥ J *ᵥ v) * (star u ⬝ᵥ J *ᵥ u) := by
      rw [← star_dotProduct_mulVec_comm hJ u, h_u, star_sub, star_mul',
        star_dotProduct_mulVec_comm hJ u u]
    have h_yw : star (e *ᵥ v) ⬝ᵥ J *ᵥ w = star v ⬝ᵥ J *ᵥ w
        + star (star u ⬝ᵥ J *ᵥ v) * (star x ⬝ᵥ J *ᵥ w)
        - star (star x ⬝ᵥ J *ᵥ v) * (star u ⬝ᵥ J *ᵥ w + star ς * (star x ⬝ᵥ J *ᵥ w)) := by
      rw [he_act]
      simp only [star_sub, star_add, star_smul, sub_dotProduct, add_dotProduct, smul_dotProduct,
        smul_eq_mul]
    rw [he_act w]
    simp only [mulVec_sub, mulVec_add, mulVec_smul, dotProduct_sub, dotProduct_add,
      dotProduct_smul, smul_eq_mul, h_yx, h_yu, h_yw]
    rw [← hς]
    ring
  exact ⟨⟨⟨e, e', mul_eq_one_comm.1 h_inv, h_inv⟩, gram_eq_of_form_vec h_form⟩, rfl⟩

variable {𝔰 : Shape} {T : 𝔰.Form A} {γ : T.G}

lemma Filling.frameGram_eq_frameImage (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A) :
    T.frameGram γ =
      (frameImage (1 : Matrix 𝔰.BesselIndex 𝔰.BesselIndex A))ᴴ * (T.splitGram * frameImage γ) := by
  ext i j
  simp [frameGram, Matrix.mul_apply, Matrix.one_apply]

/-- `J γ⁻¹ = (J γ)ᴴ`. -/
@[simp]
lemma Filling.frameGram_inv [h : Floors.IsHermitianUnit T.splitGram] :
    T.frameGram ↑γ⁻¹ = (T.frameGram γ)ᴴ := by
  rw [frameGram, frameGram, conjTranspose_submatrix, conjTranspose_mul, h.conjTranspose_eq,
    U.form_mul_inv_eq]

omit [StarRing A] in
/-- Cramer's rule for the last basis vector: apply the adjugate to it. -/
lemma exists_mulVec_eq_single_det {m : ℕ} (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) A) :
    ∃ y : Fin (m + 1) → A,
      Z *ᵥ y = Pi.single (last m) Z.det ∧ y (last m) = leadingMinor Z (last m).castSucc := by
  refine ⟨Z.adjugate *ᵥ Pi.single (last m) 1, ?_, ?_⟩
  · rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, ← Pi.single_smul, smul_eq_mul,
      mul_one]
  · rw [mulVec_single_one]
    change Z.adjugate (last m) (last m) = (Z.submatrix castSucc castSucc).det
    rw [adjugate_fin_succ_eq_det_submatrix, succAbove_last, Even.neg_one_pow ⟨_, rfl⟩, one_mul]

end New

end EichlerMaps
