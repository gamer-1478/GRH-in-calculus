import Lib.General.LinearAlgebra.MatrixPolynomials

/-!
# The unipotent radical attached to a projection matrix

For `ε² = ε` the upper blocks are the matrices `ε Y (1 - ε)`: they send the kernel of `ε` into its
image and kill the image. The radical consists of the shears `1 + ε Y (1 - ε)`.
-/

open Matrix Polynomial Multiplicative

namespace New

variable {n k : Type*} [Fintype n] [DecidableEq n] [CommRing k] {ε : Matrix n n k}

variable (ε) in
/-- Matrices with `ε Z = Z` and `Z ε = 0`. -/
def upperBlocks : Submodule k (Matrix n n k) where
  carrier := {Z : Matrix n n k | ε * Z = Z ∧ Z * ε = 0}
  add_mem' := fun hY hZ ↦
    ⟨(Matrix.mul_add ε _ _).trans (congrArg₂ (· + ·) hY.1 hZ.1),
      (Matrix.add_mul _ _ ε).trans (by rw [hY.2, hZ.2, add_zero])⟩
  zero_mem' := ⟨Matrix.mul_zero ε, Matrix.zero_mul ε⟩
  smul_mem' := fun c Z hZ ↦
    ⟨(Matrix.mul_smul ε c Z).trans (congrArg (c • ·) hZ.1),
      (Matrix.smul_mul c Z ε).trans (by rw [hZ.2, smul_zero])⟩

lemma mem_upperBlocks_iff {Z : Matrix n n k} :
    Z ∈ upperBlocks ε ↔ ε * Z = Z ∧ Z * ε = 0 :=
  Iff.rfl

lemma mul_mul_one_sub_mem_upperBlocks (hε : IsIdempotentElem ε) (Y : Matrix n n k) :
    ε * Y * (1 - ε) ∈ upperBlocks ε := by
  have h0 : (1 - ε) * ε = 0 := by rw [sub_mul, one_mul, hε.eq, sub_self]
  refine ⟨?_, ?_⟩
  · simp only [← Matrix.mul_assoc, hε.eq]
  · rw [Matrix.mul_assoc, h0, Matrix.mul_zero]

/-- The product of an upper block and anything with image in that of `ε` vanishes. -/
lemma mul_eq_zero_of_mem_upperBlocks {Y Z : Matrix n n k} (hY : Y ∈ upperBlocks ε)
    (hZ : ε * Z = Z) : Y * Z = 0 :=
  calc Y * Z = Y * (ε * Z) := by rw [hZ]
    _ = Y * ε * Z := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [hY.2, Matrix.zero_mul]

lemma mul_mem_upperBlocks_left {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : g * Z ∈ upperBlocks ε := by
  refine ⟨?_, by rw [Matrix.mul_assoc, hZ.2, Matrix.mul_zero]⟩
  calc ε * (g * Z) = ε * (g * (ε * Z)) := by rw [hZ.1]
    _ = ε * (g * ε) * Z := by simp only [Matrix.mul_assoc]
    _ = g * (ε * Z) := by rw [hg, Matrix.mul_assoc]
    _ = g * Z := by rw [hZ.1]

lemma mul_mem_upperBlocks_right {g Z : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hZ : Z ∈ upperBlocks ε) : Z * g ∈ upperBlocks ε := by
  refine ⟨by rw [← Matrix.mul_assoc, hZ.1], ?_⟩
  calc Z * g * ε = Z * (g * ε) := Matrix.mul_assoc _ _ _
    _ = Z * (ε * (g * ε)) := by rw [hg]
    _ = Z * ε * (g * ε) := (Matrix.mul_assoc _ _ _).symm
    _ = 0 := by rw [hZ.2, Matrix.zero_mul]

/-- The shears `Y ↦ 1 + ε Y (1 - ε)`; they compose by adding `Y`. -/
noncomputable def radicalHom (hε : IsIdempotentElem ε) :
    Multiplicative (Matrix n n k) →* GL n k :=
  MonoidHom.toHomUnits
    { toFun Y := 1 + ε * Y.toAdd * (1 - ε)
      map_one' := by simp
      map_mul' Y Z := by
        have hY := mul_mul_one_sub_mem_upperBlocks hε Y.toAdd
        have h_zero : ε * Y.toAdd * (1 - ε) * (ε * Z.toAdd * (1 - ε)) = 0 :=
          mul_eq_zero_of_mem_upperBlocks hY (mul_mul_one_sub_mem_upperBlocks hε Z.toAdd).1
        have h_add : ε * (Y * Z).toAdd * (1 - ε) =
            ε * Y.toAdd * (1 - ε) + ε * Z.toAdd * (1 - ε) := by
          rw [toAdd_mul, Matrix.mul_add, Matrix.add_mul]
        rw [h_add, add_mul (1 : Matrix n n k), one_mul, mul_add (ε * Y.toAdd * (1 - ε)), mul_one,
          h_zero, add_zero]
        abel }

lemma coe_radicalHom (hε : IsIdempotentElem ε) (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) = 1 + ε * Y.toAdd * (1 - ε) := rfl

lemma coe_radicalHom_of_mem (hε : IsIdempotentElem ε) {Z : Matrix n n k}
    (hZ : Z ∈ upperBlocks ε) : (radicalHom hε (ofAdd Z) : Matrix n n k) = 1 + Z := by
  have h : ε * Z * (1 - ε) = Z := by
    rw [hZ.1, Matrix.mul_sub, Matrix.mul_one, hZ.2, sub_zero]
  rw [coe_radicalHom, toAdd_ofAdd, h]

lemma coe_radicalHom_mul_idempotent (hε : IsIdempotentElem ε) (Y : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) * ε = ε := by
  rw [coe_radicalHom, Matrix.add_mul, Matrix.one_mul,
    (mul_mul_one_sub_mem_upperBlocks hε Y.toAdd).2, add_zero]

lemma continuous_radicalHom [TopologicalSpace k] [IsTopologicalRing k] (hε : IsIdempotentElem ε) :
    Continuous (radicalHom hε) := by
  refine Continuous.of_coeHom_comp ?_
  change Continuous fun Y : Multiplicative (Matrix n n k) ↦ 1 + ε * Y.toAdd * (1 - ε)
  exact continuous_const.add ((continuous_const.mul continuous_toAdd).mul continuous_const)

/-- Induction on the power: `x^{m+1} - g^{m+1} = (x^m - g^m) x + g^m (x - g)`. -/
lemma aeval_sub_aeval_mem_upperBlocks {g x : Matrix n n k} (hg : ε * (g * ε) = g * ε)
    (hx : x - g ∈ upperBlocks ε) (p : k[X]) : aeval x p - aeval g p ∈ upperBlocks ε := by
  have hxε : x * ε = g * ε := by
    have h := hx.2
    rwa [Matrix.sub_mul, sub_eq_zero] at h
  have hx_keep : ε * (x * ε) = x * ε := by rw [hxε, hg]
  -- `g^m` with `m ≥ 1` keeps the image of `ε`
  have h_keep (m : ℕ) : ε * (g ^ (m + 1) * ε) = g ^ (m + 1) * ε := by
    induction m with
    | zero => simpa using hg
    | succ m ih =>
      have h_split : g ^ (m + 2) * ε = g ^ (m + 1) * ε * (g * ε) := by
        rw [pow_succ, Matrix.mul_assoc, Matrix.mul_assoc (g ^ (m + 1)), hg]
      rw [h_split, ← Matrix.mul_assoc, ih]
  have h_pow (m : ℕ) : x ^ m - g ^ m ∈ upperBlocks ε := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h_left : g ^ m * (x - g) ∈ upperBlocks ε := by
        cases m with
        | zero => simpa using hx
        | succ m => exact mul_mem_upperBlocks_left (h_keep m) hx
      have h : x ^ (m + 1) - g ^ (m + 1) = (x ^ m - g ^ m) * x + g ^ m * (x - g) := by
        rw [pow_succ, pow_succ, Matrix.sub_mul, Matrix.mul_sub]
        abel
      rw [h]
      exact add_mem (mul_mem_upperBlocks_right hx_keep ih) h_left
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine sum_mem fun i _ ↦ ?_
  rw [← smul_sub]
  exact Submodule.smul_mem _ _ (h_pow i)

lemma mul_mul_eq_mul_of_aeval {g : Matrix n n k} {p : k[X]} (h_range : ε * aeval g p = aeval g p)
    (h_fix : aeval g p * ε = ε) : ε * (g * ε) = g * ε := by
  have h_comm : g * aeval g p = aeval g p * g := aeval_semiconj rfl p
  have h : g * ε = aeval g p * (g * ε) :=
    calc g * ε = g * (aeval g p * ε) := by rw [h_fix]
      _ = aeval g p * g * ε := by rw [← Matrix.mul_assoc, h_comm]
      _ = aeval g p * (g * ε) := Matrix.mul_assoc _ _ _
  calc ε * (g * ε) = ε * (aeval g p * (g * ε)) := by rw [← h]
    _ = aeval g p * (g * ε) := by rw [← Matrix.mul_assoc, h_range]
    _ = g * ε := h.symm

/-- With `Z = x - g`, `D = p(x) - p(g)`: `(1 + D) x - g (1 + D) = Z p(x) - p(g) Z = 0`. -/
lemma semiconjBy_one_add_aeval_sub {g x : Matrix n n k} {p : k[X]}
    (h_range : ε * aeval g p = aeval g p) (h_fix : aeval g p * ε = ε)
    (hx : x - g ∈ upperBlocks ε) : SemiconjBy (1 + (aeval x p - aeval g p)) x g := by
  have hD := aeval_sub_aeval_mem_upperBlocks (mul_mul_eq_mul_of_aeval h_range h_fix) hx p
  have h_right : (x - g) * aeval x p = 0 := by
    have h : aeval x p = aeval g p + (aeval x p - aeval g p) := by abel
    rw [h, Matrix.mul_add, mul_eq_zero_of_mem_upperBlocks hx h_range,
      mul_eq_zero_of_mem_upperBlocks hx hD.1, add_zero]
  have h_left : aeval g p * (x - g) = x - g :=
    calc aeval g p * (x - g) = aeval g p * (ε * (x - g)) := by rw [hx.1]
      _ = ε * (x - g) := by rw [← Matrix.mul_assoc, h_fix]
      _ = x - g := hx.1
  have hg_comm : g * aeval g p = aeval g p * g := aeval_semiconj rfl p
  have hx_comm : x * aeval x p = aeval x p * x := aeval_semiconj rfl p
  rw [Matrix.sub_mul, hx_comm] at h_right
  rw [Matrix.mul_sub] at h_left
  change (1 + (aeval x p - aeval g p)) * x = g * (1 + (aeval x p - aeval g p))
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_sub, hg_comm]
  linear_combination (norm := abel) h_right - h_left

lemma radicalHom_mul_mul_sub_mem_upperBlocks (hε : IsIdempotentElem ε) {g : Matrix n n k}
    (hg : ε * (g * ε) = g * ε) (Y Z : Multiplicative (Matrix n n k)) :
    (radicalHom hε Y : Matrix n n k) * g * radicalHom hε Z - g ∈ upperBlocks ε := by
  have hA := mul_mul_one_sub_mem_upperBlocks hε Y.toAdd
  have hB := mul_mul_one_sub_mem_upperBlocks hε Z.toAdd
  rw [coe_radicalHom, coe_radicalHom]
  generalize ε * Y.toAdd * (1 - ε) = A at hA ⊢
  generalize ε * Z.toAdd * (1 - ε) = B at hB ⊢
  have h : (1 + A) * g * (1 + B) - g = A * g + g * B + A * (g * B) := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul,
      Matrix.mul_assoc A g B]
    abel
  rw [h, mul_eq_zero_of_mem_upperBlocks hA (mul_mem_upperBlocks_left hg hB).1, add_zero]
  exact add_mem (mul_mem_upperBlocks_right hg hA) (mul_mem_upperBlocks_left hg hB)

lemma semiconjBy_radicalHom_aeval_sub (hε : IsIdempotentElem ε) {g x : GL n k} {p : k[X]}
    (h_range : ε * aeval (g : Matrix n n k) p = aeval (g : Matrix n n k) p)
    (h_fix : aeval (g : Matrix n n k) p * ε = ε)
    (Y Z : Multiplicative (Matrix n n k)) (hx : x = radicalHom hε Y * g * radicalHom hε Z) :
    SemiconjBy (radicalHom hε (ofAdd (aeval (x : Matrix n n k) p - aeval (g : Matrix n n k) p)))
      x g := by
  have hg := mul_mul_eq_mul_of_aeval h_range h_fix
  have h_mem : (x : Matrix n n k) - g ∈ upperBlocks ε := by
    subst hx
    exact radicalHom_mul_mul_sub_mem_upperBlocks hε hg Y Z
  rw [← SemiconjBy.units_val_iff,
    coe_radicalHom_of_mem hε (aeval_sub_aeval_mem_upperBlocks hg h_mem p)]
  exact semiconjBy_one_add_aeval_sub h_range h_fix h_mem

end New
