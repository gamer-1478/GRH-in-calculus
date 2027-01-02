import Lib.Base

/-!
# Fourier analysis on matrices over a finite ring

Model: functions on `Mat_{N×a}(R)` are vectors in `ℂ^n`; the Fourier transform is the matrix
`F_{ρ v} = ψ(tr ρv)` of roots of unity.  Orthogonality is rotation invariance of a centre of mass;
Gauss sums of `χ ∘ det` come out of Fourier inversion.
-/

open Matrix Finset Fintype AddChar Function

/-- A character turns a sum of angles into a product of rotations. -/
lemma AddChar.map_sum_eq_prod {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) :=
  map_prod ψ.toMonoidHom (fun i ↦ Multiplicative.ofAdd (f i)) s

namespace New

/-- **Centre of mass.**  If rotating by `c ≠ 1` permutes a finite family of points, their sum is
zero. -/
lemma sum_eq_zero_of_rotation {X : Type*} [Fintype X] (g : X → ℂ) (σ : X ≃ X) {c : ℂ} (hc : c ≠ 1)
    (h : ∀ x, g (σ x) = c * g x) : ∑ x, g x = 0 := by
  have h1 : c * ∑ x, g x = ∑ x, g x := by
    rw [mul_sum, ← Equiv.sum_comp σ g]
    exact sum_congr rfl fun x _ ↦ (h x).symm
  have h2 : (c - 1) * ∑ x, g x = 0 := by rw [sub_mul, one_mul, h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc)

variable {R F a N : Type*} [CommRing R]

/-- A self-dual lattice `O` and a surjection `π : O → R` with kernel `g⁻¹ O` give a primitive
character of `R`. -/
lemma exists_isPrimitive_apply_eq_of_surjective [CommRing F] {O : Subring F} {π : O →+* R}
    {g : F} {ψ : AddChar F ℂ} (hπ_surj : Surjective π) (hπ_ker : ∀ x : O, π x = 0 ↔ g * x.val ∈ O)
    (hψ : ∀ t : F, (∀ s ∈ O, ψ (t * s) = 1) ↔ t ∈ O) :
    ∃ φ : AddChar R ℂ, φ.IsPrimitive ∧ ∀ x : O, φ (π x) = ψ (g * x) := by
  let lift : R → O := surjInv hπ_surj
  have hlift : ∀ r, π (lift r) = r := surjInv_eq hπ_surj
  -- the phase `ψ(g x)` depends only on `π x`
  have hwell : ∀ x y : O, π x = π y → ψ (g * x) = ψ (g * y) := by
    intro x y hxy
    have h1 : g * ((x - y : O) : F) ∈ O := (hπ_ker (x - y)).1 (by rw [map_sub, hxy, sub_self])
    have h2 : ψ (g * ((x - y : O) : F)) = 1 := by
      have := (hψ _).2 h1 1 O.one_mem
      rwa [mul_one] at this
    have h3 : g * (x : F) = g * ((x - y : O) : F) + g * (y : F) := by push_cast; ring
    rw [h3, map_add_eq_mul, h2, one_mul]
  let φ : AddChar R ℂ :=
    { toFun := fun r ↦ ψ (g * (lift r : F))
      map_zero_eq_one' := by
        rw [hwell (lift 0) 0 (by rw [hlift, map_zero])]
        simp
      map_add_eq_mul' := fun r s ↦ by
        rw [hwell (lift (r + s)) (lift r + lift s) (by simp [hlift]), ← map_add_eq_mul,
          ← mul_add]
        push_cast
        rfl }
  have hφ : ∀ x : O, φ (π x) = ψ (g * x) := fun x ↦ hwell _ _ (hlift _)
  refine ⟨φ, fun r hr htriv ↦ hr ?_, hφ⟩
  rw [← hlift r]
  refine (hπ_ker _).2 ((hψ _).1 fun s hs ↦ ?_)
  have h1 := DFunLike.congr_fun htriv (π ⟨s, hs⟩)
  rw [mulShift_apply, AddChar.one_apply] at h1
  nth_rw 1 [← hlift r] at h1
  rw [← map_mul, hφ] at h1
  simpa [mul_assoc] using h1

lemma exists_primitive_residue_addChar [CommRing F] {O : Subring F} {π : O →+* R} {g : F}
    {ψ : AddChar F ℂ} (hπ : Surjective π ∧ ∀ x : O, π x = 0 ↔ g * x.val ∈ O)
    (hψ : ∀ t : F, (∀ s ∈ O, ψ (t * s) = 1) ↔ t ∈ O) :
    ∃ φ : AddChar R ℂ, φ.IsPrimitive ∧ ∀ x : O, φ (π x) = ψ (g * x) :=
  exists_isPrimitive_apply_eq_of_surjective hπ.1 hπ.2 hψ

variable [Fintype R] [DecidableEq R] [Fintype a] [DecidableEq a] [Fintype N] [DecidableEq N]

/-- The (unnormalised) matrix of the finite Fourier transform: a table of roots of unity. -/
noncomputable def Exchange.fourierMat (ψ : AddChar R ℂ) : Matrix (Matrix a N R) (Matrix N a R) ℂ :=
  Matrix.of fun ρ v ↦ ψ (ρ * v).trace

/-- The Fourier transform: the vector `f` multiplied by the table of roots of unity. -/
noncomputable def Exchange.matrixFourier (ψ : AddChar R ℂ) (f : Matrix N a R → ℂ)
    (ρ : Matrix a N R) : ℂ :=
  ∑ v : Matrix N a R, f v * ψ (ρ * v).trace

lemma Exchange.matrixFourier_eq_mulVec (ψ : AddChar R ℂ) (f : Matrix N a R → ℂ) :
    matrixFourier ψ f = fourierMat ψ *ᵥ f := by
  funext ρ
  exact sum_congr rfl fun v _ ↦ mul_comm _ _

variable (χ : MulChar R ℂ) in
/-- `χ` is not constant on any congruence class of units `1 mod a`, `a ≠ 0`. -/
def Exchange.IsPrimitiveMulChar : Prop :=
  ∀ a ≠ (0 : R), ∃ c : R, χ (1 + c * a) ≠ 0 ∧ χ (1 + c * a) ≠ 1

variable {χ : MulChar R ℂ} {ψ : AddChar R ℂ}

/-- Orthogonality of roots of unity along a linear form on vectors. -/
lemma sum_addChar_dotProduct (hψ : ψ.IsPrimitive) (z : a → R) :
    ∑ x : a → R, ψ (z ⬝ᵥ x) = if z = 0 then Fintype.card (a → R) else 0 := by
  split_ifs with hz
  · simp [hz]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 (hψ hi)
    rw [mulShift_apply, AddChar.one_apply] at ht
    rw [Nat.cast_zero]
    -- translating by `t e_i` rotates every phase by `ψ (z_i t) ≠ 1`
    refine sum_eq_zero_of_rotation _ (Equiv.addLeft (Pi.single (M := fun _ ↦ R) i t)) ht
      fun x ↦ ?_
    rw [Equiv.coe_addLeft, dotProduct_add, dotProduct_single, map_add_eq_mul]

/-- Orthogonality on matrices: `tr(ρ v)` is the dot product of the entries. -/
lemma sum_addChar_trace_mul (hψ : ψ.IsPrimitive) (ρ : Matrix a N R) :
    ∑ v : Matrix N a R, ψ (ρ * v).trace = if ρ = 0 then Fintype.card (Matrix N a R) else 0 := by
  split_ifs with hρ
  · simp [hρ]
  · obtain ⟨i, j, hij⟩ : ∃ i j, ρ i j ≠ 0 := by
      by_contra! h
      exact hρ (Matrix.ext h)
    obtain ⟨t, ht⟩ := DFunLike.ne_iff.1 (hψ hij)
    rw [mulShift_apply, AddChar.one_apply] at ht
    rw [Nat.cast_zero]
    refine sum_eq_zero_of_rotation _ (Equiv.addLeft (single j i t)) ht fun v ↦ ?_
    have htr : (ρ * single j i t).trace = ρ i j * t := by
      rw [trace_mul_comm, trace_single_mul, smul_eq_mul, mul_comm]
    rw [Equiv.coe_addLeft, Matrix.mul_add, trace_add, map_add_eq_mul, htr]

/-- **Fourier inversion**: `F² = |V| · (reflection)`. -/
lemma Exchange.matrixFourier_matrixFourier (hψ : ψ.IsPrimitive) (f : Matrix N a R → ℂ)
    (y : Matrix N a R) :
    matrixFourier ψ (matrixFourier ψ f) y = f (-y) * Fintype.card (Matrix a N R) := by
  have hcol : ∀ v : Matrix N a R, ∑ u : Matrix a N R, ψ (u * v).trace * ψ (y * u).trace
      = if v = -y then (Fintype.card (Matrix a N R) : ℂ) else 0 := by
    intro v
    have h1 : ∀ u : Matrix a N R, ψ (u * v).trace * ψ (y * u).trace = ψ ((v + y) * u).trace := by
      intro u
      rw [← map_add_eq_mul, trace_mul_comm u v, ← trace_add, ← Matrix.add_mul]
    rw [sum_congr rfl fun u _ ↦ h1 u, sum_addChar_trace_mul hψ (v + y)]
    simp [add_eq_zero_iff_eq_neg]
  unfold matrixFourier
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum, hcol, mul_ite, mul_zero, Finset.sum_ite_eq', mem_univ, if_true]

/-- The characters `y ↦ ψ (tr (y u))` span all functions. -/
lemma exists_sum_smul_addChar_trace_eq (hψ : ψ.IsPrimitive) (f : Matrix N a R → ℂ) :
    ∃ c : Matrix a N R → ℂ,
      ∑ u : Matrix a N R, c u • (fun y : Matrix N a R ↦ ψ (y * u).trace) = f := by
  let n : ℂ := Fintype.card (Matrix a N R)
  have hn : n ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨Exchange.matrixFourier ψ fun t ↦ f (-t) / n, funext fun y ↦ ?_⟩
  have h := Exchange.matrixFourier_matrixFourier hψ (fun t ↦ f (-t) / n) y
  rw [neg_neg, div_mul_cancel₀ _ hn] at h
  rw [Finset.sum_apply]
  exact h

/-- Left multiplication by a non-invertible matrix over a finite ring kills a nonzero matrix. -/
lemma exists_mul_eq_zero_of_not_isUnit (z : Matrix a a R) (hz : ¬IsUnit z) :
    ∃ D : Matrix a a R, z * D = 0 ∧ ∃ i j : a, D i j ≠ 0 := by
  by_contra! h
  refine hz ?_
  have hinj : Function.Injective fun D : Matrix a a R ↦ z * D := by
    intro D E hDE
    have h0 : z * (D - E) = 0 := by rw [Matrix.mul_sub]; exact sub_eq_zero.2 hDE
    exact sub_eq_zero.1 (Matrix.ext (h _ h0))
  obtain ⟨W, hW⟩ := Finite.injective_iff_surjective.1 hinj 1
  exact IsUnit.of_mul_eq_one _ hW

/-- Covariance: `Ŝ(y) = χ⁻¹(det y) Ŝ(1)` if `S (g d) = χ (det g) S d`. -/
lemma Exchange.matrixFourier_eq_inv_det_mul (hχ : IsPrimitiveMulChar χ) (S : Matrix a a R → ℂ)
    (hS : ∀ (g : GL a R) (d : Matrix a a R), S (g.val * d) = χ g.val.det * S d) (y : Matrix a a R) :
    matrixFourier ψ S y = χ⁻¹ y.det * matrixFourier ψ S 1 := by
  have hshift : ∀ (g : GL a R) (z : Matrix a a R),
      χ g.val.det * matrixFourier ψ S (z * g.val) = matrixFourier ψ S z := by
    intro g z
    unfold matrixFourier
    rw [mul_sum, ← Equiv.sum_comp (Units.mulLeft g) fun d ↦ S d * ψ (z * d).trace]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [Units.mulLeft_apply, hS, Matrix.mul_assoc, mul_assoc]
  have hzero : ∀ z : Matrix a a R, ¬IsUnit z → matrixFourier ψ S z = 0 := by
    intro z hz
    obtain ⟨D, hD, i, j, hij⟩ := exists_mul_eq_zero_of_not_isUnit z hz
    obtain ⟨c, hc0, hc1⟩ := hχ (D i j) hij
    -- the shear `1 + (column j of D) (c e_i)ᵀ` fixes `z` and has determinant `1 + c D_ij`
    let u : a → R := fun l ↦ D l j
    let w : a → R := Pi.single i c
    let g : Matrix a a R := 1 + vecMulVec u w
    have hdet : g.det = 1 + c * D i j := by
      simp only [g, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
      simp [w, u, single_dotProduct]
    have hzu : z *ᵥ u = 0 := by
      funext l
      have := congrFun (congrFun hD l) j
      simpa [mulVec, dotProduct, u, Matrix.mul_apply] using this
    have hfix : z * g = z := by
      rw [show g = 1 + vecMulVec u w from rfl, Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, hzu]
      simp
    have hunit : IsUnit g.det := by
      by_contra h
      exact hc0 (hdet ▸ χ.map_nonunit h)
    have h1 := hshift ((isUnit_iff_isUnit_det g).2 hunit).unit z
    rw [IsUnit.unit_spec, hfix, hdet] at h1
    have h2 : (χ (1 + c * D i j) - 1) * matrixFourier ψ S z = 0 := by
      rw [sub_mul, one_mul, h1, sub_self]
    exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hc1)
  by_cases hy : IsUnit y
  · obtain ⟨g, rfl⟩ := hy
    have h1 := hshift g 1
    rw [Matrix.one_mul] at h1
    have hu : IsUnit g.val.det := (isUnit_iff_isUnit_det _).1 g.isUnit
    have h2 : χ⁻¹ g.val.det * χ g.val.det = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply hu]
    rw [← h1, ← mul_assoc, h2, one_mul]
  · rw [hzero y hy, χ⁻¹.map_nonunit (by rwa [← isUnit_iff_isUnit_det]), zero_mul]

/-- `conj γ · Ŝ(1) = S(1) · #M`, where `γ` is the Gauss sum of `χ ∘ det`. -/
lemma Exchange.star_matrixFourier_det_mul (hψ : ψ.IsPrimitive) (hχ : IsPrimitiveMulChar χ)
    (S : Matrix a a R → ℂ)
    (hS : ∀ (g : GL a R) (d : Matrix a a R), S (g.val * d) = χ g.val.det * S d) :
    star (matrixFourier ψ (fun d : Matrix a a R ↦ χ d.det) 1) * matrixFourier ψ S 1 =
      S 1 * Fintype.card (Matrix a a R) := by
  have h := matrixFourier_matrixFourier hψ S (-1)
  rw [neg_neg] at h
  rw [← h, funext (matrixFourier_eq_inv_det_mul (ψ := ψ) hχ S hS)]
  unfold matrixFourier
  rw [star_sum, sum_mul]
  refine sum_congr rfl fun d _ ↦ ?_
  -- conjugation inverts both kinds of phases
  have hχc : star (χ d.det) = χ⁻¹ d.det := MulChar.star_eq_inv χ ▸ rfl
  have hψc : star (ψ (1 * d).trace) = ψ ((-1) * d).trace := by
    rw [Matrix.neg_mul, trace_neg, map_neg_eq_conj]
    rfl
  rw [star_mul', hχc, hψc]
  simp only [det_one, map_one]
  ring

lemma Exchange.matrixFourier_eq_and_star_mul_eq (hψ : ψ.IsPrimitive) (hχ : IsPrimitiveMulChar χ)
    (S : Matrix a a R → ℂ)
    (hS : ∀ (g : GL a R) (d : Matrix a a R), S (g.val * d) = χ g.val.det * S d) :
    (∀ y : Matrix a a R, matrixFourier ψ S y = χ⁻¹ y.det * matrixFourier ψ S 1) ∧
    star (matrixFourier ψ (fun d : Matrix a a R ↦ χ d.det) 1) * matrixFourier ψ S 1 =
      S 1 * Fintype.card (Matrix a a R) :=
  ⟨matrixFourier_eq_inv_det_mul hχ S hS, star_matrixFourier_det_mul hψ hχ S hS⟩

/-- **Matrix Gauss sums.**  `Ŝ(y) = γ χ⁻¹(det y) S(1)` with `|γ|² = |R|^{n²}`. -/
lemma Exchange.exists_matrixFourier_eq_mul_inv_det (hψ : ψ.IsPrimitive)
    (hχ : IsPrimitiveMulChar χ) :
    ∃ γ : ℂ,
      ‖γ‖ ^ 2 = (Fintype.card R : ℝ) ^ Fintype.card a ^ 2 ∧
      ∀ S : Matrix a a R → ℂ,
        (∀ (g : GL a R) (u : Matrix a a R), S (g.val * u) = χ g.val.det * S u) →
        ∀ y : Matrix a a R, matrixFourier ψ S y = γ * χ⁻¹ y.det * S 1 := by
  set γ : ℂ := matrixFourier ψ (fun u : Matrix a a R ↦ χ u.det) 1 with hγ
  have hχdet : ∀ (g : GL a R) (u : Matrix a a R), χ (g.val * u).det = χ g.val.det * χ u.det :=
    fun g u ↦ by rw [det_mul, map_mul]
  have hsq : star γ * γ = Fintype.card (Matrix a a R) := by
    have := star_matrixFourier_det_mul hψ hχ (fun u : Matrix a a R ↦ χ u.det) hχdet
    simpa [← hγ] using this
  have hcard : Fintype.card (Matrix a a R) = Fintype.card R ^ Fintype.card a ^ 2 := by
    change Fintype.card (a → a → R) = _
    rw [Fintype.card_fun, Fintype.card_fun, ← pow_mul, sq]
  have hne : star γ ≠ 0 := left_ne_zero_of_mul (hsq ▸ Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  refine ⟨γ, ?_, fun S hS y ↦ ?_⟩
  · have h1 : ((‖γ‖ ^ 2 : ℝ) : ℂ) = ((Fintype.card R : ℝ) ^ Fintype.card a ^ 2 : ℝ) := by
      push_cast
      rw [← Complex.conj_mul', ← Complex.star_def, hsq, hcard, Nat.cast_pow]
    exact_mod_cast h1
  · have h1 : matrixFourier ψ S 1 = γ * S 1 := by
      refine mul_left_cancel₀ hne ?_
      rw [star_matrixFourier_det_mul hψ hχ S hS, ← mul_assoc, hsq, mul_comm]
    rw [matrixFourier_eq_inv_det_mul hχ S hS y, h1]
    ring

end New
