import Lib.Adelic.Adeles.AdditiveCharacter

/-!
# Discriminants as determinants: a CM field over its maximal real subfield

Model. A number field is read through its vector of embeddings in `ℂⁿ`; the ring of integers is a
lattice with the trace form `(x, y) ↦ Tr (x y)`; the discriminant is the determinant of the Gram
matrix of a `ℤ`-basis, and the inverse different is the dual lattice.

For a CM field `E` with real subfield `F`, coordinates are `x = a + b δ` with `δ̄ = -δ`, and
multiplication by `x` is the matrix `!![a, b δ²; b, a]`. When `i ∈ 𝓞 E` (`i² = -1`, `ī = -i`) and
`y - ȳ = i`, the pair `(1, y)` is an `𝓞 F`-basis of `𝓞 E`: the lattice is self-dual over `𝓞 F`, and
its Gram determinant over `ℤ` is `(disc F)²` up to sign.
-/

/-! ## Differents and root discriminants -/

namespace New

open NumberField Polynomial Ideal Module Algebra InfinitePlace

variable (K : Type*) {L A : Type*} [Field K] [Field L] [NumberField K] [NumberField L]

/-- If the value `y = f'(x)` divides the different, then `y` generates it and `𝓞 L = A[x]`.
The proof compares "volumes": `conductor · different = (p'(x))`, and `p'(x) g(x) = y`. -/
lemma differentIdeal_eq_span_of_dvd [Algebra K L] [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞 L)]
    [CharZero A] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L] {x y : 𝓞 L}
    (hx : K[(x : L)] = ⊤) (f : A[X]) (hf : aeval x f = 0) (hy : aeval x f.derivative = y)
    (h_dvd : span {y} ∣ differentIdeal A (𝓞 L)) :
    differentIdeal A (𝓞 L) = span {y} ∧ A[x] = ⊤ := by
  have hy_ne : span {y} ≠ (0 : Ideal (𝓞 L)) := fun h ↦
    differentIdeal_ne_bot (A := A) (B := 𝓞 L) (zero_dvd_iff.1 (h ▸ h_dvd))
  obtain ⟨J, hJ⟩ := h_dvd
  obtain ⟨g, hg⟩ : minpoly A x ∣ f := minpoly.isIntegrallyClosed_dvd (.of_finite A x) hf
  have h_factor : aeval x (minpoly A x).derivative * aeval x g = y := by
    rw [← hy, hg, derivative_mul, map_add, map_mul, map_mul, minpoly.aeval, zero_mul, add_zero]
  have h_unit : conductor A x * J * span {aeval x g} = 1 := by
    refine mul_left_cancel₀ hy_ne ?_
    calc span {y} * (conductor A x * J * span {aeval x g})
        = (conductor A x * (span {y} * J)) * span {aeval x g} := by ring
      _ = span {aeval x (minpoly A x).derivative} * span {aeval x g} := by
          rw [← hJ, conductor_mul_differentIdeal A K L x hx]
      _ = span {y} * 1 := by rw [span_singleton_mul_span_singleton, h_factor, mul_one]
  have h_cond : conductor A x = ⊤ :=
    Ideal.isUnit_iff.1 (IsUnit.of_mul_eq_one (J * span {aeval x g}) (by rw [← mul_assoc, h_unit]))
  have hJ_one : J = 1 := by
    rw [Ideal.one_eq_top]
    exact Ideal.isUnit_iff.1 (IsUnit.of_mul_eq_one (conductor A x * span {aeval x g})
      (by rw [← h_unit]; ring))
  exact ⟨by rw [hJ, hJ_one, mul_one], conductor_eq_top_iff_adjoin_eq_top.1 h_cond⟩

/-- A generator `x` of the different of `𝓞 L` over `ℤ` is nonzero. -/
lemma ne_zero_of_differentIdeal_eq_span {x : 𝓞 L} (hx : differentIdeal ℤ (𝓞 L) = span {x}) :
    x ≠ 0 := by
  rintro rfl
  exact differentIdeal_ne_bot (hx.trans (span_singleton_eq_bot.2 rfl))

/-- A prime `P` with `p ∈ P²` divides the different. -/
lemma dvd_differentIdeal_of_mem_sq {P : Ideal (𝓞 L)} {p : ℕ} [Fact p.Prime]
    (hp : (p : 𝓞 L) ∈ P ^ 2) : P ∣ differentIdeal ℤ (𝓞 L) := by
  have h_ram : P ^ 2 ∣ Ideal.map (algebraMap ℤ (𝓞 L)) (span {(p : ℤ)}) := by
    rw [Ideal.dvd_iff_le, Ideal.map_span, Set.image_singleton, span_singleton_le_iff_mem]
    simpa using hp
  have h_base : span {(p : ℤ)} ≠ ⊥ := by simp [(Fact.out : p.Prime).ne_zero]
  have h := pow_sub_one_dvd_differentIdeal ℤ P 2 h_base h_ram
  rwa [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h

/-- The number of infinite places of the number field `K`. -/
noncomputable abbrev Core.numInfPlaces : ℕ := Fintype.card (InfinitePlace K)

/-- A totally complex field: the embeddings come in conjugate pairs, one pair for each place. -/
lemma finrank_eq_two_mul_card_infinitePlace [IsTotallyComplex K] :
    finrank ℚ K = 2 * Core.numInfPlaces K := by
  have h_real : nrRealPlaces K = 0 := nrRealPlaces_eq_zero_iff.2 inferInstance
  rw [Core.numInfPlaces, card_eq_nrRealPlaces_add_nrComplexPlaces, h_real, zero_add,
    IsTotallyComplex.finrank]

/-- The root discriminant `|disc K| ^ (1 / [K : ℚ])` of a totally complex field is positive. -/
lemma rootDiscr_pos [IsTotallyComplex K] : 0 < rootDiscr K := by
  have h : (0 : ℝ) < |(NumberField.discr K : ℝ)| :=
    abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero K))
  unfold rootDiscr
  exact Real.rpow_pos_of_pos (by simpa using h) _

/-- `|disc K| = (rd ^ r)²`. -/
lemma abs_discr_eq_rootDiscr_pow [IsTotallyComplex K] :
    (|NumberField.discr K| : ℝ) = (rootDiscr K ^ Core.numInfPlaces K) ^ 2 := by
  have h_root : rootDiscr K ^ finrank ℚ K = |(NumberField.discr K : ℝ)| := by
    have h := Real.rpow_inv_natCast_pow (abs_nonneg (NumberField.discr K : ℝ))
      (finrank_pos (R := ℚ) (M := K)).ne'
    simpa [rootDiscr] using h
  rw [← pow_mul, mul_comm, ← finrank_eq_two_mul_card_infinitePlace, h_root]

end New

/-! ## A CM field as a plane over its maximal real subfield -/

section RealSubfield

open NumberField MeasureTheory Algebra InfinitePlace IsCMField IsTotallyReal Submodule Finset
  Module Matrix

namespace New

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- The maximal real subfield is the set of vectors fixed by complex conjugation: in every
embedding `φ`, conjugation of `E` is conjugation of `ℂ`. -/
lemma mem_maximalRealSubfield_iff_star_eq {x : E} : x ∈ maximalRealSubfield E ↔ star x = x := by
  have h_emb (φ : E →+* ℂ) : φ (star x) = (starRingEnd ℂ) (φ x) :=
    complexEmbedding_complexConj φ x
  constructor
  · intro h
    obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
    exact φ.injective ((h_emb φ).trans (h φ))
  · intro h φ
    change (starRingEnd ℂ) (φ x) = φ x
    rw [← h_emb, h]

lemma complexConj_apply_eq_star (x : E) : complexConj E x = star x := rfl

/-- There is a nonzero purely imaginary element. -/
lemma exists_skew_element : ∃ δ : E, δ ≠ 0 ∧ star δ = -δ := by
  obtain ⟨y, hy⟩ : ∃ y : E, star y ≠ y := by
    by_contra! h
    exact complexConj_ne_one E (AlgEquiv.ext h)
  exact ⟨y - star y, sub_ne_zero.2 hy.symm, by rw [star_sub, star_star, neg_sub]⟩

/-- Coordinates `x = a + b δ` over the real subfield, and the matrix of multiplication by `x`. -/
lemma exists_coords_maximalRealSubfield (x : E) :
    ∃ (B : Basis (Fin 2) (maximalRealSubfield E) E) (a b s : maximalRealSubfield E) (δ : E),
      star δ = -δ ∧ (s : E) = δ * δ ∧ x = (a : E) + (b : E) * δ ∧
      leftMulMatrix B x = !![a, b * s; b, a] := by
  obtain ⟨δ, hδ, hδ_star⟩ := exists_skew_element (E := E)
  have h_fix {z : E} (hz : star z = z) : z ∈ maximalRealSubfield E :=
    mem_maximalRealSubfield_iff_star_eq.2 hz
  have h_real (a : maximalRealSubfield E) : star (a : E) = a :=
    mem_maximalRealSubfield_iff_star_eq.1 a.2
  have h_sm (a : maximalRealSubfield E) (z : E) : a • z = (a : E) * z := rfl
  have h_two : star (2 : E) = 2 := by norm_num
  have h_coords (z : E) : ∃ a b : maximalRealSubfield E, z = (a : E) + (b : E) * δ := by
    have ha : star ((z + star z) / 2) = (z + star z) / 2 := by
      rw [star_div₀, star_add, star_star, h_two, add_comm]
    have hb : star ((z - star z) / (2 * δ)) = (z - star z) / (2 * δ) := by
      rw [star_div₀, star_sub, star_star, star_mul', h_two, hδ_star, mul_neg, div_neg,
        ← neg_div, neg_sub]
    exact ⟨⟨_, h_fix ha⟩, ⟨_, h_fix hb⟩, by field_simp; ring⟩
  have h_indep : LinearIndependent (maximalRealSubfield E) ![(1 : E), δ] := by
    refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
    rw [h_sm, h_sm, mul_one] at h
    have h' : (a : E) - (b : E) * δ = 0 := by
      simpa [star_add, star_mul', h_real, hδ_star, ← sub_eq_add_neg] using congrArg star h
    have hb : (b : E) * δ = 0 := by linear_combination (h - h') / 2
    have hb0 : (b : E) = 0 := (mul_eq_zero.1 hb).resolve_right hδ
    have ha0 : (a : E) = 0 := by linear_combination h - hb
    exact ⟨Subtype.ext ha0, Subtype.ext hb0⟩
  have h_span : ⊤ ≤ span (maximalRealSubfield E) (Set.range ![(1 : E), δ]) := by
    intro z _
    obtain ⟨a, b, rfl⟩ := h_coords z
    have h1 : (1 : E) ∈ span (maximalRealSubfield E) (Set.range ![(1 : E), δ]) :=
      subset_span ⟨0, rfl⟩
    have h2 : δ ∈ span (maximalRealSubfield E) (Set.range ![(1 : E), δ]) :=
      subset_span ⟨1, rfl⟩
    have := add_mem (smul_mem _ a h1) (smul_mem _ b h2)
    rwa [h_sm, h_sm, mul_one] at this
  let B := Basis.mk h_indep h_span
  have hB0 : B 0 = 1 := by simp [B]
  have hB1 : B 1 = δ := by simp [B]
  obtain ⟨a, b, hx⟩ := h_coords x
  have hs : star (δ * δ) = δ * δ := by rw [star_mul', hδ_star, neg_mul_neg]
  let s : maximalRealSubfield E := ⟨δ * δ, h_fix hs⟩
  refine ⟨B, a, b, s, δ, hδ_star, rfl, hx, ?_⟩
  have h0 : x * B 0 = a • B 0 + b • B 1 := by rw [hB0, hB1, h_sm, h_sm, mul_one, mul_one, hx]
  have h1 : x * B 1 = (b * s) • B 0 + a • B 1 := by
    rw [hB0, hB1, h_sm, h_sm, mul_one, hx]
    push_cast [s]
    ring
  ext i j
  rw [leftMulMatrix_eq_repr_mul]
  fin_cases j
  · rw [h0]; fin_cases i <;> simp
  · rw [h1]; fin_cases i <;> simp

/-- The trace from a CM field to its maximal real subfield is `x + x̄`: the trace of the matrix. -/
lemma trace_maximalRealSubfield_eq_add_star (x : E) :
    (trace (maximalRealSubfield E) E x : E) = x + star x := by
  obtain ⟨B, a, b, s, δ, hδ, -, hx, hM⟩ := exists_coords_maximalRealSubfield x
  have h_real (c : maximalRealSubfield E) : star (c : E) = c :=
    mem_maximalRealSubfield_iff_star_eq.1 c.2
  rw [trace_eq_matrix_trace B, hM, Matrix.trace_fin_two_of]
  push_cast
  rw [hx, star_add, star_mul', h_real, h_real, hδ]
  ring

/-- The norm from a CM field to its maximal real subfield is `x x̄`: the determinant. -/
lemma norm_maximalRealSubfield_eq_mul_star (x : E) :
    (Algebra.norm (maximalRealSubfield E) x : E) = x * star x := by
  obtain ⟨B, a, b, s, δ, hδ, hs, hx, hM⟩ := exists_coords_maximalRealSubfield x
  have h_real (c : maximalRealSubfield E) : star (c : E) = c :=
    mem_maximalRealSubfield_iff_star_eq.1 c.2
  rw [norm_eq_matrix_det B, hM, det_fin_two_of]
  push_cast
  rw [hs, hx, star_add, star_mul', h_real, h_real, hδ]
  ring

/-- Cramer's rule for the system `x + x̄ = t₀`, `y x + ȳ x̄ = t₁`: if `x` pairs integrally with
`𝓞 E` under the trace, then `(y - ȳ) x` is an algebraic integer. -/
lemma isIntegral_sub_star_mul_of_mem_traceDual (y : 𝓞 E) {x : E}
    (hx : x ∈ traceDual (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
      (1 : Submodule (𝓞 E) E)) :
    IsIntegral ℤ ((y - star y : 𝓞 E) * x) := by
  have key (u : 𝓞 E) : IsIntegral ℤ (x * u + star (x * u)) := by
    obtain ⟨t, ht⟩ := Submodule.mem_traceDual.1 hx (u : E) (Submodule.mem_one.2 ⟨u, rfl⟩)
    rw [← trace_maximalRealSubfield_eq_add_star, ← traceForm_apply, ← ht]
    exact (t.isIntegral_coe).algebraMap
  have h_star : ((star y : 𝓞 E) : E) = star (y : E) := by simp
  have h_cramer : ((y - star y : 𝓞 E) : E) * x =
      (x * y + star (x * y)) - (star y : 𝓞 E) * (x * (1 : 𝓞 E) + star (x * (1 : 𝓞 E))) := by
    simp only [map_sub, map_one, mul_one, star_mul', h_star]
    ring
  rw [h_cramer]
  exact (key y).sub ((star y).isIntegral_coe.mul (key 1))

/-- With a skew unit `i = y - ȳ`, the trace dual of `𝓞 E` over `𝓞 E⁺` is `𝓞 E` itself
(a unimodular lattice), so the different is trivial. -/
lemma differentIdeal_eq_top_of_add_star_eq_one {i β : 𝓞 E} (hi_sq : i * i = -1)
    (hi_star : star i = -i) (hβ : β + star β = 1) :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by
  have h_sub : i * β - star (i * β) = i := by
    rw [star_mul', hi_star, neg_mul, sub_neg_eq_add, ← mul_add, hβ, mul_one]
  have h_dual : traceDual (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E)
      (1 : Submodule (𝓞 E) E) = 1 := by
    refine le_antisymm (fun x hx ↦ ?_) Submodule.one_le_traceDual_one
    have h1 := isIntegral_sub_star_mul_of_mem_traceDual (i * β) hx
    rw [h_sub] at h1
    have hi_sq' : (i : E) * (i : E) = -1 := by
      simpa using congrArg (fun z : 𝓞 E ↦ (z : E)) hi_sq
    have h_x : x = -((i : E) * ((i : E) * x)) := by rw [← mul_assoc, hi_sq']; ring
    have hx_int : IsIntegral ℤ x := h_x ▸ (i.isIntegral_coe.mul h1).neg
    exact Submodule.mem_one.2 ⟨⟨x, hx_int⟩, rfl⟩
  have h_one : (1 : Submodule (𝓞 E) E) / 1 = 1 := by
    refine le_antisymm (fun z hz ↦ ?_) fun z hz ↦ ?_
    · simpa using Submodule.mem_div_iff_forall_mul_mem.1 hz 1 (Submodule.one_le.1 le_rfl)
    · exact Submodule.mem_div_iff_forall_mul_mem.2 fun w hw ↦ by
        simpa using Submodule.mul_mem_mul hz hw
  refine IsFractionRing.coeSubmodule_injective (𝓞 E) E ?_
  rw [coeSubmodule_differentIdeal (𝓞 (maximalRealSubfield E)) (maximalRealSubfield E), h_dual,
    h_one, IsLocalization.coeSubmodule_top]

/-- A CM field that contains a primitive root of unity of order `5040` has trivial different over
its maximal real subfield. -/
@[simp]
lemma differentIdeal_eq_top [HasPrimitiveRoot5040 E] :
    differentIdeal (𝓞 (maximalRealSubfield E)) (𝓞 E) = ⊤ := by
  obtain ⟨i, hi_sq, hi_star⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  obtain ⟨ω, hω, -⟩ := HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two (E := E)
  exact differentIdeal_eq_top_of_add_star_eq_one hi_sq hi_star hω

/-- If `y - ȳ = i` is a skew unit, then `(1, y)` is a basis of the integer lattice of `E` over that
of its real subfield: `b = -i (z - z̄)`, `a = z - b y`. -/
lemma exists_basis_of_skew_unit {i y : 𝓞 E} (hi_sq : i * i = -1) (hi_star : star i = -i)
    (hy : y - star y = i) :
    ∃ B : Basis (Fin 2) (𝓞 (maximalRealSubfield E)) (𝓞 E), B 0 = 1 ∧ B 1 = y := by
  have h_iff (a : 𝓞 E) :
      star a = a ↔ ∃ a₀ : 𝓞 (maximalRealSubfield E), algebraMap _ (𝓞 E) a₀ = a :=
    IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) a
  have h_real (a₀ : 𝓞 (maximalRealSubfield E)) :
      star (algebraMap _ (𝓞 E) a₀) = algebraMap _ (𝓞 E) a₀ := (h_iff _).2 ⟨a₀, rfl⟩
  have hy_star : star y = y - i := by rw [← hy]; ring
  have h_indep : LinearIndependent (𝓞 (maximalRealSubfield E)) ![(1 : 𝓞 E), y] := by
    refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, mul_one] at h
    have h' := congrArg star h
    rw [star_add, star_mul', h_real, h_real, star_zero, hy_star] at h'
    have hb : algebraMap _ (𝓞 E) b * i = 0 := by linear_combination h - h'
    have hb0 : algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) b = 0 := by
      linear_combination (-i) * hb - algebraMap _ (𝓞 E) b * hi_sq
    have ha0 : algebraMap (𝓞 (maximalRealSubfield E)) (𝓞 E) a = 0 := by
      linear_combination h - y * hb0
    exact ⟨(FaithfulSMul.algebraMap_injective _ (𝓞 E)) (ha0.trans (map_zero _).symm),
      (FaithfulSMul.algebraMap_injective _ (𝓞 E)) (hb0.trans (map_zero _).symm)⟩
  have h_span : ⊤ ≤ span (𝓞 (maximalRealSubfield E)) (Set.range ![(1 : 𝓞 E), y]) := by
    intro z _
    have hb : star (-i * (z - star z)) = -i * (z - star z) := by
      rw [star_mul', star_neg, star_sub, star_star, hi_star]; ring
    have ha : star (z - -i * (z - star z) * y) = z - -i * (z - star z) * y := by
      rw [star_sub, star_mul', hb, hy_star]
      linear_combination (-(z - star z)) * hi_sq
    obtain ⟨a₀, ha₀⟩ := (h_iff _).1 ha
    obtain ⟨b₀, hb₀⟩ := (h_iff _).1 hb
    have h_z : z = a₀ • (1 : 𝓞 E) + b₀ • y := by
      rw [Algebra.smul_def, Algebra.smul_def, ha₀, hb₀]; ring
    rw [h_z]
    exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩)) (smul_mem _ _ (subset_span ⟨1, rfl⟩))
  exact ⟨Basis.mk h_indep h_span, by simp, by simp⟩

/-- A block Gram determinant: `det [[2, T], [T, S]] = det (2 S - T²)` for commuting blocks, here
in the case `2 S - T² = -1`. -/
lemma det_fromBlocks_two_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (T S : Matrix ι ι ℤ)
    (h : S * 2 - T * T = -1) :
    (fromBlocks (2 : Matrix ι ι ℤ) T T S).det = (-1) ^ Fintype.card ι := by
  have h_two : (2 : Matrix ι ι ℤ).det ≠ 0 := by
    have : (2 : Matrix ι ι ℤ) = (2 : ℤ) • 1 := by rw [two_smul, one_add_one_eq_two]
    rw [this, det_smul, det_one, mul_one]
    exact pow_ne_zero _ two_ne_zero
  have h_mul : fromBlocks (2 : Matrix ι ι ℤ) T T S * fromBlocks 1 (-T) 0 2 =
      fromBlocks 2 0 T (-1) := by
    rw [fromBlocks_multiply, ← h]
    congr 1 <;> noncomm_ring
  have h_det := congrArg Matrix.det h_mul
  rw [det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_zero₁₂, det_neg, det_one,
    mul_one, mul_comm (2 : Matrix ι ι ℤ).det] at h_det
  exact mul_right_cancel₀ h_two h_det

/-- If the CM field `E` contains a primitive root of unity of order `5040`, its discriminant is, up
to sign, the square of that of its maximal real subfield: a Gram determinant computation in the
basis `(c_k, c_k y)`. -/
lemma abs_discr_eq_discr_maximalRealSubfield_sq [HasPrimitiveRoot5040 E] :
    |NumberField.discr E| = NumberField.discr (maximalRealSubfield E) ^ 2 := by
  classical
  obtain ⟨i, hi_sq, hi_star⟩ := HasPrimitiveRoot5040.exists_mul_self_eq_neg_one (E := E)
  obtain ⟨ω, hω, -⟩ := HasPrimitiveRoot5040.exists_add_star_eq_one_mul_star_eq_two (E := E)
  set y : 𝓞 E := i * ω with hy_def
  have hy : y - star y = i := by
    rw [hy_def, star_mul', hi_star, neg_mul, sub_neg_eq_add, ← mul_add, hω, mul_one]
  obtain ⟨B, hB0, hB1⟩ := exists_basis_of_skew_unit hi_sq hi_star hy
  have h_iff (a : 𝓞 E) :
      star a = a ↔ ∃ a₀ : 𝓞 (maximalRealSubfield E), algebraMap _ (𝓞 E) a₀ = a :=
    IsCMField.ringOfIntegersComplexConj_eq_self_iff (K := E) a
  obtain ⟨t, ht⟩ := (h_iff (y + star y)).1 (by rw [star_add, star_star, add_comm])
  obtain ⟨n, hn⟩ := (h_iff (y * star y)).1 (by rw [star_mul', star_star, mul_comm])
  have h_quad : y * y = t • y - n • (1 : 𝓞 E) := by
    rw [Algebra.smul_def, Algebra.smul_def, ht, hn]; ring
  have h_disc : t * t - 4 * n = -1 := by
    refine FaithfulSMul.algebraMap_injective (𝓞 (maximalRealSubfield E)) (𝓞 E) ?_
    rw [map_sub, map_mul, map_mul, map_neg, map_one, map_ofNat, ht, hn]
    linear_combination (y - star y + i) * hy + hi_sq
  set tr := trace (𝓞 (maximalRealSubfield E)) (𝓞 E) with htr
  have h_one : tr 1 = 2 := by
    have h := trace_algebraMap_of_basis B (1 : 𝓞 (maximalRealSubfield E))
    rw [map_one] at h
    simpa [htr] using h
  have h_y : tr y = t := by
    have h0 : y * B 0 = B 1 := by rw [hB0, hB1, mul_one]
    have h1 : y * B 1 = t • B 1 - n • B 0 := by rw [hB0, hB1, h_quad]
    rw [htr, trace_eq_matrix_trace B, Matrix.trace_fin_two, leftMulMatrix_eq_repr_mul,
      leftMulMatrix_eq_repr_mul, h0, h1]
    simp
  have h_yy : tr (y * y) = t * t - 2 * n := by
    rw [h_quad, map_sub, map_smul, map_smul, h_y, h_one, smul_eq_mul, smul_eq_mul, mul_comm n]
  let c := RingOfIntegers.basis (maximalRealSubfield E)
  let ι := Free.ChooseBasisIndex ℤ (𝓞 (maximalRealSubfield E))
  let b : Basis (ι × Fin 2) ℤ (𝓞 E) := c.smulTower B
  let G : Matrix ι ι ℤ := traceMatrix ℤ c
  let M := leftMulMatrix c
  have h_pair (a : 𝓞 (maximalRealSubfield E)) (k k' : ι) :
      trace ℤ (𝓞 (maximalRealSubfield E)) (c k * c k' * a) = (G * M a) k k' := by
    have h_exp : a * c k' = ∑ m, M a m k' • c m := by
      conv_lhs => rw [← c.sum_repr (a * c k')]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [leftMulMatrix_eq_repr_mul]
    rw [mul_assoc, mul_comm (c k'), h_exp, Finset.mul_sum, map_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm, map_zsmul, smul_eq_mul, mul_comm]
    rfl
  have h_gram (k k' : ι) (j l : Fin 2) (a : 𝓞 (maximalRealSubfield E))
      (ha : tr (B j * B l) = a) : traceMatrix ℤ b (k, j) (k', l) = (G * M a) k k' := by
    rw [traceMatrix_apply, traceForm_apply, ← trace_trace (R := ℤ)
      (S := 𝓞 (maximalRealSubfield E))]
    simp only [b, Basis.smulTower_apply]
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul, ← htr, ha, h_pair]
  let e : ι ⊕ ι ≃ ι × Fin 2 :=
    { toFun := Sum.elim (fun k ↦ (k, 0)) (fun k ↦ (k, 1))
      invFun := fun p ↦ if p.2 = 0 then .inl p.1 else .inr p.1
      left_inv := by rintro (k | k) <;> simp
      right_inv := by rintro ⟨k, j⟩; fin_cases j <;> simp }
  have h_blocks : (traceMatrix ℤ b).submatrix e e =
      fromBlocks G 0 0 G * fromBlocks (M 2) (M t) (M t) (M (t * t - 2 * n)) := by
    rw [fromBlocks_multiply]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    ext (k | k) (k' | k') <;>
      simp only [submatrix_apply, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr,
        fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    · exact h_gram k k' 0 0 2 (by rw [hB0, one_mul, h_one])
    · exact h_gram k k' 0 1 t (by rw [hB0, hB1, one_mul, h_y])
    · exact h_gram k k' 1 0 t (by rw [hB0, hB1, mul_one, h_y])
    · exact h_gram k k' 1 1 _ (by rw [hB1, h_yy])
  have h_det : (traceMatrix ℤ b).det = G.det ^ 2 * (-1) ^ Fintype.card ι := by
    rw [← det_submatrix_equiv_self e, h_blocks, det_mul, det_fromBlocks_zero₂₁, map_ofNat,
      det_fromBlocks_two_eq, sq]
    have h_neg : (t * t - 2 * n) * 2 - t * t = -1 := by linear_combination h_disc
    have := congrArg M h_neg
    rwa [map_sub, map_mul, map_mul, map_ofNat, map_neg, map_one] at this
  have hE : NumberField.discr E = G.det ^ 2 * (-1) ^ Fintype.card ι := by
    rw [← NumberField.discr_eq_discr E b, Algebra.discr_def, h_det]
  have hF : NumberField.discr (maximalRealSubfield E) = G.det := by
    rw [← NumberField.discr_eq_discr (maximalRealSubfield E) c, Algebra.discr_def]
  rw [hE, hF, abs_mul, abs_pow (-1 : ℤ), abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg
    (sq_nonneg _)]

/-- `volÔ E = 2 ^ r₂ / √|disc E| = (rd / 2) ^ (-r)`. -/
lemma volÔ_eq : (volÔ E : ℝ) = ((rootDiscr E / 2) ^ Core.numInfPlaces E)⁻¹ := by
  have h_places : nrComplexPlaces E = Core.numInfPlaces E := by
    have h := finrank_eq_two_mul_card_infinitePlace E
    rw [IsTotallyComplex.finrank] at h
    omega
  have h_sqrt : Real.sqrt |(NumberField.discr E : ℝ)| = rootDiscr E ^ Core.numInfPlaces E := by
    rw [abs_discr_eq_rootDiscr_pow, Real.sqrt_sq (pow_nonneg (rootDiscr_pos E).le _)]
  have h_vol : (volÔ E : ℝ) =
      2 ^ nrComplexPlaces E / Real.sqrt |(NumberField.discr E : ℝ)| := by
    simp [volÔ, Int.norm_eq_abs]
  rw [h_vol, h_sqrt, h_places, div_pow, inv_div]

open scoped Classical in
/-- The Minkowski space of `E⁺` is the space of real functions on the infinite places of `E`, and
`a ∈ E⁺` is the vector `(Re Φ_v a)_v`. -/
lemma exists_mixedEquiv_maximalRealSubfield {E : Type*} [Field E] [CMType E] :
    ∃ e : mixedEmbedding.mixedSpace (maximalRealSubfield E) ≃ₗ[ℝ] InfinitePlace E → ℝ,
      MeasurePreserving e ∧
      ∀ a : maximalRealSubfield E,
        e (mixedEmbedding (maximalRealSubfield E) a) =
          fun v : InfinitePlace E ↦ (Φ v (a : E)).re := by
  have h_no_complex : IsEmpty {w : InfinitePlace (maximalRealSubfield E) // w.IsComplex} :=
    ⟨fun w ↦ (not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal w.1)⟩
  let τ : InfinitePlace E ≃ {w : InfinitePlace (maximalRealSubfield E) // w.IsReal} :=
    (equivInfinitePlace E).trans (Equiv.subtypeUnivEquiv IsTotallyReal.isReal).symm
  let drop : mixedEmbedding.mixedSpace (maximalRealSubfield E) ≃ₗ[ℝ]
      ({w : InfinitePlace (maximalRealSubfield E) // w.IsReal} → ℝ) := LinearEquiv.prodUnique
  have h_drop : MeasurePreserving drop := ⟨measurable_fst, by
    change Measure.map Prod.fst _ = _
    simp [volume]⟩
  refine ⟨drop ≪≫ₗ LinearEquiv.funCongrLeft ℝ ℝ τ,
    ((volume_measurePreserving_piCongrLeft _ τ).symm _).comp h_drop, fun a ↦ funext fun v ↦ ?_⟩
  let ψ : maximalRealSubfield E →+* ℂ := (Φ v).comp (algebraMap (maximalRealSubfield E) E)
  have hψ : ComplexEmbedding.IsReal ψ := RingHom.ext fun x ↦ x.2 (Φ v)
  have h_place : (τ v).1 = InfinitePlace.mk ψ := by
    change (InfinitePlace.mk ψ) = _ at *
    simp [ψ, τ, ← comap_mk, mk_Φ]
  have h_emb : (τ v).1.embedding = ψ := by rw [h_place, embedding_mk_eq_of_isReal hψ]
  have h_val : (embedding_of_isReal (τ v).2 a : ℂ) = ψ a := by
    rw [embedding_of_isReal_apply, h_emb]
  change embedding_of_isReal (τ v).2 a = (ψ a).re
  rw [← h_val, Complex.ofReal_re]

end New

end RealSubfield

/-! ## Complex embeddings of a totally complex field in conjugate pairs -/

section Embeddings

open NumberField Polynomial ComplexEmbedding InfinitePlace Finset

namespace New.Variety

@[simp, grind]
lemma conjugate_ne_self {E : Type*} [Field E] [IsTotallyComplex E] (σ : E →+* ℂ) :
    conjugate σ ≠ σ := fun h ↦ IsTotallyComplex.complexEmbedding_not_isReal σ h

/-- The coordinates of the vector of embeddings are indexed by `places × {Φ, Φ̄}`. -/
@[to_additive]
lemma prod_embeddings_eq_prod_pairs {E : Type*} [Field E] [IsTotallyComplex E] [NumberField E]
    [PlaceEmbedding E] {M : Type*} [CommMonoid M] (F : (E →+* ℂ) → M) :
    ∏ σ : E →+* ℂ, F σ = ∏ v : InfinitePlace E, F (Φ v) * F (conjugate (Φ v)) := by
  classical
  let g : InfinitePlace E × Bool → (E →+* ℂ) := fun p ↦ bif p.2 then conjugate (Φ p.1) else Φ p.1
  have h_mk (p : InfinitePlace E × Bool) : InfinitePlace.mk (g p) = p.1 := by
    obtain ⟨v, _ | _⟩ := p <;> simp [g, mk_conjugate_eq]
  have h_inj : Function.Injective g := by
    rintro ⟨v, s⟩ ⟨v', s'⟩ h
    obtain rfl : v = v' := by simpa only [h_mk] using congrArg InfinitePlace.mk h
    cases s <;> cases s' <;> simp only [g, cond_true, cond_false] at h <;> first
      | rfl
      | exact absurd h (conjugate_ne_self _)
      | exact absurd h.symm (conjugate_ne_self _)
  have h_surj : Function.Surjective g := fun σ ↦ by
    rcases mk_eq_iff.1 (mk_Φ (InfinitePlace.mk σ)) with h | h
    · exact ⟨(.mk σ, false), h⟩
    · exact ⟨(.mk σ, true), h⟩
  rw [← Fintype.prod_bijective g ⟨h_inj, h_surj⟩ (fun p ↦ F (g p)) F fun _ ↦ rfl,
    Fintype.prod_prod_type]
  refine prod_congr rfl fun v _ ↦ ?_
  rw [Fintype.prod_bool, mul_comm]
  rfl

/-- Conjugating the embedding conjugates the roots: conjugate the factorisation into linear
factors. -/
lemma roots_map_conjugate {E : Type*} [Field E] [IsTotallyComplex E] (P : E[X]) (σ : E →+* ℂ) :
    (P.map (conjugate σ)).roots = (P.map σ).roots.map star := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have h_conj : P.map (conjugate σ) = (P.map σ).map (starRingEnd ℂ) := by
    ext n
    simp [coeff_map, conjugate_coe_eq]
  have h_split := (IsAlgClosed.splits (P.map σ)).eq_prod_roots
  have h_lead : (starRingEnd ℂ) (P.map σ).leadingCoeff ≠ 0 :=
    (map_ne_zero _).2 (leadingCoeff_ne_zero.2 ((Polynomial.map_ne_zero_iff σ.injective).2 hP))
  have h_factor : (P.map σ).map (starRingEnd ℂ) = C ((starRingEnd ℂ) (P.map σ).leadingCoeff) *
      (((P.map σ).roots.map star).map fun r ↦ X - C r).prod := by
    conv_lhs => rw [h_split]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun r _ ↦ by simp
  rw [h_conj, h_factor, roots_C_mul _ h_lead, roots_multiset_prod_X_sub_C]

end New.Variety

end Embeddings
