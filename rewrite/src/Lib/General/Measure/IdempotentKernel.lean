import Lib.Base

/-!
# Fubini written out; idempotent kernels as projection matrices

A kernel `e` on a group with `e ∗ e = e` and `e g⁻¹ = conj (e g)`: on a finite group this is a
hermitian projection matrix (`New.kernelMatrix`), in general an integral operator
(`New.IsIdempotentKernel`). The Fubini lemmas substitute in the inner integral, then swap.
-/

open MeasureTheory ENNReal ComplexConjugate

namespace New

/-! ## The finite model: a projection matrix -/

/-- The matrix `M x y = e (x⁻¹ y)` of convolution by `e` on a finite group. -/
def kernelMatrix {G : Type*} [Group G] (e : G → ℂ) : Matrix G G ℂ := fun x y ↦ e (x⁻¹ * y)

lemma kernelMatrix_mul_self {G : Type*} [Group G] [Fintype G] {e : G → ℂ}
    (h : ∀ y, ∑ z, e z * e (z⁻¹ * y) = e y) : kernelMatrix e * kernelMatrix e = kernelMatrix e := by
  ext x y
  rw [Matrix.mul_apply]
  unfold kernelMatrix
  rw [← h (x⁻¹ * y), ← Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun _ ↦ rfl)]
  simp [mul_assoc]

lemma kernelMatrix_isHermitian {G : Type*} [Group G] {e : G → ℂ} (h : ∀ g, e g⁻¹ = conj (e g)) :
    (kernelMatrix e).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y ↦ ?_
  unfold kernelMatrix
  rw [← starRingEnd_apply, ← h]
  simp

variable {Z W X : Type*} [MeasurableSpace Z] [MeasurableSpace W]
  {μ : Measure Z} {ν : Measure W} [NormedAddCommGroup X] {F : Z → X}

/-- A strongly measurable function with one bound for its norm. -/
structure IsBoundedMeasurable (F : Z → X) where
  /-- `F` is strongly measurable. -/
  stronglyMeasurable : StronglyMeasurable F
  /-- The norm of `F` is bounded by a constant. -/
  bounded : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C

attribute [fun_prop] IsBoundedMeasurable.stronglyMeasurable

instance : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨one_ne_top⟩

lemma IsBoundedMeasurable.of_continuous [TopologicalSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (h_bound : ∃ C : ℝ, ∀ y : Z, ‖F y‖ ≤ C) (h_cont : Continuous F := by fun_prop) :
    IsBoundedMeasurable F where
  stronglyMeasurable := h_cont.stronglyMeasurable
  bounded := h_bound

lemma IsBoundedMeasurable.comp (hF : IsBoundedMeasurable F) {j : W → Z} (hj : Measurable j) :
    IsBoundedMeasurable fun w : W ↦ F (j w) := by
  obtain ⟨C, hC⟩ := hF.bounded
  exact ⟨hF.stronglyMeasurable.comp_measurable hj, C, fun w ↦ hC _⟩

lemma IsBoundedMeasurable.memLp_top (hF : IsBoundedMeasurable F) : MemLp F ∞ μ := by
  obtain ⟨C, hC⟩ := hF.bounded
  exact memLp_top_of_bound hF.stronglyMeasurable.aestronglyMeasurable C (ae_of_all _ hC)

lemma IsBoundedMeasurable.integrable_mul_comp {F : Z → ℂ} (hF : IsBoundedMeasurable F) {c : W → ℂ}
    (hc : Integrable c ν) (j : W → Z) (hj : Measurable j := by fun_prop) :
    Integrable (fun a : W ↦ c a * F (j a)) ν := by
  obtain ⟨C, hC⟩ := hF.bounded
  exact hc.mul_bdd (hF.comp hj).stronglyMeasurable.aestronglyMeasurable (ae_of_all _ fun a ↦ hC _)

/-- `t² ≤ uv` gives the arithmetic–geometric mean bound `2t ≤ u + v` in `[0, ∞]`. -/
private lemma two_mul_le_add_of_sq_le {t u v : ℝ≥0∞} (h : t ^ 2 ≤ u * v) : 2 * t ≤ u + v := by
  induction u with
  | top => simp
  | coe a =>
    induction v with
    | top => simp
    | coe b =>
      have ht : t ≠ ∞ := by
        intro ht
        rw [ht, top_pow two_ne_zero, ← ENNReal.coe_mul, top_le_iff] at h
        exact ENNReal.coe_ne_top h
      lift t to NNReal using ht
      have h' : (t : ℝ) ^ 2 ≤ a * b := by exact_mod_cast h
      have key : (2 * t : ℝ) ≤ a + b := by
        nlinarith [sq_nonneg ((a : ℝ) - b), t.2, a.2, b.2]
      exact_mod_cast key

/-- Cauchy–Schwarz for lower integrals, by integrating AM–GM over the square. -/
lemma sq_lintegral_le {f g h : Z → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (h_sq : ∀ x : Z, h x ^ 2 ≤ f x * g x) :
    lintegral μ h ^ 2 ≤ lintegral μ f * lintegral μ g := by
  obtain ⟨k, hk, hk_le, hk_eq⟩ := exists_measurable_le_lintegral_eq μ h
  set F := hf.mk f
  set G := hg.mk g
  have hF : Measurable F := hf.measurable_mk
  have hG : Measurable G := hg.measurable_mk
  have h_ae : ∀ᵐ x ∂μ, k x ^ 2 ≤ F x * G x := by
    filter_upwards [hf.ae_eq_mk, hg.ae_eq_mk] with x h1 h2
    rw [show F x = f x from h1.symm, show G x = g x from h2.symm]
    exact (pow_le_pow_left' (hk_le x) 2).trans (h_sq x)
  have h_pair : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 2 * (k x * k y) ≤ F x * G y + G x * F y := by
    filter_upwards [h_ae] with x hx
    filter_upwards [h_ae] with y hy
    refine two_mul_le_add_of_sq_le ?_
    calc (k x * k y) ^ 2 = k x ^ 2 * k y ^ 2 := mul_pow _ _ 2
      _ ≤ (F x * G x) * (F y * G y) := mul_le_mul' hx hy
      _ = (F x * G y) * (G x * F y) := by ring
  have h_int : ∫⁻ x, ∫⁻ y, 2 * (k x * k y) ∂μ ∂μ ≤ ∫⁻ x, ∫⁻ y, (F x * G y + G x * F y) ∂μ ∂μ :=
    lintegral_mono_ae (h_pair.mono fun x hx ↦ lintegral_mono_ae hx)
  have h_left : ∫⁻ x, ∫⁻ y, 2 * (k x * k y) ∂μ ∂μ = 2 * (∫⁻ x, k x ∂μ) ^ 2 := by
    have h1 (x : Z) : ∫⁻ y, 2 * (k x * k y) ∂μ = (2 * ∫⁻ y, k y ∂μ) * k x := by
      simp_rw [← mul_assoc]
      rw [lintegral_const_mul _ hk, mul_right_comm]
    simp_rw [h1]
    rw [lintegral_const_mul _ hk, sq, mul_assoc]
  have h_right : ∫⁻ x, ∫⁻ y, (F x * G y + G x * F y) ∂μ ∂μ
      = 2 * ((∫⁻ x, F x ∂μ) * ∫⁻ x, G x ∂μ) := by
    have h1 (x : Z) : ∫⁻ y, (F x * G y + G x * F y) ∂μ
        = F x * (∫⁻ y, G y ∂μ) + G x * ∫⁻ y, F y ∂μ := by
      rw [lintegral_add_left (hG.const_mul _), lintegral_const_mul _ hG, lintegral_const_mul _ hF]
    simp_rw [h1]
    rw [lintegral_add_left (hF.mul_const _), lintegral_mul_const _ hF, lintegral_mul_const _ hG,
      mul_comm (∫⁻ x, G x ∂μ), two_mul]
  rw [h_left, h_right] at h_int
  rw [hk_eq, lintegral_congr_ae hf.ae_eq_mk, lintegral_congr_ae hg.ae_eq_mk]
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ofNat_ne_top).1 h_int

variable [SFinite μ] [SFinite ν]

/-- Iterated integral of `f ∘ T` for `T` carrying `ν × μ` to `ρ`. -/
lemma _root_.MeasureTheory.MeasurePreserving.integral_integral_comp {Y : Type*}
    [MeasurableSpace Y] [NormedSpace ℝ X] {ρ : Measure Y} {T : W × Z → Y} {f : Y → X}
    (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = ∫ y : Y, f y ∂ρ := by
  rw [← hT.map_eq] at hf ⊢
  have hfT : Integrable (fun z ↦ f (T z)) (ν.prod μ) :=
    (integrable_map_measure hf.aestronglyMeasurable hT.measurable.aemeasurable).1 hf
  rw [integral_map hT.measurable.aemeasurable hf.aestronglyMeasurable, integral_prod _ hfT]

lemma _root_.MeasureTheory.MeasurePreserving.fubini {Y : Type*} [MeasurableSpace Y]
    [NormedSpace ℝ X] {ρ : Measure Y} {T : W × Z → Y} {f : Y → X}
    (hT : MeasurePreserving T (ν.prod μ) ρ) (hf : Integrable f ρ) :
    Integrable (f ∘ T) (ν.prod μ) ∧
    ∫ k : W, ∫ g : Z, f (T (k, g)) ∂μ ∂ν = integral ρ f :=
  ⟨hT.integrable_comp_of_integrable hf, hT.integral_integral_comp hf⟩

/-- The substitution `(k, g) ↦ (k, T k g)` preserves the product measure. -/
private lemma measurePreserving_shear {T : W → Z → Z} (hT_map : ∀ k : W, μ.map (T k) = μ)
    (hT : Measurable T.uncurry) :
    MeasurePreserving (fun p : W × Z ↦ (p.1, T p.1 p.2)) (ν.prod μ) (ν.prod μ) :=
  (MeasurePreserving.id ν).skew_product hT (ae_of_all _ hT_map)

lemma integrable_integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z}
    (hT_map : ∀ k : W, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (k, T k g) ∂ν) μ :=
  ((measurePreserving_shear hT_map hT).integrable_comp_of_integrable hf).integral_prod_right

/-- Swap, then change variables in the inner integral for almost every `k`. -/
lemma integral_integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z}
    (hT_map : ∀ k : W, μ.map (T k) = μ) {f : W × Z → X} (hf : Integrable f (ν.prod μ))
    (hT : Measurable T.uncurry := by fun_prop) :
    ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν := by
  have h_int : Integrable (fun p : W × Z ↦ f (p.1, T p.1 p.2)) (ν.prod μ) :=
    (measurePreserving_shear hT_map hT).integrable_comp_of_integrable hf
  have h_swap : ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, T k g) ∂μ ∂ν :=
    integral_integral_swap h_int.swap
  rw [h_swap]
  refine integral_congr_ae ?_
  filter_upwards [hf.prod_right_ae] with k hk
  have hTk : Measurable (T k) := hT.of_uncurry_left
  have h_sec : AEStronglyMeasurable (fun g ↦ f (k, g)) (μ.map (T k)) := by
    rw [hT_map k]
    exact hk.aestronglyMeasurable
  have h := integral_map hTk.aemeasurable h_sec
  rw [hT_map k] at h
  exact h.symm

lemma integral_skew_product [NormedSpace ℝ X] {T : W → Z → Z} (hT_map : ∀ k : W, μ.map (T k) = μ)
    {f : W × Z → X} (hf : Integrable f (ν.prod μ)) (hT : Measurable T.uncurry := by fun_prop) :
    Integrable (fun g : Z ↦ ∫ k : W, f (k, T k g) ∂ν) μ ∧
    ∫ g : Z, ∫ k : W, f (k, T k g) ∂ν ∂μ = ∫ k : W, ∫ g : Z, f (k, g) ∂μ ∂ν :=
  ⟨integrable_integral_skew_product hT_map hf hT, integral_integral_skew_product hT_map hf hT⟩

omit [SFinite μ] [SFinite ν] in
lemma integrable_mul_smul_comp_mul [Group Z] [MeasurableMul₂ Z] [NormedSpace ℂ X] (j : W → Z)
    {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν) (hα : Integrable α μ)
    (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    Integrable (fun z : W × Z ↦ (k z.1 * α z.2) • F (j z.1 * z.2)) (ν.prod μ) := by
  have hm : Measurable fun z : W × Z ↦ j z.1 * z.2 := (hj.comp measurable_fst).mul measurable_snd
  exact (hk.mul_prod hα).smul_of_top_left (hF.comp hm).memLp_top

lemma integral_smul_integral_swap [Group Z] [MeasurableMul₂ Z] [NormedSpace ℂ X]
    [CompleteSpace X] (j : W → Z) {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν)
    (hα : Integrable α μ) (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, α g • ∫ x : W, k x • F (j x * g) ∂ν ∂μ := by
  have h1 (x : W) : k x • ∫ g, α g • F (j x * g) ∂μ = ∫ g, (k x * α g) • F (j x * g) ∂μ := by
    rw [← integral_smul]
    simp only [smul_smul]
  have h2 (g : Z) : α g • ∫ x, k x • F (j x * g) ∂ν = ∫ x, (k x * α g) • F (j x * g) ∂ν := by
    rw [← integral_smul]
    simp only [smul_smul, mul_comm]
  simp_rw [h1, h2]
  exact integral_integral_swap (integrable_mul_smul_comp_mul j hk hα hF hj)

/-- Translate the inner variable by `j x` first, then exchange the integrals. -/
lemma integral_smul_integral_eq_integral_conv_smul [Group Z] [MeasurableMul₂ Z]
    [MeasurableInv Z] [μ.IsMulLeftInvariant] [NormedSpace ℂ X] [CompleteSpace X] (j : W → Z)
    {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν) (hα : Integrable α μ)
    (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, (∫ x : W, k x * α ((j x)⁻¹ * g) ∂ν) • F g ∂μ := by
  have h_inner (x : W) : k x • ∫ g, α g • F (j x * g) ∂μ
      = ∫ g, (k x * α ((j x)⁻¹ * g)) • F g ∂μ := by
    have h := integral_mul_left_eq_self (μ := μ) (fun g ↦ α ((j x)⁻¹ * g) • F g) (j x)
    simp only [inv_mul_cancel_left] at h
    rw [h, ← integral_smul]
    simp only [smul_smul]
  have h_shear : MeasurePreserving (fun p : W × Z ↦ (p.1, (j p.1)⁻¹ * p.2)) (ν.prod μ)
      (ν.prod μ) :=
    measurePreserving_shear (T := fun x g ↦ (j x)⁻¹ * g) (fun x ↦ map_mul_left_eq_self μ (j x)⁻¹)
      ((hj.comp measurable_fst).inv.mul measurable_snd)
  have h_int : Integrable (fun p : W × Z ↦ (k p.1 * α ((j p.1)⁻¹ * p.2)) • F p.2) (ν.prod μ) :=
    (h_shear.integrable_comp_of_integrable (hk.mul_prod hα)).smul_of_top_left
      (hF.comp measurable_snd).memLp_top
  have h_swap : ∫ x, ∫ g, (k x * α ((j x)⁻¹ * g)) • F g ∂μ ∂ν
      = ∫ g, ∫ x, (k x * α ((j x)⁻¹ * g)) • F g ∂ν ∂μ := integral_integral_swap h_int
  simp_rw [h_inner]
  rw [h_swap]
  simp_rw [integral_smul_const]

lemma integral_conv [Group Z] [MeasurableMul₂ Z] [MeasurableInv Z] [μ.IsMulLeftInvariant]
    [NormedSpace ℂ X] [CompleteSpace X] (j : W → Z) {k : W → ℂ} {α : Z → ℂ} (hk : Integrable k ν)
    (hα : Integrable α μ) (hF : IsBoundedMeasurable F) (hj : Measurable j := by fun_prop) :
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, α g • ∫ x : W, k x • F (j x * g) ∂ν ∂μ ∧
    ∫ x : W, k x • ∫ g : Z, α g • F (j x * g) ∂μ ∂ν =
      ∫ g : Z, (∫ x : W, k x * α ((j x)⁻¹ * g) ∂ν) • F g ∂μ :=
  ⟨integral_smul_integral_swap j hk hα hF hj,
    integral_smul_integral_eq_integral_conv_smul j hk hα hF hj⟩

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasureSpace G] {e : G → ℂ}

/-- A continuous integrable hermitian kernel with `e ∗ δ_x ∗ e = (e x⁻¹ / e 1) e`. -/
structure IsIdempotentKernel (e : G → ℂ) where
  /-- `e` is continuous. -/
  continuous : Continuous e
  /-- `e` is integrable. -/
  integrable : Integrable e
  /-- The value of `e` at `g⁻¹` is the complex conjugate of its value at `g`. -/
  apply_inv (g : G) : e g⁻¹ = conj (e g)
  /-- `e` does not vanish at the identity. -/
  apply_one_ne_zero : e 1 ≠ 0
  /-- With `δ_x` the point mass at `x`, the convolution `e * δ_x * e` is `e x⁻¹ / e 1` times `e`. -/
  convolution_eq (x y : G) : ∫ z : G, e z * e ((z * x)⁻¹ * y) = e x⁻¹ / e 1 * e y

/-- At `x = 1` the reproducing identity is `e ∗ e = e`. -/
lemma IsIdempotentKernel.convolution_self (h : IsIdempotentKernel e) (y : G) :
    ∫ z : G, e z * e (z⁻¹ * y) = e y := by
  have h1 := h.convolution_eq 1 y
  rwa [inv_one, div_self h.apply_one_ne_zero, one_mul, show
    (fun z : G ↦ e z * e ((z * 1)⁻¹ * y)) = fun z ↦ e z * e (z⁻¹ * y) from
      funext fun z ↦ by rw [mul_one]] at h1

end New
