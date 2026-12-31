import Lib.Adelic.Witt.WittTheorem

/-!
# The measure `δ(h(x,x) - Γ) dx` on a hermitian quadric

The quadric measure is the limit (mass of the shell `h(x,x) ∈ N`)/(volume of `N`). For `h` a
hyperbolic plane plus `T` it is computed in the chart `x = (s, t, w)`, `t` a unit, where `h(x,x) = Γ`
is linear in `s`. Real model: `New.tendsto_sphere_shell` (spheres in ℝⁿ). Residue model:
`New.card_hyperbolic_quadric` (solutions over `ZMod p^k`).
-/

namespace New

open MeasureTheory Filter Topology

/-- The volume of the ball `|x|² < r` in `ℝⁿ` is `r^{n/2}` times that of the unit ball. -/
lemma volume_normSq_lt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 < r}
      = ENNReal.ofReal (r ^ ((n : ℝ) / 2)) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  have h_set : {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 < r} = Metric.ball 0 (Real.sqrt r) := by
    ext x
    rw [Set.mem_setOf_eq, mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _)]
  rw [h_set, Measure.addHaar_ball_of_pos volume _ (Real.sqrt_pos.2 hr), finrank_euclideanSpace_fin,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le, one_div_mul_eq_div]

/-- Surface density of the sphere `|x|² = Γ` as (volume of a thin shell)/(its thickness). -/
theorem tendsto_sphere_shell (n : ℕ) {Γ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (fun ε : ℝ ↦
        ((volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 < Γ + ε}).toReal
          - (volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 < Γ}).toReal) / ε)
      (𝓝[≠] 0)
      (𝓝 ((n : ℝ) / 2 * Γ ^ ((n : ℝ) / 2 - 1)
        * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal)) := by
  set v := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal with hv
  have hV (r : ℝ) (hr : 0 < r) :
      (volume {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ^ 2 < r}).toReal = r ^ ((n : ℝ) / 2) * v := by
    rw [volume_normSq_lt n hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]
  have hd : HasDerivAt (fun r : ℝ ↦ r ^ ((n : ℝ) / 2) * v)
      ((n : ℝ) / 2 * Γ ^ ((n : ℝ) / 2 - 1) * v) Γ :=
    (Real.hasDerivAt_rpow_const (Or.inl hΓ.ne')).mul_const v
  refine (hasDerivAt_iff_tendsto_slope_zero.1 hd).congr' ?_
  have h_near : ∀ᶠ ε : ℝ in 𝓝[≠] 0, 0 < Γ + ε := by
    have h : ∀ᶠ ε : ℝ in 𝓝 0, -Γ < ε := eventually_gt_nhds (neg_lt_zero.2 hΓ)
    exact (h.filter_mono nhdsWithin_le_nhds).mono fun ε h ↦ by linarith
  filter_upwards [h_near] with ε hε
  rw [hV _ hε, hV _ hΓ, smul_eq_mul, inv_mul_eq_div]

/-- Residue model of the chart: on `s t + q(w) = Γ` with `t` a unit, `s` is determined. -/
lemma card_hyperbolic_quadric {R W : Type*} [CommRing R] (q : W → R) (Γ : R) :
    Nat.card {x : R × Rˣ × W // x.1 * x.2.1 + q x.2.2 = Γ} = Nat.card Rˣ * Nat.card W := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x ↦ x.1.2
      invFun := fun y ↦ ⟨((Γ - q y.2) * ↑y.1⁻¹, y), by
        show (Γ - q y.2) * ↑y.1⁻¹ * ↑y.1 + q y.2 = Γ
        rw [Units.inv_mul_cancel_right, sub_add_cancel]⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext ?_ rfl)
      right_inv := fun y ↦ rfl }
  show (Γ - q x.1.2.2) * ↑x.1.2.1⁻¹ = x.1.1
  rw [← x.2, add_sub_cancel_right, Units.mul_inv_cancel_right]

end New

namespace New.Floors

/-- A choice of an element τ = `element` with τ + τ̄ = 1 in a commutative ring with involution. -/
class TraceOne (A : Type*) [CommRing A] [StarRing A] where
  /-- The chosen element τ. -/
  element : A
  /-- τ has trace one: τ + τ̄ = 1. -/
  element_add_star : element + star element = 1

instance {A : Type*} [Field A] [CharZero A] [StarRing A] : TraceOne A where
  element := 2⁻¹
  element_add_star := by
    rw [star_inv₀, star_ofNat]
    norm_num

open Matrix MeasureTheory Measure ENNReal Sum Ring Units Function Set TraceOne

variable (A : Type) [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]

/-- A place: a locally compact star ring with Haar volume, trace-one element, skew unit, Haar
measure on skew elements, module of `det`, additive character and a Fourier-kernel bound. -/
class Place extends IsTopologicalRing A, ContinuousStar A, LocallyCompactSpace A, PolishSpace A,
  BorelSpace A, (volume : Measure A).IsAddHaarMeasure, TraceOne A where
  /-- A unit δ, skew by `star_skewUnit`. -/
  skewUnit : Aˣ
  /-- A measure ν on the skew elements, Haar by `haar`. -/
  skewMeasure : Measure (skewAdjoint A)
  /-- The modulus, a multiplicative map to [0, ∞]. -/
  modulus : A →* ℝ≥0∞
  /-- An additive character ψ. -/
  ψ : AddChar A ℂ
  /-- A bound for the L¹ norm of the Fourier transform of the kernel in
  `exists_plancherel_kernel`. -/
  kernelBound : ℝ≥0∞
  /-- ν is an additive Haar measure. -/
  [haar : IsAddHaarMeasure skewMeasure]
  /-- ψ is continuous. -/
  continuous_psi : Continuous ψ
  /-- The modulus is measurable. -/
  measurable_modulus : Measurable modulus
  /-- δ is skew: δ̄ = −δ. -/
  star_skewUnit : star skewUnit.1 = -skewUnit
  /-- The map (a, b) ↦ τδ⁻¹a + b on pairs of skew elements carries ν × ν to the volume of A. -/
  measurePreserving_split : MeasurePreserving
    (fun p : skewAdjoint A × skewAdjoint A ↦ element * skewUnit⁻¹ * p.1 + p.2)
    (skewMeasure.prod skewMeasure) volume
  /-- The modulus is invariant under conjugation and under negation. -/
  modulus_star_and_neg (x : A) : modulus (star x) = modulus x ∧ modulus (-x) = modulus x
  /-- An invertible matrix M maps the volume of Aⁿ to (`modulus` (det M))⁻¹ times itself. -/
  map_mulVec_volume (n : Type) [Fintype n] [DecidableEq n] (M : Matrix n n A) :
    IsUnit M.det → volume.map (M *ᵥ ·) = (modulus M.det)⁻¹ • volume
  /-- Almost every element is a unit. -/
  ae_isUnit : ∀ᵐ t : A, IsUnit t
  /-- On units, the power −1/2 of the modulus has a locally integrable majorant. -/
  exists_locallyIntegrable_bound :
    ∃ g : A → ℝ, LocallyIntegrable g volume ∧ ∀ u : Aˣ, (modulus u)⁻¹ ≤ ‖g u‖ₑ ^ 2
  /-- The values of ψ have absolute value one. -/
  norm_psi (x : A) : ‖ψ x‖ = 1
  /-- There is a continuous integrable G ≥ 0 with G(0) = 1 whose Fourier transform has L¹ norm at
  most c. -/
  exists_plancherel_kernel : ∃ G : A → ℝ,
    Continuous G ∧
    Integrable G ∧
    0 ≤ G ∧
    G 0 = 1 ∧
    ∫⁻ z : A, ‖∫ v : A, G v * ψ (star v * z)‖ₑ ≤ kernelBound

variable {A}

/-! ### Skew elements -/

/-- The skew element x − x̄ attached to x. -/
abbrev skewPart (x : A) : skewAdjoint A :=
  ⟨x - star x, by rw [skewAdjoint.mem_iff, star_sub, star_star, neg_sub]⟩

/-- The product xβ of a hermitian element x and a skew element β, as a skew element. -/
abbrev hermitianMul (x : A) (hx : star x = x) (β : skewAdjoint A) : skewAdjoint A :=
  ⟨x * β, by rw [skewAdjoint.mem_iff, star_mul', hx, skewAdjoint.star_val_eq, mul_neg]⟩

section

variable [IsTopologicalRing A] [ContinuousStar A] [PolishSpace A]

instance isClosed_skewAdjoint : IsClosed (skewAdjoint A : Set A) :=
  isClosed_eq continuous_star continuous_neg

instance : PolishSpace (skewAdjoint A) := isClosed_skewAdjoint.polishSpace

instance [LocallyCompactSpace A] : LocallyCompactSpace (skewAdjoint A) :=
  isClosed_skewAdjoint.locallyCompactSpace

end

variable [P : Place A] {ι : Type} [Fintype ι] [DecidableEq ι] (u : Aˣ) (T : Matrix ι ι A)
  (b : skewAdjoint A) (μ : Measure (ι → A)) {κ : Type*} [Fintype κ]

/-! ### Lemmas on measures -/

lemma measurableEmbedding_units_val : MeasurableEmbedding (val : Aˣ → A) :=
  continuous_val.measurableEmbedding val_injective

@[fun_prop]
lemma measurable_inverse : Measurable (inverse : A → A) :=
  measurableEmbedding_units_val.measurable_extend continuous_coe_inv.measurable measurable_const

/-- Change of variables when `f` rescales `ζ` by the constant `c⁻¹`. -/
lemma lintegral_eq_mul_lintegral_map {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {f : Z → Z}
    {c : ℝ≥0∞} {g : Z → ℝ≥0∞} (h_map : ζ.map f = c⁻¹ • ζ) (hc_ne_zero : c ≠ 0)
    (hc_ne_top : c ≠ ∞) : ∫⁻ x : Z, g x ∂ζ = c * ∫⁻ x : Z, g x ∂ζ.map f := by
  rw [h_map, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, one_mul]

lemma lintegral_congr_of_ae_imp {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {p : Z → Prop}
    {f g : Z → ℝ≥0∞} (hp : ∀ᵐ x : Z ∂ζ, p x) (hfg : ∀ x : Z, p x → f x = g x) :
    lintegral ζ f = lintegral ζ g := by
  refine lintegral_congr_ae ?_
  filter_upwards [hp] with x hx using hfg x hx

lemma lintegral_le_of_ae_imp {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z} {p : Z → Prop}
    {f g : Z → ℝ≥0∞} (hp : ∀ᵐ x : Z ∂ζ, p x) (hfg : ∀ x : Z, p x → f x ≤ g x) :
    lintegral ζ f ≤ lintegral ζ g := by
  refine lintegral_mono_ae ?_
  filter_upwards [hp] with x hx using hfg x hx

lemma lintegral_lt_top_of_hasCompactSupport {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z}
    [TopologicalSpace Z] [BorelSpace Z] [IsFiniteMeasureOnCompacts ζ] {f : Z → NNReal}
    (hf : Continuous f) (hf_supp : HasCompactSupport f) : ∫⁻ y : Z, f y ∂ζ < ∞ := by
  obtain ⟨M, hM⟩ := (hf_supp.isCompact_range hf).bddAbove
  have h_le (y : Z) : (f y : ℝ≥0∞) ≤ (tsupport f).indicator (fun _ ↦ (M : ℝ≥0∞)) y := by
    by_cases hy : y ∈ tsupport f
    · rw [indicator_of_mem hy]
      exact ENNReal.coe_le_coe.2 (hM ⟨y, rfl⟩)
    · rw [image_eq_zero_of_notMem_tsupport hy, ENNReal.coe_zero]
      exact bot_le
  calc ∫⁻ y, f y ∂ζ ≤ ∫⁻ y, (tsupport f).indicator (fun _ ↦ (M : ℝ≥0∞)) y ∂ζ :=
        lintegral_mono h_le
    _ ≤ M * ζ (tsupport f) := lintegral_indicator_const_le _ _
    _ < ∞ := ENNReal.mul_lt_top coe_lt_top hf_supp.measure_lt_top

/-- Uniform continuity on the compact set `k` (tube lemma) gives continuity of the integral. -/
lemma continuous_lintegral_of_compact_support {X Z : Type*} [TopologicalSpace X]
    [MeasurableSpace Z] {ζ : Measure Z} [TopologicalSpace Z] [T2Space Z] [BorelSpace Z]
    [IsFiniteMeasureOnCompacts ζ] {k : Set Z} {F : X → Z → NNReal} (hk : IsCompact k)
    (hF : Continuous ↿F) (h_supp : ∀ (x : X) (y : Z), F x y ≠ 0 → y ∈ k) :
    Continuous fun x : X ↦ ∫⁻ y : Z, F x y ∂ζ := by
  have h_sec (x : X) : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  have h_meas (x : X) : Measurable fun y ↦ (F x y : ℝ≥0∞) := (h_sec x).measurable.coe_nnreal_ennreal
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  have h_fin : ∫⁻ y, F x₀ y ∂ζ ≠ ∞ :=
    (lintegral_lt_top_of_hasCompactSupport (h_sec x₀)
      (.of_support_subset_isCompact hk (h_supp x₀))).ne
  refine (ENNReal.tendsto_nhds h_fin).2 fun ε hε ↦ ?_
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt (hk.measure_lt_top (μ := ζ)).ne hε.ne'
  have h_tube : ∀ᶠ x in 𝓝 x₀, ∀ y ∈ k, F x y ≤ F x₀ y + η ∧ F x₀ y ≤ F x y + η := by
    refine hk.eventually_forall_of_forall_eventually fun y _ ↦ ?_
    have h1 : Continuous fun z : X × Z ↦ F z.1 z.2 := hF
    have h2 : Continuous fun z : X × Z ↦ F x₀ z.2 := (h_sec x₀).comp continuous_snd
    have hlt : F x₀ y < F x₀ y + η := lt_add_of_pos_right _ hη
    filter_upwards [(isOpen_lt h1 (h2.add continuous_const)).mem_nhds (x := (x₀, y)) hlt,
      (isOpen_lt h2 (h1.add continuous_const)).mem_nhds (x := (x₀, y)) hlt] with z hz hz'
    exact ⟨hz.le, hz'.le⟩
  have h_cmp (x x' : X) (h : ∀ y ∈ k, F x y ≤ F x' y + η) :
      ∫⁻ y, F x y ∂ζ ≤ (∫⁻ y, F x' y ∂ζ) + ε := by
    have h_le (y : Z) : (F x y : ℝ≥0∞) ≤ F x' y + k.indicator (fun _ ↦ (η : ℝ≥0∞)) y := by
      by_cases hy : y ∈ k
      · rw [indicator_of_mem hy, ← ENNReal.coe_add]
        exact ENNReal.coe_le_coe.2 (h y hy)
      · have h0 : F x y = 0 := by
          by_contra h0
          exact hy (h_supp x y h0)
        rw [h0, ENNReal.coe_zero]
        exact bot_le
    refine (lintegral_mono h_le).trans ?_
    rw [lintegral_add_left (h_meas x')]
    exact add_le_add le_rfl ((lintegral_indicator_const_le _ _).trans hηε.le)
  filter_upwards [h_tube] with x hx
  exact ⟨tsub_le_iff_right.2 (h_cmp x₀ x fun y hy ↦ (hx y hy).2),
    h_cmp x x₀ fun y hy ↦ (hx y hy).1⟩

omit [MeasureSpace A] [Place A] in
lemma continuous_lintegral_and_lt_top {Z : Type*} [MeasurableSpace Z] {ζ : Measure Z}
    [TopologicalSpace Z] [T2Space Z] [BorelSpace Z] [IsFiniteMeasureOnCompacts ζ] {k : Set Z}
    {F : skewAdjoint A → Z → NNReal} (hk : IsCompact k) (hF : Continuous ↿F)
    (h_supp : ∀ (x : skewAdjoint A) (y : Z), F x y ≠ 0 → y ∈ k) :
    Continuous (fun x : skewAdjoint A ↦ ∫⁻ y : Z, F x y ∂ζ) ∧
    ∀ x : skewAdjoint A, ∫⁻ y : Z, F x y ∂ζ < ∞ := by
  refine ⟨continuous_lintegral_of_compact_support hk hF h_supp, fun x ↦ ?_⟩
  exact lintegral_lt_top_of_hasCompactSupport (hF.comp (continuous_const.prodMk continuous_id))
    (.of_support_subset_isCompact hk (h_supp x))

section

omit [DecidableEq ι]

lemma measurePreserving_sumElim : MeasurePreserving fun p : (ι → A) × (κ → A) ↦ p.1 ⊕ᵥ p.2 :=
  volume_measurePreserving_sumPiEquivProdPi_symm fun _ ↦ A

@[fun_prop]
lemma measurable_sumElim_pair : Measurable fun p : (ι → A) × (κ → A) ↦ p.1 ⊕ᵥ p.2 :=
  measurePreserving_sumElim.measurable

lemma measurePreserving_pair_sumElim :
    MeasurePreserving fun r : A × A × (ι → A) ↦ ![r.1, r.2.1] ⊕ᵥ r.2.2 := by
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := A)).symm :=
    (volume_preserving_finTwoArrow A).symm _
  have h_assoc := (volume_preserving_prodAssoc (α₁ := A) (β₁ := A) (γ₁ := ι → A)).symm _
  exact (measurePreserving_sumElim.comp (h2.prod (MeasurePreserving.id volume))).comp h_assoc

end

/-- The Gram matrix of a hyperbolic plane plus the form T. -/
abbrev planeSumGram : Matrix (Fin 2 ⊕ ι) (Fin 2 ⊕ ι) A := fromBlocks !![0, 1; 1, 0] 0 0 T

instance : BorelSpace (U T) := inferInstance

namespace Place

attribute [instance] haar

instance : SigmaFinite P.skewMeasure := inferInstance

attribute [simp] norm_psi modulus_star_and_neg

attribute [fun_prop] continuous_psi measurable_modulus

attribute [simp, grind! .] element_add_star

/-- The flat chart of the quadric h(v, v) = δ⁻¹b:
(t, w, a) ↦ (t̄⁻¹τ(δ⁻¹b − h(w, w)) + ta)e + te' + w, with a skew. -/
noncomputable def flatChart : (A × (ι → A)) × skewAdjoint A → Fin 2 ⊕ ι → A
  | ((t, w), a) => ![(star t)⁻¹ʳ * element * (skewUnit⁻¹.val * b - star w ⬝ᵥ T *ᵥ w) + t * a, t] ⊕ᵥ
    w

/-- The image of dt dw dν(a) under the flat chart: the fibre measure on h(v, v) = δ⁻¹b. -/
noncomputable abbrev quadricMeasure : Measure (Fin 2 ⊕ ι → A) :=
  (volume.prod skewMeasure).map (flatChart T b)

/-! ### Disintegrations along the form, and scaling of the volume -/

/-- The family l_b disintegrates μ along h(x, x) = x̄ᵀJx, continuously in b. -/
structure IsDisintegration (J : Matrix ι ι A) (l : skewAdjoint A → Measure (ι → A)) where
  /-- For continuous f ≥ 0 of compact support, b ↦ ∫ f d`l b` is continuous and finite. -/
  continuous_and_lt_top {f : (ι → A) → NNReal} : Continuous f → HasCompactSupport f →
      Continuous (∫⁻ x : ι → A, f x ∂l ·) ∧ ∀ b : skewAdjoint A, ∫⁻ x : ι → A, f x ∂l b < ∞
  /-- The integral of f(x̄ᵀJx, x) against μ is the integral over skew b, against ν, of the integral
  of f(δ⁻¹b, x) against `l b`. -/
  lintegral_eq (f : A × (ι → A) → ℝ≥0∞) : Measurable f →
      ∫⁻ x : ι → A, f (star x ⬝ᵥ J *ᵥ x, x) ∂μ =
        ∫⁻ b : skewAdjoint A, ∫⁻ x : ι → A, f (skewUnit⁻¹.1 * b, x) ∂l b ∂skewMeasure

lemma modulus_star (x : A) : P.modulus (star x) = P.modulus x := (modulus_star_and_neg x).left

lemma measurePreserving_mulVec (T : Matrix ι ι A) (h_det_norm : star T.det * T.det = 1) :
    MeasurePreserving (T *ᵥ ·) := by
  have h_unit : IsUnit T.det := isUnit_of_mul_eq_one_right _ _ h_det_norm
  have h_sq : P.modulus T.det ^ 2 = 1 ^ 2 := by
    have h := congrArg P.modulus h_det_norm
    rwa [map_mul, map_one, modulus_star, ← sq, ← one_pow 2] at h
  have h_one : P.modulus T.det = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective h_sq
  refine ⟨(continuous_const.matrix_mulVec continuous_id).measurable, ?_⟩
  rw [map_mulVec_volume ι T h_unit, h_one, inv_one, one_smul]

variable {T b μ}

@[simp]
lemma modulus_inv (u : Aˣ) : P.modulus ↑u⁻¹ = (P.modulus u)⁻¹ := by
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, Units.inv_mul, map_one]

@[simp]
lemma modulus_ne_zero_and_ne_top (u : Aˣ) : P.modulus u ≠ 0 ∧ P.modulus u ≠ ∞ :=
  ENNReal.isUnit_iff.1 (u.isUnit.map P.modulus)

lemma modulus_ne_zero (u : Aˣ) : P.modulus u ≠ 0 := (modulus_ne_zero_and_ne_top u).left

lemma modulus_ne_top (u : Aˣ) : P.modulus u ≠ ∞ := (modulus_ne_zero_and_ne_top u).right

/-- The `1 × 1` case of the determinant formula. -/
lemma map_mul_volume (u : Aˣ) : volume.map (u.val * ·) = (P.modulus u)⁻¹ • volume := by
  let M : Matrix (Fin 1) (Fin 1) A := Matrix.diagonal fun _ ↦ u.val
  have hM : M.det = u.val := by simp [M]
  let e : (Fin 1 → A) ≃ᵐ A := MeasurableEquiv.funUnique (Fin 1) A
  have he : MeasurePreserving e := volume_preserving_funUnique (Fin 1) A
  have h_Mm : Measurable fun x : Fin 1 → A ↦ M *ᵥ x :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  have h_conj : (fun x : A ↦ u.val * x) ∘ e = e ∘ (M *ᵥ ·) := by
    funext x
    show u.val * x default = (M *ᵥ x) default
    rw [show (M *ᵥ x) default = u.val * x default from Matrix.mulVec_diagonal _ x default]
  calc volume.map (u.val * ·) = (volume.map e).map (u.val * ·) := by rw [he.map_eq]
    _ = (volume.map (M *ᵥ ·)).map e := by
        rw [Measure.map_map (measurable_const_mul _) e.measurable,
          Measure.map_map e.measurable h_Mm, h_conj]
    _ = (P.modulus u)⁻¹ • volume := by
        rw [map_mulVec_volume (Fin 1) M (hM.symm ▸ u.isUnit), hM, Measure.map_smul, he.map_eq]

@[simp]
lemma star_skewUnit_inv : star P.skewUnit⁻¹.val = -P.skewUnit⁻¹.val := by
  have h : star P.skewUnit = -P.skewUnit := Units.ext star_skewUnit
  rw [← Units.coe_star_inv, h, _root_.inv_neg, Units.val_neg]

/-- A hermitian unit `u` rescales the skew measure by `|u|^{-1/2}`: by uniqueness of Haar measure
the factor is a constant `c`, and `c²` is the factor on `A = skew × skew`. -/
lemma map_skewMeasure_hermitianMul (hu : star u.val = u) :
    skewMeasure.map (hermitianMul u.val hu) = P.modulus u ^ (-(1 / 2) : ℝ) • skewMeasure := by
  have hu' : star (u⁻¹).val = (u⁻¹).val := by
    have h : star u = u := Units.ext hu
    rw [← Units.coe_star_inv, h]
  have h_cont (x : A) (hx : star x = x) : Continuous (hermitianMul x hx) :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  let e : skewAdjoint A ≃ₜ+ skewAdjoint A :=
    { toFun := hermitianMul u.val hu
      invFun := hermitianMul (u⁻¹).val hu'
      left_inv := fun β ↦ Subtype.ext (u.inv_mul_cancel_left β.1)
      right_inv := fun β ↦ Subtype.ext (u.mul_inv_cancel_left β.1)
      map_add' := fun x y ↦ Subtype.ext (mul_add u.val x.1 y.1)
      continuous_toFun := h_cont _ hu
      continuous_invFun := h_cont _ hu' }
  have h_haar : (skewMeasure.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map skewMeasure
  set c : NNReal := (skewMeasure.map e).addHaarScalarFactor (skewMeasure (A := A)) with hc
  have h_c : skewMeasure.map e = (c : ℝ≥0∞) • skewMeasure :=
    isAddLeftInvariant_eq_smul (skewMeasure.map e) skewMeasure
  let split (p : skewAdjoint A × skewAdjoint A) : A := element * P.skewUnit⁻¹.val * p.1 + p.2
  have h_split : MeasurePreserving split (skewMeasure.prod skewMeasure) volume :=
    measurePreserving_split
  have h_fst (p : skewAdjoint A × skewAdjoint A) :
      P.skewUnit.val * (split p + star (split p)) = p.1 := by
    simp only [split, star_add, star_mul', star_skewUnit_inv, skewAdjoint.star_val_eq]
    linear_combination p.1.val * (element + star (element : A)) * P.skewUnit.mul_inv +
      p.1.val * (P.element_add_star)
  have h_inj : Injective split := fun x y hxy ↦ by
    have h1 : x.1 = y.1 := Subtype.ext (by rw [← h_fst, ← h_fst, hxy])
    refine Prod.ext h1 (Subtype.ext ?_)
    have h := hxy
    simp only [split, h1] at h
    exact add_left_cancel h
  have h_emb := h_split.measurable.measurableEmbedding h_inj
  have h_comm : split ∘ Prod.map e e = (u.val * ·) ∘ split := by
    funext p
    show element * P.skewUnit⁻¹.val * (u.val * p.1.1) + u.val * p.2.1
      = u.val * (element * P.skewUnit⁻¹.val * p.1.1 + p.2.1)
    ring
  have he : Measurable e := e.continuous.measurable
  have h_pair : (skewMeasure.prod skewMeasure).map (Prod.map e e)
      = (P.modulus u)⁻¹ • skewMeasure.prod skewMeasure := by
    refine h_emb.map_injective ?_
    show ((skewMeasure.prod skewMeasure).map (Prod.map e e)).map split = _
    rw [Measure.map_map h_split.measurable (he.prodMap he), h_comm,
      ← Measure.map_map (measurable_const_mul _) h_split.measurable, h_split.map_eq,
      map_mul_volume, Measure.map_smul, h_split.map_eq]
  obtain ⟨S, hS, hS_nhds⟩ := exists_compact_mem_nhds (0 : skewAdjoint A)
  have hS0 : skewMeasure S ≠ 0 := (measure_pos_of_mem_nhds skewMeasure hS_nhds).ne'
  have hS_top : skewMeasure S ≠ ∞ := hS.measure_ne_top
  have h_sq : (c : ℝ≥0∞) ^ 2 = (P.modulus u)⁻¹ := by
    have h := congrArg (fun m : Measure (skewAdjoint A × skewAdjoint A) ↦ m (S ×ˢ S)) h_pair
    simp only [← Measure.map_prod_map _ _ he he, h_c, Measure.smul_apply, Measure.prod_prod,
      smul_eq_mul] at h
    refine (ENNReal.mul_left_inj (mul_ne_zero hS0 hS0) (ENNReal.mul_ne_top hS_top hS_top)).1 ?_
    rw [← h]
    ring
  have h_val : (c : ℝ≥0∞) = P.modulus u ^ (-(1 / 2) : ℝ) := by
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← h_sq, ← ENNReal.rpow_natCast_mul]
    norm_num
  rw [← h_val]
  exact h_c

lemma map_skewMeasure_mul_unit (hu : star u.val = u) :
    skewMeasure.map (fun β : skewAdjoint A ↦ skewPart (P.element * u * β.val)) =
      (P.modulus u ^ (2⁻¹ : ℝ))⁻¹ • skewMeasure := by
  have h_eq : (fun β : skewAdjoint A ↦ skewPart (P.element * u * β.val))
      = hermitianMul u.val hu := by
    funext β
    refine Subtype.ext ?_
    show P.element * u * β.val - star (P.element * u * β.val) = u.val * β.val
    rw [star_mul', star_mul', hu, skewAdjoint.star_val_eq]
    linear_combination (u.val * β.val) * P.element_add_star
  rw [h_eq, map_skewMeasure_hermitianMul u hu, ENNReal.rpow_neg, one_div]

/-! ### Properties of the chart and of disintegrations -/

variable {A : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A] [P : Place A]
  {ι : Type} [Fintype ι] (u : Aˣ) {T : Matrix ι ι A} {b : skewAdjoint A}
  {μ : Measure (ι → A)} {κ : Type} [Fintype κ]

@[fun_prop]
lemma measurable_flatChart :
    Measurable fun p : skewAdjoint A × (A × (ι → A)) × skewAdjoint A ↦ flatChart T p.1 p.2 := by
  fun_prop [flatChart]

/-- The skew element δΓ of a hermitian element Γ. -/
@[simps] def skewUnitMul (Γ : A)
    (hΓ : star Γ = Γ := by apply IsHermitian.apply IsHermitianUnit.conjTranspose_eq) :
      skewAdjoint A :=
  ⟨P.skewUnit * Γ, by rw [skewAdjoint.mem_iff, star_mul', hΓ, star_skewUnit, neg_mul]⟩

/-- `h((s,t,w), (s,t,w)) = s̄t + t̄s + w̄ᵀTw`: affine in `s`. -/
private lemma form_pair (s t : A) (w : ι → A) :
    star (![s, t] ⊕ᵥ w) ⬝ᵥ planeSumGram T *ᵥ (![s, t] ⊕ᵥ w)
      = star s * t + star t * s + star w ⬝ᵥ T *ᵥ w := by
  have h_plane : star ![s, t] ⬝ᵥ !![(0 : A), 1; 1, 0] *ᵥ ![s, t] = star s * t + star t * s := by
    simp [dotProduct, mulVec, Fin.sum_univ_two]
  have h_star : star (![s, t] ⊕ᵥ w) = star ![s, t] ⊕ᵥ star w := by
    funext i
    cases i <;> rfl
  rw [h_star, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add, h_plane]

private lemma star_form (hT : Tᴴ = T) (w : ι → A) :
    star (star w ⬝ᵥ T *ᵥ w) = star w ⬝ᵥ T *ᵥ w := by
  rw [← star_dotProduct_star, star_star, star_mulVec, hT, ← dotProduct_mulVec]

lemma form_flatChart (hT : Tᴴ = T) {p : (A × (ι → A)) × skewAdjoint A} (hp : IsUnit p.1.1) :
    star (flatChart T b p) ⬝ᵥ planeSumGram T *ᵥ flatChart T b p = skewUnit⁻¹.val * b := by
  obtain ⟨⟨t, w⟩, a⟩ := p
  set q : A := star w ⬝ᵥ T *ᵥ w with hq
  set y : A := skewUnit⁻¹.val * b - q with hy_def
  have hy : star y = y := by
    rw [hy_def, star_sub, star_mul', star_skewUnit_inv, skewAdjoint.star_val_eq, neg_mul_neg,
      hq, star_form hT]
  have h_inv : t⁻¹ʳ * t = 1 := inverse_mul_cancel t hp
  have h_inv_star : (star t)⁻¹ʳ * star t = 1 := inverse_mul_cancel _ hp.star
  have h_star_inv : star ((star t)⁻¹ʳ) = t⁻¹ʳ := by rw [← inverse_star, star_star]
  have h_chart : flatChart T b ((t, w), a) = ![(star t)⁻¹ʳ * element * y + t * a, t] ⊕ᵥ w := rfl
  rw [h_chart, form_pair, ← hq]
  simp only [star_add, star_mul', h_star_inv, hy, skewAdjoint.star_val_eq]
  have h_sum : (element : A) + star (element : A) = 1 := element_add_star
  linear_combination y * star (element : A) * h_inv + y * element * h_inv_star + y * h_sum + hy_def

/-- If all differences of `S × S` are sent by the split chart, scaled by `u`, into `C`, then
`ν(S)² ≤ vol(C)/|u|`. -/
lemma skewMeasure_le_of_sub_mem {S : Set (skewAdjoint A)} {C : Set A} {x : ℝ≥0∞}
    (h_sub : ∀ p ∈ S ×ˢ S, ∀ q ∈ S ×ˢ S,
      u * (P.element * skewUnit⁻¹.val * ((p - q).1 : A) + ((p - q).2 : A)) ∈ C)
    (h_vol : (P.modulus u)⁻¹ * volume C ≤ x ^ 2) : skewMeasure S ≤ x := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · rw [measure_empty]
    exact bot_le
  let F (p : skewAdjoint A × skewAdjoint A) : A := u.val * (element * skewUnit⁻¹.val * p.1 + p.2)
  have hF : MeasurePreserving F (skewMeasure.prod skewMeasure) ((P.modulus u)⁻¹ • volume) :=
    MeasurePreserving.comp ⟨measurable_const_mul _, map_mul_volume u⟩ measurePreserving_split
  have h_in : S ×ˢ S ⊆ (fun p ↦ -(s₀, s₀) + p) ⁻¹' (F ⁻¹' C) := by
    intro p hp
    rw [mem_preimage, mem_preimage, neg_add_eq_sub]
    exact h_sub p hp (s₀, s₀) ⟨hs₀, hs₀⟩
  have h_sq : skewMeasure S ^ 2 ≤ x ^ 2 := by
    rw [sq (skewMeasure S), ← Measure.prod_prod]
    refine (measure_mono h_in).trans ?_
    rw [measure_preimage_add]
    exact (hF.measure_preimage_le C).trans h_vol
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h_sq

lemma IsDisintegration.isFiniteMeasureOnCompacts {l : skewAdjoint A → Measure (ι → A)}
    (hl : IsDisintegration μ T l) (b : skewAdjoint A) : IsFiniteMeasureOnCompacts (l b) := by
  refine ⟨fun K hK ↦ ?_⟩
  obtain ⟨f, hf_one, -, hf_supp, hf01⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  set g : (ι → A) → NNReal := fun x ↦ (f x).toNNReal with hg
  have hg_cont : Continuous g := continuous_real_toNNReal.comp f.continuous
  have hg_supp : HasCompactSupport g := hf_supp.comp_left Real.toNNReal_zero
  have h_le : l b K ≤ ∫⁻ x, g x ∂l b := by
    rw [← lintegral_indicator_one hK.isClosed.measurableSet]
    refine lintegral_mono fun x ↦ ?_
    by_cases hx : x ∈ K
    · have h1 : g x = 1 := by simp [hg, hf_one hx]
      rw [indicator_of_mem hx, h1, Pi.one_apply, ENNReal.coe_one]
    · rw [indicator_of_notMem hx]
      exact bot_le
  exact h_le.trans_lt ((hl.continuous_and_lt_top hg_cont hg_supp).2 b)

/-- Two continuous densities with the same mass over every open shell `N` agree at every point. -/
private lemma le_of_setLIntegral_eq {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] {ν : Measure Z} [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure ν]
    {F G : Z → ℝ≥0∞} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ N : Set Z, IsOpen N → ∫⁻ z in N, F z ∂ν = ∫⁻ z in N, G z ∂ν) (b : Z) : F b ≤ G b := by
  by_contra hlt
  obtain ⟨c₁, h1, h1'⟩ := exists_between (not_le.1 hlt)
  obtain ⟨c₂, h2, h2'⟩ := exists_between h1'
  obtain ⟨W, hW, hW_fin⟩ := ν.finiteAt_nhds b
  set N : Set Z := interior W ∩ (G ⁻¹' Iio c₁ ∩ F ⁻¹' Ioi c₂) with hN
  have hN_open : IsOpen N :=
    isOpen_interior.inter ((isOpen_Iio.preimage hG).inter (isOpen_Ioi.preimage hF))
  have hbN : b ∈ N := ⟨mem_interior_iff_mem_nhds.2 hW, h1, h2'⟩
  have h_pos : ν N ≠ 0 := (hN_open.measure_pos ν ⟨b, hbN⟩).ne'
  have h_fin : ν N ≠ ∞ :=
    ((measure_mono fun z hz ↦ interior_subset hz.1).trans_lt hW_fin).ne
  have h_low : c₂ * ν N ≤ ∫⁻ z in N, F z ∂ν := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hN_open.measurableSet fun z hz ↦ le_of_lt hz.2.2
  have h_up : ∫⁻ z in N, G z ∂ν ≤ c₁ * ν N := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hN_open.measurableSet fun z hz ↦ le_of_lt hz.2.1
  have h_le := h_low.trans ((h N hN_open).le.trans h_up)
  exact absurd ((ENNReal.mul_le_mul_iff_left h_pos h_fin).1 h_le) (not_le.2 h2)

/-- The fibre measure is determined as the limit of shell mass over shell volume. -/
lemma IsDisintegration.unique {l l' : skewAdjoint A → Measure (ι → A)}
    (hl : IsDisintegration μ T l) (hl' : IsDisintegration μ T l') : l b = l' b := by
  classical
  have h_fin : IsFiniteMeasureOnCompacts (l b) := hl.isFiniteMeasureOnCompacts b
  have h_fin' : IsFiniteMeasureOnCompacts (l' b) := hl'.isFiniteMeasureOnCompacts b
  refine ext_of_integral_eq_on_compactlySupported_nnreal fun f ↦ ?_
  have h_cont := (hl.continuous_and_lt_top f.continuous f.hasCompactSupport).1
  have h_cont' := (hl'.continuous_and_lt_top f.continuous f.hasCompactSupport).1
  have hf_meas : Measurable fun x ↦ (f x : ℝ≥0∞) := f.continuous.measurable.coe_nnreal_ennreal
  -- Mass of the shell `δ h(x,x) ∈ N`, computed through either family.
  have h_shell (N : Set (skewAdjoint A)) (hN : IsOpen N) :
      ∫⁻ β in N, ∫⁻ x, f x ∂l β ∂skewMeasure = ∫⁻ β in N, ∫⁻ x, f x ∂l' β ∂skewMeasure := by
    set s : Set A := Subtype.val '' N with hs_def
    have hs : MeasurableSet s :=
      (MeasurableEmbedding.subtype_coe isClosed_skewAdjoint.measurableSet).measurableSet_image.2
        hN.measurableSet
    let Φ (p : A × (ι → A)) : ℝ≥0∞ := f p.2 * s.indicator (fun _ ↦ 1) (skewUnit.1 * p.1)
    have hΦ : Measurable Φ :=
      (hf_meas.comp measurable_snd).mul
        ((measurable_const.indicator hs).comp (measurable_fst.const_mul _))
    have h_comp (m : skewAdjoint A → Measure (ι → A)) :
        ∫⁻ β, ∫⁻ x, Φ (skewUnit⁻¹.1 * β, x) ∂m β ∂skewMeasure
          = ∫⁻ β in N, ∫⁻ x, f x ∂m β ∂skewMeasure := by
      rw [← lintegral_indicator hN.measurableSet]
      refine lintegral_congr fun β ↦ ?_
      have h_ind : s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (skewUnit.1 * (skewUnit⁻¹.1 * β.1))
          = N.indicator (fun _ ↦ 1) β := by
        rw [Units.mul_inv_cancel_left]
        by_cases hβ : β ∈ N
        · rw [indicator_of_mem hβ, indicator_of_mem (show β.1 ∈ s from mem_image_of_mem _ hβ)]
        · rw [indicator_of_notMem hβ, indicator_of_notMem
            (show β.1 ∉ s from mt (Subtype.val_injective.mem_set_image).1 hβ)]
      simp only [Φ, h_ind]
      rw [lintegral_mul_const _ hf_meas]
      by_cases hβ : β ∈ N
      · rw [indicator_of_mem hβ, indicator_of_mem hβ, mul_one]
      · rw [indicator_of_notMem hβ, indicator_of_notMem hβ, mul_zero]
    rw [← h_comp l, ← h_comp l', ← hl.lintegral_eq Φ hΦ, ← hl'.lintegral_eq Φ hΦ]
  have h_eq : ∫⁻ x, f x ∂l b = ∫⁻ x, f x ∂l' b :=
    le_antisymm (le_of_setLIntegral_eq h_cont h_cont' h_shell b)
      (le_of_setLIntegral_eq h_cont' h_cont (fun N hN ↦ (h_shell N hN).symm) b)
  have h_real (m : Measure (ι → A)) : ∫ x, (f x : ℝ) ∂m = (∫⁻ x, f x ∂m).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ (f x).2)
      (NNReal.continuous_coe.comp f.continuous).aestronglyMeasurable]
    simp only [ENNReal.ofReal_coe_nnreal]
  rw [h_real, h_real, h_eq]

/-- Transport of a disintegration along an isometric embedding with a left inverse. -/
lemma IsDisintegration.map [DecidableEq ι] {l : skewAdjoint A → Measure (ι → A)} {M : Matrix κ ι A}
    {J : Matrix κ κ A} {L : Matrix ι κ A} (hl : IsDisintegration μ T l) (hJ : Mᴴ * J * M = T)
    (hL : L * M = 1) :
    IsDisintegration (μ.map (M *ᵥ ·)) J fun b : skewAdjoint A ↦ (l b).map (M *ᵥ ·) := by
  have hM : Continuous fun x : ι → A ↦ M *ᵥ x := continuous_const.matrix_mulVec continuous_id
  have hL' : Continuous fun y : κ → A ↦ L *ᵥ y := continuous_const.matrix_mulVec continuous_id
  have h_left : LeftInverse (L *ᵥ ·) (M *ᵥ ·) := fun x ↦ by
    show L *ᵥ (M *ᵥ x) = x
    rw [mulVec_mulVec, hL, one_mulVec]
  have h_emb : Topology.IsClosedEmbedding (M *ᵥ ·) := h_left.isClosedEmbedding hL' hM
  have h_form (x : ι → A) : star (M *ᵥ x) ⬝ᵥ J *ᵥ (M *ᵥ x) = star x ⬝ᵥ T *ᵥ x := by
    rw [star_mulVec_dotProduct, mulVec_mulVec, mulVec_mulVec, hJ]
  have h_int (m : Measure (ι → A)) (g : (κ → A) → ℝ≥0∞) :
      ∫⁻ y, g y ∂m.map (M *ᵥ ·) = ∫⁻ x, g (M *ᵥ x) ∂m :=
    h_emb.measurableEmbedding.lintegral_map g
  refine ⟨fun {f} hf hf_supp ↦ ?_, fun f hf ↦ ?_⟩
  · simp only [h_int]
    exact hl.continuous_and_lt_top (hf.comp hM) (hf_supp.comp_isClosedEmbedding h_emb)
  · simp only [h_int, h_form]
    exact hl.lintegral_eq (fun p ↦ f (p.1, M *ᵥ p.2))
      (hf.comp (measurable_fst.prodMk (hM.measurable.comp measurable_snd)))

/-- The `a`-sections of a compact set in the chart have a majorant in `(t, w)` independent of `b`,
with finite integral. -/
lemma lintegral_iSup_fibre_lt_top {K : Set (Fin 2 ⊕ ι → A)} (hK : IsCompact K) :
    ∫⁻ p : A × (ι → A), ⨆ b : skewAdjoint A,
      skewMeasure {a : skewAdjoint A | flatChart T b (p, a) ∈ K} < ∞ := by
  obtain ⟨g, hg_int, hg⟩ : ∃ g : A → ℝ, LocallyIntegrable g volume ∧
      ∀ u : Aˣ, (P.modulus u)⁻¹ ≤ ‖g u‖ₑ ^ 2 := P.exists_locallyIntegrable_bound
  -- Coordinates of `K`.
  set K₁ : Set A := (fun x ↦ x (inl 1)) '' K with hK₁_def
  set K₂ : Set (ι → A) := (fun x ↦ x ∘ inr) '' K with hK₂_def
  set K₀ : Set A := (fun x ↦ x (inl 0)) '' K with hK₀_def
  have hK₁ : IsCompact K₁ := hK.image (continuous_apply _)
  have hK₂ : IsCompact K₂ := hK.image (continuous_pi fun i ↦ continuous_apply _)
  have hK₀ : IsCompact K₀ := hK.image (continuous_apply _)
  set C : Set A := (fun z : (A × A) × (A × A) ↦
      element * skewUnit⁻¹.val * (z.1.1 - z.1.2) + (z.2.1 - z.2.2)) '' ((K₀ ×ˢ K₀) ×ˢ (K₀ ×ˢ K₀))
    with hC_def
  have hC : IsCompact C := ((hK₀.prod hK₀).prod (hK₀.prod hK₀)).image (by fun_prop)
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (hC.measure_ne_top (μ := (volume : Measure A)))
  set M : A × (ι → A) → ℝ≥0∞ := (K₁ ×ˢ K₂).indicator fun p ↦ ‖g p.1‖ₑ * ‖Real.sqrt N‖ₑ with hM_def
  have h_major : ∀ᵐ p : A × (ι → A),
      (⨆ b, skewMeasure {a | flatChart T b (p, a) ∈ K}) ≤ M p := by
    filter_upwards [quasiMeasurePreserving_fst.ae (P.ae_isUnit)] with p hp
    refine iSup_le fun b ↦ ?_
    by_cases hpK : p ∈ K₁ ×ˢ K₂
    swap
    · have h_empty : {a | flatChart T b (p, a) ∈ K} = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha ↦ hpK ⟨?_, ?_⟩
        · exact ⟨_, ha, rfl⟩
        · exact ⟨_, ha, rfl⟩
      rw [h_empty, measure_empty]
      exact bot_le
    rw [hM_def, indicator_of_mem hpK]
    have h_sqrt : ‖Real.sqrt N‖ₑ ^ 2 = N := by
      rw [Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have h_vol : (P.modulus hp.unit)⁻¹ * volume C ≤ (‖g p.1‖ₑ * ‖Real.sqrt N‖ₑ) ^ 2 := by
      rw [mul_pow, h_sqrt]
      exact mul_le_mul' (hg hp.unit) hN.le
    refine skewMeasure_le_of_sub_mem hp.unit (fun x hx y hy ↦ ?_) h_vol
    set s : skewAdjoint A → A := fun a ↦ flatChart T b (p, a) (inl 0) with hs
    have h_mem (a : skewAdjoint A) (ha : flatChart T b (p, a) ∈ K) : s a ∈ K₀ := ⟨_, ha, rfl⟩
    have h_affine (a a' : skewAdjoint A) : s a - s a' = p.1 * (a.1 - a'.1) := by
      simp only [hs, flatChart, Sum.elim_inl, Matrix.cons_val_zero]
      ring
    refine ⟨((s x.1, s y.1), (s x.2, s y.2)),
      ⟨⟨h_mem _ hx.1, h_mem _ hy.1⟩, ⟨h_mem _ hx.2, h_mem _ hy.2⟩⟩, ?_⟩
    simp only [h_affine, IsUnit.unit_spec, Prod.fst_sub, Prod.snd_sub,
      AddSubgroupClass.coe_sub]
    ring
  have h_int : IntegrableOn (fun p : A × (ι → A) ↦ g p.1 * (1 : ℝ)) (K₁ ×ˢ K₂) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (hg_int.integrableOn_isCompact hK₁).mul_prod (integrableOn_const hK₂.measure_ne_top)
  have h_g : ∫⁻ p in K₁ ×ˢ K₂, ‖g p.1‖ₑ < ∞ := by
    simpa only [mul_one] using h_int.hasFiniteIntegral
  calc _ ≤ ∫⁻ p, M p := lintegral_mono_ae h_major
    _ ≤ ∫⁻ p in K₁ ×ˢ K₂, ‖g p.1‖ₑ * ‖Real.sqrt N‖ₑ := lintegral_indicator_le _ _
    _ = (∫⁻ p in K₁ ×ˢ K₂, ‖g p.1‖ₑ) * ‖Real.sqrt N‖ₑ := lintegral_mul_const' _ _ enorm_ne_top
    _ < ∞ := ENNReal.mul_lt_top h_g enorm_lt_top

/-- `∫_A f(s) ds = |c| ∫_A f(c (y - d)) dy`. -/
private lemma lintegral_comp_affine (c : Aˣ) (d : A) {f : A → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s = P.modulus c * ∫⁻ y, f (c * (y - d)) := by
  rw [lintegral_eq_mul_lintegral_map (map_mul_volume c) (modulus_ne_zero c) (modulus_ne_top c),
    lintegral_map hf (measurable_const_mul _),
    ← lintegral_sub_right_eq_self (fun y ↦ f (c.val * y)) d]

/-- The integral over the remaining coordinate `s` in the chart variables `(b, a)`. -/
lemma lintegral_form_eq_lintegral_flatChart (hT : Tᴴ = T)
    {f : A × (Fin 2 ⊕ ι → A) → ℝ≥0∞} (hf : Measurable f) (t : Aˣ) (w : ι → A) :
    ∫⁻ s : A, f (star (![s, t.val] ⊕ᵥ w) ⬝ᵥ planeSumGram T *ᵥ (![s, t.val] ⊕ᵥ w),
        ![s, t.val] ⊕ᵥ w) =
      ∫⁻ b : skewAdjoint A, ∫⁻ a : skewAdjoint A,
        f (skewUnit⁻¹.val * b, flatChart T b ((t.val, w), a)) ∂skewMeasure ∂skewMeasure := by
  set G : A → ℝ≥0∞ := fun s ↦
    f (star (![s, t.val] ⊕ᵥ w) ⬝ᵥ planeSumGram T *ᵥ (![s, t.val] ⊕ᵥ w), ![s, t.val] ⊕ᵥ w)
    with hG_def
  have h_vec : Continuous fun s : A ↦ ![s, t.val] ⊕ᵥ w := by
    refine continuous_pi fun i ↦ ?_
    rcases i with i | i
    · fin_cases i
      · exact continuous_id
      · exact continuous_const
    · exact continuous_const
  have h_form : Continuous fun x : Fin 2 ⊕ ι → A ↦ star x ⬝ᵥ planeSumGram T *ᵥ x :=
    continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
  have hG : Measurable G :=
    hf.comp (((h_form.comp h_vec).measurable).prodMk h_vec.measurable)
  let c : Aˣ := star t⁻¹
  let d : A := element * star w ⬝ᵥ T *ᵥ w
  have hh : star (↑(t * star t) : A) = ↑(t * star t) := by
    rw [Units.val_mul, Units.coe_star, star_mul', star_star, mul_comm]
  let scale : skewAdjoint A → skewAdjoint A := hermitianMul (↑(t * star t)) hh
  have h_scale_m : Measurable scale :=
    ((continuous_const.mul continuous_subtype_val).subtype_mk _).measurable
  set m : ℝ≥0∞ := P.modulus ↑(t * star t) ^ (2⁻¹ : ℝ) with hm
  have h_m : m = P.modulus t := by
    rw [hm, Units.val_mul, Units.coe_star, map_mul, modulus_star, ← sq,
      ← ENNReal.rpow_natCast_mul]
    norm_num
  have h_scale : skewMeasure.map scale = m⁻¹ • skewMeasure := by
    rw [map_skewMeasure_hermitianMul, ENNReal.rpow_neg, one_div]
  have h_jac : P.modulus c * m = 1 := by
    have h_c : P.modulus c = (P.modulus t)⁻¹ := by
      show P.modulus (↑(star t⁻¹) : A) = _
      rw [Units.coe_star, modulus_star, modulus_inv]
    rw [h_c, h_m, ENNReal.inv_mul_cancel (modulus_ne_zero t) (modulus_ne_top t)]
  have h_point (β a : skewAdjoint A) :
      c.val * ((element * skewUnit⁻¹.val * β.1 + (scale a).1) - d)
        = (star t.val)⁻¹ʳ * element * (skewUnit⁻¹.val * β - star w ⬝ᵥ T *ᵥ w) + t.val * a := by
    have h_c : (star t.val)⁻¹ʳ = c.val := by
      rw [show star t.val = ((star t : Aˣ) : A) from (Units.coe_star t).symm, inverse_unit,
        ← star_inv]
    have h_cancel : c.val * star t.val = 1 := by
      show (↑(star t⁻¹) : A) * star t.val = 1
      rw [Units.coe_star, ← star_mul', Units.inv_mul, star_one]
    show c.val * ((element * skewUnit⁻¹.val * β.1 + ((t * star t : Aˣ) : A) * a.1) - d) = _
    rw [h_c, Units.val_mul, Units.coe_star]
    simp only [d]
    linear_combination t.val * a.1 * h_cancel
  have h_chart (β a : skewAdjoint A) :
      G (c.val * ((element * skewUnit⁻¹.val * β.1 + (scale a).1) - d))
        = f (skewUnit⁻¹.val * β, flatChart T β ((t.val, w), a)) := by
    have h_vecEq : ![c.val * ((element * skewUnit⁻¹.val * β.1 + (scale a).1) - d), t.val] ⊕ᵥ w
        = flatChart T β ((t.val, w), a) := by
      rw [h_point, flatChart]
    simp only [hG_def]
    rw [h_vecEq, form_flatChart hT (p := ((t.val, w), a)) t.isUnit]
  have h_split : MeasurePreserving
      (fun p : skewAdjoint A × skewAdjoint A ↦ element * skewUnit⁻¹.val * p.1 + p.2.1)
      (skewMeasure.prod skewMeasure) volume := measurePreserving_split
  have h_H : Measurable fun y : A ↦ G (c.val * (y - d)) :=
    hG.comp ((measurable_id.sub_const d).const_mul _)
  have h_inner (β : skewAdjoint A) :
      ∫⁻ a, G (c.val * ((element * skewUnit⁻¹.val * β.1 + a.1) - d)) ∂skewMeasure
        = m * ∫⁻ a, G (c.val * ((element * skewUnit⁻¹.val * β.1 + (scale a).1) - d))
            ∂skewMeasure := by
    have h_meas : Measurable fun a : skewAdjoint A ↦
        G (c.val * ((element * skewUnit⁻¹.val * β.1 + a.1) - d)) :=
      h_H.comp (measurable_subtype_coe.const_add _)
    have h_m0 : m ≠ 0 := h_m ▸ modulus_ne_zero t
    have h_mtop : m ≠ ∞ := h_m ▸ modulus_ne_top t
    rw [lintegral_eq_mul_lintegral_map h_scale h_m0 h_mtop, lintegral_map h_meas h_scale_m]
  calc ∫⁻ s, G s = P.modulus c * ∫⁻ y, G (c.val * (y - d)) := lintegral_comp_affine c d hG
    _ = P.modulus c * ∫⁻ β, ∫⁻ a,
          G (c.val * ((element * skewUnit⁻¹.val * β.1 + a.1) - d)) ∂skewMeasure ∂skewMeasure := by
        rw [← h_split.lintegral_comp h_H, lintegral_prod]
        exact (h_H.comp h_split.measurable).aemeasurable
    _ = (P.modulus c * m) * ∫⁻ β, ∫⁻ a,
          G (c.val * ((element * skewUnit⁻¹.val * β.1 + (scale a).1) - d))
            ∂skewMeasure ∂skewMeasure := by
        rw [lintegral_congr h_inner, lintegral_const_mul' _ _ (h_m ▸ modulus_ne_top t), mul_assoc]
    _ = _ := by
        rw [h_jac, one_mul]
        simp only [h_chart]

/-- Continuity in `b` of one fibre integral: for `b` near `b₀` the variable `a` stays compact,
since `a = t⁻¹(x₀ - s₀(b))`. -/
lemma continuous_lintegral_flatChart (hT : Tᴴ = T) {f : (Fin 2 ⊕ ι → A) → NNReal}
    (hf : Continuous f) (hf_supp : HasCompactSupport f) {p : A × (ι → A)} (hp : IsUnit p.1) :
    Continuous fun b : skewAdjoint A ↦
      ∫⁻ a : skewAdjoint A, f (flatChart T b (p, a)) ∂skewMeasure := by
  set s₀ : skewAdjoint A → A := fun β ↦
    (star p.1)⁻¹ʳ * element * (skewUnit⁻¹.val * β - star p.2 ⬝ᵥ T *ᵥ p.2) with hs₀
  have hs₀c : Continuous s₀ := by fun_prop
  have h_chart : Continuous fun q : skewAdjoint A × skewAdjoint A ↦ flatChart T q.1 (p, q.2) := by
    refine continuous_pi fun i ↦ ?_
    rcases i with i | i
    · fin_cases i
      · exact (hs₀c.comp continuous_fst).add
          (continuous_const.mul (continuous_subtype_val.comp continuous_snd))
      · exact continuous_const
    · exact continuous_const
  refine continuous_iff_continuousAt.2 fun b₀ ↦ ?_
  obtain ⟨N, hN, hN_nhds⟩ := exists_compact_mem_nhds b₀
  set g : (Fin 2 ⊕ ι → A) × skewAdjoint A → A := fun z ↦
    (↑hp.unit⁻¹ : A) * (z.1 (inl 0) - s₀ z.2) with hg
  have hgc : Continuous g :=
    continuous_const.mul (((continuous_apply _).comp continuous_fst).sub (hs₀c.comp continuous_snd))
  set K : Set (skewAdjoint A) := Subtype.val ⁻¹' (g '' (tsupport f ×ˢ N)) with hK_def
  have hK : IsCompact K :=
    (IsClosed.isClosedEmbedding_subtypeVal isClosed_skewAdjoint).isCompact_preimage
      ((hf_supp.isCompact.prod hN).image hgc)
  have h_on : Continuous fun β : N ↦
      ∫⁻ a : skewAdjoint A, f (flatChart T β.1 (p, a)) ∂skewMeasure := by
    refine continuous_lintegral_of_compact_support
      (F := fun (β : N) (a : skewAdjoint A) ↦ f (flatChart T β.1 (p, a))) hK ?_ ?_
    · exact hf.comp (h_chart.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    · intro β a h
      refine ⟨(flatChart T β.1 (p, a), β.1), ⟨subset_closure h, β.2⟩, ?_⟩
      have h0 : flatChart T β.1 (p, a) (inl 0) = s₀ β.1 + p.1 * a.1 := rfl
      simp only [hg, h0, add_sub_cancel_left]
      exact hp.unit.inv_mul_cancel_left _
  exact (continuousOn_iff_continuous_restrict.2 h_on).continuousAt hN_nhds

lemma lintegral_flatChart_le {f : (Fin 2 ⊕ ι → A) → NNReal} (hf : Continuous f)
    (hf_supp : HasCompactSupport f) (b : skewAdjoint A) (p : A × (ι → A)) :
    ∫⁻ a : skewAdjoint A, f (flatChart T b (p, a)) ∂skewMeasure ≤ ofNNReal (iSup f) *
      ⨆ β : skewAdjoint A, skewMeasure {a : skewAdjoint A | flatChart T β (p, a) ∈ tsupport f} := by
  set S : Set (skewAdjoint A) := {a | flatChart T b (p, a) ∈ tsupport f} with hS
  have h_le (a : skewAdjoint A) : (f (flatChart T b (p, a)) : ℝ≥0∞)
      ≤ S.indicator (fun _ ↦ ofNNReal (iSup f)) a := by
    by_cases ha : a ∈ S
    · rw [indicator_of_mem ha]
      exact coe_le_coe.2 (le_ciSup (hf_supp.isCompact_range hf).bddAbove _)
    · rw [image_eq_zero_of_notMem_tsupport (show flatChart T b (p, a) ∉ tsupport f from ha),
        ENNReal.coe_zero]
      exact bot_le
  refine (lintegral_mono h_le).trans ((lintegral_indicator_const_le _ _).trans ?_)
  exact mul_le_mul' le_rfl (le_iSup (fun β : skewAdjoint A ↦
    skewMeasure {a : skewAdjoint A | flatChart T β (p, a) ∈ tsupport f}) b)

/-- The chart measures disintegrate Lebesgue/Haar volume along `h(v, v)`. -/
lemma isDisintegration_quadricMeasure (hT : Tᴴ = T) :
    IsDisintegration volume (planeSumGram T) (quadricMeasure T) := by
  have h_unit : ∀ᵐ p : A × (ι → A), IsUnit p.1 := quasiMeasurePreserving_fst.ae (P.ae_isUnit)
  have h_chart (β : skewAdjoint A) : Measurable (flatChart T β) :=
    (measurable_flatChart (T := T)).comp measurable_prodMk_left
  have h_quad (g : (Fin 2 ⊕ ι → A) → ℝ≥0∞) (hg : Measurable g) (β : skewAdjoint A) :
      ∫⁻ x, g x ∂quadricMeasure T β = ∫⁻ p, ∫⁻ a, g (flatChart T β (p, a)) ∂skewMeasure := by
    rw [lintegral_map hg (h_chart β), lintegral_prod]
    exact (hg.comp (h_chart β)).aemeasurable
  refine ⟨fun {f} hf hf_supp ↦ ?_, fun f hf ↦ ?_⟩
  · have hfm : Measurable fun x ↦ (f x : ℝ≥0∞) := hf.measurable.coe_nnreal_ennreal
    simp only [h_quad _ hfm]
    set B : A × (ι → A) → ℝ≥0∞ := fun p ↦ ofNNReal (iSup f) *
      ⨆ β : skewAdjoint A, skewMeasure {a | flatChart T β (p, a) ∈ tsupport f}
    have hB : ∫⁻ p, B p < ∞ := by
      simp only [B]
      rw [lintegral_const_mul' _ _ coe_ne_top]
      exact mul_lt_top coe_lt_top (lintegral_iSup_fibre_lt_top hf_supp)
    refine ⟨continuous_iff_continuousAt.2 fun b ↦ ?_,
      fun b ↦ (lintegral_mono (lintegral_flatChart_le hf hf_supp b)).trans_lt hB⟩
    have h_meas (β : skewAdjoint A) :
        Measurable fun p : A × (ι → A) ↦ ∫⁻ a, f (flatChart T β (p, a)) ∂skewMeasure :=
      (hfm.comp (h_chart β)).lintegral_prod_right'
    exact tendsto_lintegral_filter_of_dominated_convergence B (.of_forall h_meas)
      (.of_forall fun β ↦ .of_forall (lintegral_flatChart_le hf hf_supp β)) hB.ne
      (h_unit.mono fun p hp ↦ (continuous_lintegral_flatChart hT hf hf_supp hp).continuousAt)
  · have h_form : Continuous fun x : Fin 2 ⊕ ι → A ↦ star x ⬝ᵥ planeSumGram T *ᵥ x :=
      continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
    set Φ : (Fin 2 ⊕ ι → A) → ℝ≥0∞ := fun x ↦ f (star x ⬝ᵥ planeSumGram T *ᵥ x, x)
    have hΦ : Measurable Φ := hf.comp (h_form.measurable.prodMk measurable_id)
    set F : skewAdjoint A → A × (ι → A) → ℝ≥0∞ := fun β p ↦
      ∫⁻ a, f (skewUnit⁻¹.val * β, flatChart T β (p, a)) ∂skewMeasure
    have h_rhs (β : skewAdjoint A) :
        ∫⁻ x, f (skewUnit⁻¹.val * β, x) ∂quadricMeasure T β = ∫⁻ p, F β p :=
      h_quad _ (hf.comp measurable_prodMk_left) β
    have hF : Measurable fun z : (A × (ι → A)) × skewAdjoint A ↦ F z.2 z.1 := by
      have h : Measurable fun w : ((A × (ι → A)) × skewAdjoint A) × skewAdjoint A ↦
          f (skewUnit⁻¹.val * w.1.2, flatChart T w.1.2 (w.1.1, w.2)) := by
        refine hf.comp (Measurable.prodMk ?_ ?_)
        · exact (measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)).const_mul _
        · exact (measurable_flatChart (T := T)).comp
            ((measurable_snd.comp measurable_fst).prodMk
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact h.lintegral_prod_right'
    have h_pair := measurePreserving_pair_sumElim (A := A) (ι := ι)
    have h_coords : ∫⁻ x, Φ x = ∫⁻ p : A × (ι → A), ∫⁻ s : A, Φ (![s, p.1] ⊕ᵥ p.2) := by
      rw [← h_pair.lintegral_comp hΦ, Measure.volume_eq_prod, lintegral_prod_symm']
      exact hΦ.comp h_pair.measurable
    simp only [h_rhs]
    show ∫⁻ x, Φ x = _
    rw [h_coords, lintegral_congr_of_ae_imp h_unit
      (fun p hp ↦ show ∫⁻ s, Φ (![s, p.1] ⊕ᵥ p.2) = ∫⁻ β, F β p ∂skewMeasure from
        lintegral_form_eq_lintegral_flatChart hT hf hp.unit p.2)]
    exact lintegral_lintegral_swap hF.aemeasurable

end Place

end New.Floors
