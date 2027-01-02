import Lib.Adelic.QuotientMeasure.Basic

/-!
# Unfolding in stages: summing over a subgroup first

Model: integrals over `Γ \ G` (`Γ` discrete) are integrals of `Γ`-periodic functions over a
fundamental domain `E`. To compare two such integrals, cut the space into translates: for `Λ ≤ H`
with domain `D`, `H` is tiled by the translates of `D`, and for every point exactly one translate
by `Γ` lies in `E`. So a strip over `D` carries the same values as `E`.

* `New.exists_integral_comp_quotMeasure_eq_smul`: pull-back along a surjection `H → G` multiplies
  quotient integrals by a constant.
* `New.integral_quotMeasure_stages`, `New.integral_quotMeasure_eq_integral_cosetMeasure`(`_prod`):
  iterated integrals, the inner one over `Λ \ H`.
* `New.Exchange.exists_integral_stages_eq_mul`: the integral is a fixed multiple of the inner one.
* `New.integral_quotMeasure_eq_zero_of_mean`, `_of_twist`: vanishing criteria.
-/

section UnfoldingInStages

open MeasureTheory Measure Topology MulAction Function ProbabilityTheory ENNReal

variable {G H V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Γ : Subgroup G} [DiscreteTopology Γ]
  (Λ : Subgroup H) [DiscreteTopology Λ]
  (μ : Measure G) [IsHaarMeasure μ]
  (ν : Measure H) [IsHaarMeasure ν]

/-- For a continuous surjection `π : H → G` with `π Λ ≤ Γ` and unimodular Haar measures, there is
`c` with `∫_{Λ\H} F ∘ π = c ∫_{Γ\G} F` for all measurable `Γ`-invariant `F`. -/
lemma New.exists_integral_comp_quotMeasure_eq_smul [T2Space H]
    [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    {π : H →* G} (hπ : Continuous π) (hπ_surj : Surjective π) (hΛ : Λ ≤ Γ.comap π) :
    ∃ c : ℝ, ∀ F : G → V, Measurable F → Γ.FixesLeft F →
      ∫ r : H, F (π r) ∂Λ.quotMeasure ν = c • ∫ g : G, F g ∂Γ.quotMeasure μ := by
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict Λ ν
  obtain ⟨E, hE, h_oneE, h_eqE⟩ := exists_quotMeasure_eq_restrict Γ μ
  -- the measure `κ f = ∫_D ∑_γ f (γ π r) dr` on `G` is right invariant
  let κ : Measure G := ((ν.restrict D).prod count).map fun p : H × Γ ↦ (p.2 : G) * π p.1
  have h_map : Measurable fun p : H × Γ ↦ (p.2 : G) * π p.1 :=
    (measurable_subtype_coe.comp measurable_snd).mul (hπ.measurable.comp measurable_fst)
  have hκ_int (f : G → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ g, f g ∂κ = ∫⁻ r in D, ∑' γ : Γ, f (γ * π r) ∂ν := by
    rw [lintegral_map hf h_map,
      lintegral_prod (fun p : H × Γ ↦ f ((p.2 : G) * π p.1)) (hf.comp h_map).aemeasurable]
    simp only [lintegral_count]
  have hκ : κ.IsMulRightInvariant := by
    refine ⟨hπ_surj.forall.2 fun a ↦ Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
    rw [lintegral_map hf (measurable_mul_const _),
      hκ_int (fun g ↦ f (g * π a)) (hf.comp (measurable_mul_const _)), hκ_int f hf]
    set S : H → ℝ≥0∞ := fun r ↦ ∑' γ : Γ, f (γ * π r) with hS_def
    have hS : Measurable S := Measurable.ennreal_tsum fun γ ↦
      hf.comp (measurable_const.mul hπ.measurable)
    have hS_inv (δ : Λ) (r : H) : S (δ • r) = S r := by
      simpa [hS_def, Subgroup.smul_def, mul_assoc] using
        (Equiv.mulRight (⟨π δ, hΛ δ.2⟩ : Γ)).tsum_eq fun γ : Γ ↦ f (γ * π r)
    -- `D a` is again a fundamental domain
    set D' : Set H := (· * a⁻¹) ⁻¹' D with hD'_def
    have hD' : MeasurableSet D' := measurable_mul_const a⁻¹ hD
    have h_one' (r : H) : ∃! δ : Λ, δ • r ∈ D' := by
      simpa [hD'_def, Subgroup.smul_def, mul_assoc] using h_one (r * a⁻¹)
    have h_pre : (· * a) ⁻¹' D' = D := by
      ext r
      simp [hD'_def]
    have h_move := (measurePreserving_mul_right ν a).setLIntegral_comp_preimage hD' hS
    rw [h_pre, setLIntegral_tile_eq hD' h_one' hD h_one hS hS_inv] at h_move
    simpa only [hS_def, map_mul, ← mul_assoc] using h_move
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, κ = d • μ := exists_eq_smul_haar μ hκ
  refine ⟨d.toReal, fun F hF hF_inv ↦ ?_⟩
  have h_dist : IdentDistrib (F ∘ π) F (ν.restrict D) (d • μ.restrict E) := by
    refine ⟨(hF.comp hπ.measurable).aemeasurable, hF.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
    have hA : MeasurableSet (F ⁻¹' s ∩ E) := (hF hs).inter hE
    -- evaluate `κ` on the part of `F⁻¹ s` inside `E`: one `γ` contributes for each `r`
    have h_point (r : H) : ∑' γ : Γ, (F ⁻¹' s ∩ E).indicator (1 : G → ℝ≥0∞) (γ * π r)
        = ((F ∘ π) ⁻¹' s).indicator 1 r := by
      obtain ⟨γ₀, h_mem, h_uni⟩ := h_oneE (π r)
      rw [tsum_eq_single γ₀ fun γ hγ ↦
        Set.indicator_of_notMem (fun hm ↦ hγ (h_uni γ hm.2)) _]
      have h_val : F (γ₀ * π r) = F (π r) := hF_inv γ₀ γ₀.2 _
      have h_mem' : (γ₀ : G) * π r ∈ E := h_mem
      classical
      simp [Set.indicator_apply, h_val, h_mem']
    have h_eval := hκ_int _ (measurable_one.indicator hA)
    rw [lintegral_indicator_one hA, lintegral_congr h_point,
      lintegral_indicator_one ((hF.comp hπ.measurable) hs), hd] at h_eval
    rw [Measure.map_apply (hF.comp hπ.measurable) hs, Measure.map_apply hF hs, ← h_eval,
      Measure.smul_apply, Measure.smul_apply, Measure.restrict_apply (hF hs)]
  rw [h_eq, h_eqE, ← integral_smul_measure]
  exact h_dist.integral_eq

/-- Unfolding in stages: if `(z, h) ↦ i h * T z` carries `m ⊗ ν` to `μ` and `Γ = i Λ`, the
integral over `Γ \ G` is the integral over `z` of the integral over `Λ \ H`. -/
lemma New.integral_quotMeasure_stages [T2Space H] {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    {μ : Measure G} [SFinite m] (T : Z → G) {i : H →* G} (hi : Injective i)
    (hT : MeasurePreserving (fun p : Z × H ↦ i p.2 * T p.1) (m.prod ν) μ) (hΓ : Λ.map i = Γ)
    {F : G → V} (hF : Measurable F) (hF_inv : Γ.FixesLeft F)
    (hF_int : Integrable F (Γ.quotMeasure μ)) :
    Integrable (fun z : Z ↦ ∫ a : H, F (i a * T z) ∂Λ.quotMeasure ν) m ∧
    ∫ g : G, F g ∂Γ.quotMeasure μ = ∫ z : Z, ∫ a : H, F (i a * T z) ∂Λ.quotMeasure ν ∂m := by
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict Λ ν
  obtain ⟨E, hE, h_oneE, h_eqE⟩ := exists_quotMeasure_eq_restrict Γ μ
  let e : Λ ≃* Γ := (Λ.equivMapOfInjective _ hi).trans (.subgroupCongr hΓ)
  have h_strip : Measurable fun p : Z × H ↦ F (i p.2 * T p.1) := hF.comp hT.measurable
  have h_dist : IdentDistrib F (fun p : Z × H ↦ F (i p.2 * T p.1)) (μ.restrict E)
      (m.prod (ν.restrict D)) := by
    refine ⟨hF.aemeasurable, h_strip.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
    have hA : MeasurableSet (F ⁻¹' s ∩ E) := (hF hs).inter hE
    have h_slice_meas : Measurable fun p : Z × H ↦
        (F ⁻¹' s ∩ E).indicator (1 : G → ℝ≥0∞) (i p.2 * T p.1) :=
      (measurable_one.indicator hA).comp hT.measurable
    -- for fixed `z`: cut `H` into translates of `D`, then exactly one translate lands in `E`
    have h_slice (z : Z) : ∫⁻ a, (F ⁻¹' s ∩ E).indicator (1 : G → ℝ≥0∞) (i a * T z) ∂ν
        = ν.restrict D (Prod.mk z ⁻¹' ((fun p : Z × H ↦ F (i p.2 * T p.1)) ⁻¹' s)) := by
      have h_sec : Measurable fun a : H ↦ (F ⁻¹' s ∩ E).indicator (1 : G → ℝ≥0∞) (i a * T z) :=
        h_slice_meas.comp measurable_prodMk_left
      have h_set : MeasurableSet (Prod.mk z ⁻¹' ((fun p : Z × H ↦ F (i p.2 * T p.1)) ⁻¹' s)) :=
        measurable_prodMk_left (h_strip hs)
      rw [lintegral_eq_tsum_tile hD h_one, ← lintegral_tsum (f := fun (δ : Λ) (x : H) ↦
        (F ⁻¹' s ∩ E).indicator (1 : G → ℝ≥0∞) (i (δ • x) * T z)) fun δ : Λ ↦
        (h_sec.comp (measurable_const_smul δ)).aemeasurable, ← lintegral_indicator_one h_set]
      refine lintegral_congr fun a ↦ ?_
      have h_act (δ : Λ) : i (δ • a : H) * T z = (e δ : G) * (i a * T z) := by
        have h_coe : (e δ : G) = i δ := rfl
        rw [h_coe, Subgroup.smul_def, smul_eq_mul, map_mul, mul_assoc]
      simp only [h_act]
      erw [e.toEquiv.tsum_eq fun γ : Γ ↦
        (F ⁻¹' s ∩ E).indicator (1 : G → ℝ≥0∞) (γ * (i a * T z))]
      obtain ⟨γ₀, h_mem, h_uni⟩ := h_oneE (i a * T z)
      rw [tsum_eq_single γ₀ fun γ hγ ↦
        Set.indicator_of_notMem (fun hm ↦ hγ (h_uni γ hm.2)) _]
      have h_val : F (γ₀ * (i a * T z)) = F (i a * T z) := hF_inv γ₀ γ₀.2 _
      have h_mem' : (γ₀ : G) * (i a * T z) ∈ E := h_mem
      classical
      simp [Set.indicator_apply, h_val, h_mem']
    rw [Measure.map_apply hF hs, Measure.map_apply h_strip hs, Measure.restrict_apply (hF hs),
      Measure.prod_apply (h_strip hs), ← lintegral_indicator_one hA,
      ← hT.lintegral_comp (measurable_one.indicator hA),
      lintegral_prod _ h_slice_meas.aemeasurable]
    exact lintegral_congr h_slice
  rw [h_eqE] at hF_int ⊢
  rw [h_eq]
  have h_int := h_dist.integrable_snd hF_int
  exact ⟨h_int.integral_prod_left, h_dist.integral_eq.trans (integral_prod _ h_int)⟩

/-- The measure on `G` computing integrals over `i(H) \ G`, for `H` acting by left translation. -/
noncomputable def New.cosetMeasure (i : H →* G) : Measure G :=
  letI := compHom G i
  orbitMeasure ν μ

/-- Integration in stages for a closed embedding `i : H → G` of a unimodular group: first over
`Λ \ H`, then over `i(H) \ G`. -/
lemma New.integral_quotMeasure_eq_integral_cosetMeasure [T2Space H]
    [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {F : G → V} (hF : Measurable F) (hF_inv : (Λ.map i).FixesLeft F)
    (hF_int : Integrable F ((Λ.map i).quotMeasure μ)) :
    Integrable (fun g : G ↦ ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν) (cosetMeasure μ ν i) ∧
    ∫ g : G, F g ∂(Λ.map i).quotMeasure μ =
      ∫ g : G, ∫ a : H, F (i a * g) ∂Λ.quotMeasure ν ∂cosetMeasure μ ν i := by
  let : MulAction H G := compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff ν G := hasCutoff_of_proper
  have : DiscreteTopology (Λ.map i) := (hi.isEmbedding.homeomorphImage Λ).discreteTopology
  have : SFinite (cosetMeasure μ ν i) := inferInstanceAs (SFinite (orbitMeasure ν μ))
  have h_unfold : MeasurePreserving (fun p : G × H ↦ i p.2 * p.1)
      ((cosetMeasure μ ν i).prod ν) μ := measurePreserving_orbitMeasure
  exact integral_quotMeasure_stages Λ ν (T := fun g : G ↦ g) hi.injective h_unfold (hΓ := rfl) hF
    hF_inv hF_int

/-- A nonnegative invariant function of integral zero on `i(H) \ G` vanishes on a dense set. -/
lemma New.dense_eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℝ} (hρ_nonneg : 0 ≤ ρ)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : Dense {g : G | ρ g = 0} := by
  let : MulAction H G := compHom G i
  have : SMulInvariantMeasure H G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul H G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff ν G := hasCutoff_of_proper
  have h_ae : ρ =ᵐ[cosetMeasure μ ν i] 0 :=
    (integral_eq_zero_iff_of_nonneg hρ_nonneg hρ_int).1 h_zero
  exact dense_of_ae_orbitMeasure (fun a g hg ↦ (hρ_inv a g).trans hg) h_ae

/-- A continuous such function is zero. -/
lemma New.eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℝ} (hρ_cont : Continuous ρ) (hρ_nonneg : 0 ≤ ρ)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : ρ = 0 :=
  Continuous.ext_on (dense_eq_zero_of_integral_cosetMeasure_eq_zero μ ν hi hρ_nonneg hρ_inv hρ_int
    h_zero) hρ_cont continuous_zero fun _ hg ↦ hg

/-- The complex form, for the real part. -/
lemma New.dense_re_eq_zero_of_integral_cosetMeasure_eq_zero [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {ρ : G → ℂ} (hρ_nonneg : ∀ g : G, 0 ≤ (ρ g).re)
    (hρ_inv : ∀ (a : H) (g : G), ρ (i a * g) = ρ g) (hρ_int : Integrable ρ (cosetMeasure μ ν i))
    (h_zero : ∫ g : G, ρ g ∂cosetMeasure μ ν i = 0) : Dense {g : G | (ρ g).re = 0} := by
  have h_re : ∫ g : G, (ρ g).re ∂cosetMeasure μ ν i = 0 := by
    have h := integral_re hρ_int
    rw [h_zero] at h
    simpa using h
  exact dense_eq_zero_of_integral_cosetMeasure_eq_zero μ ν hi (ρ := fun g ↦ (ρ g).re) hρ_nonneg
    (fun a g ↦ by rw [hρ_inv]) hρ_int.re h_re

variable [T2Space H]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G]
  [BorelSpace G] in
/-- The iterated integral over `Λ \ H` and then `L` is unchanged by translation in `L × H`. -/
lemma New.integral_integral_quotMeasure_translate {L : Type*} [Group L] [TopologicalSpace L]
    [MeasurableSpace L] [MeasurableMul L] (κ : Measure L) [κ.IsMulRightInvariant]
    [ν.IsMulRightInvariant] {i : L × H →* G} (hi : Continuous i) {F : G → ℂ} (hF : Continuous F)
    (hF_inv : (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F) (k : L × H) (g : G) :
    ∫ l : L, ∫ a : H, F (i (l, a) * (i k * g)) ∂Λ.quotMeasure ν ∂κ =
      ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ := by
  set I : L → ℂ := fun l ↦ ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν with hI
  have h_shift (l : L) :
      ∫ a : H, F (i (l, a) * (i k * g)) ∂Λ.quotMeasure ν = I (l * k.1) := by
    have h_inv (δ : Λ) (a : H) : F (i (l * k.1, δ • a) * g) = F (i (l * k.1, a) * g) := by
      have h_split : i (l * k.1, δ • a) = i (1, (δ : H)) * i (l * k.1, a) := by
        rw [← map_mul, Prod.mk_mul_mk, one_mul]
        rfl
      rw [h_split, mul_assoc]
      exact hF_inv _ ⟨δ, δ.2, rfl⟩ _
    have h_right := (identDistrib_orbitMeasure_mul_right (μ := ν) (ν := (count : Measure Λ)) k.2
      (F := fun a ↦ F (i (l * k.1, a) * g)) h_inv
      (Continuous.measurable (by fun_prop))).integral_eq
    refine Eq.trans ?_ h_right
    simp only [← mul_assoc, ← map_mul, Prod.mul_def]
  simp only [h_shift]
  exact integral_mul_right_eq_self I k.1

/-- Unfolding in stages for a closed subgroup `L × H`, with `Γ` the image of `Λ ≤ H`: inner
integral over `Λ \ H`, then `L`, then the quotient by `L × H`. -/
lemma New.integral_quotMeasure_eq_integral_cosetMeasure_prod {L : Type*} [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] [PolishSpace L] [LocallyCompactSpace L]
    [MeasurableSpace L] [BorelSpace L] (κ : Measure L) [IsHaarMeasure κ] [κ.IsMulRightInvariant]
    [ν.IsMulRightInvariant] {i : L × H →* G} (hi : IsClosedEmbedding i) {F : G → ℂ}
    (hF : Continuous F) (hF_inv : (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F)
    (hF_int : Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ)) :
    Integrable (fun g : G ↦ ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ)
      (cosetMeasure μ (κ.prod ν) i) ∧
    ∫ g : G, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ =
      ∫ g : G, ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ
        ∂cosetMeasure μ (κ.prod ν) i := by
  let : MulAction (L × H) G := compHom G i
  have : SMulInvariantMeasure (L × H) G μ := ⟨by simp [compHom_smul_def]⟩
  have : ProperSMul (L × H) G := properSMul_of_isClosedEmbedding i hi fun _ _ ↦ rfl
  have : HasCutoff (κ.prod ν) G := hasCutoff_of_proper
  have h_emb : IsEmbedding (i.comp (MonoidHom.inr L H)) :=
    hi.isEmbedding.comp (isEmbedding_prodMkRight 1)
  have : DiscreteTopology (Λ.map (i.comp (.inr L H))) := (h_emb.homeomorphImage Λ).discreteTopology
  set m : Measure G := cosetMeasure μ (κ.prod ν) i with hm
  have : SFinite m := inferInstanceAs (SFinite (orbitMeasure (κ.prod ν) μ))
  -- `G` is swept out by `i (1, a) * (i (l, 1) * x)`: first `x` and `l`, then the fibre `a`
  have h_sweep : MeasurePreserving (fun p : G × (L × H) ↦ i p.2 * p.1) (m.prod (κ.prod ν)) μ :=
    measurePreserving_orbitMeasure
  have h_join (l : L) (a : H) (x : G) :
      (i.comp (MonoidHom.inr L H)) a * (i (l, 1) * x) = i (l, a) * x := by
    rw [← mul_assoc, MonoidHom.comp_apply, ← map_mul]
    simp
  have h_unfold : MeasurePreserving
      (fun p : (G × L) × H ↦ (i.comp (MonoidHom.inr L H)) p.2 * (i (p.1.2, 1) * p.1.1))
      ((m.prod κ).prod ν) μ := by
    have h := h_sweep.comp (measurePreserving_prodAssoc m κ ν)
    simpa only [h_join, Function.comp_def, MeasurableEquiv.prodAssoc] using! h
  obtain ⟨h_int, h_eq⟩ := integral_quotMeasure_stages Λ ν
    (T := fun p : G × L ↦ i (p.2, 1) * p.1) h_emb.injective h_unfold (hΓ := rfl) hF.measurable
    hF_inv hF_int
  simp only [h_join] at h_int h_eq
  exact ⟨h_int.integral_prod_left, h_eq.trans (integral_prod _ h_int)⟩

/-- If every inner integral is, after some translation, `ρ g * c` with `re ρ ≥ 0` not vanishing
near `g₀`, then the integral over `Γ \ G` is `R c` with `R ≠ 0` independent of `F` and `c`. -/
lemma New.Exchange.exists_integral_stages_eq_mul {L : Type*} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [PolishSpace L] [LocallyCompactSpace L] [MeasurableSpace L]
    [BorelSpace L] (κ : Measure L) [IsHaarMeasure κ] [κ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    (i : L × H →* G) (hi : IsClosedEmbedding i) {g₀ : G} (ρ : G → ℂ)
    (hρ_nonneg : ∀ g : G, 0 ≤ (ρ g).re) (hρ_ne : ∀ᶠ g : G in 𝓝 g₀, (ρ g).re ≠ 0) :
    ∃ R : ℂ, R ≠ 0 ∧ ∀ F : G → ℂ, Continuous F →
      (Λ.map (i.comp (MonoidHom.inr L H))).FixesLeft F →
      Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ) →
      ∀ c : ℂ,
        (∀ g : G, ∃ k : L × H,
          ∫ l : L, ∫ a : H, F (i (l, a) * (i k * g)) ∂Λ.quotMeasure ν ∂κ = ρ g * c) →
        ∫ g : G, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).quotMeasure μ = R * c := by
  set J : ℂ := ∫ g : G, ρ g ∂cosetMeasure μ (κ.prod ν) i with hJ
  -- `R` is `∫ ρ`; if that vanishes then `c = 0` in every instance, and any `R` will do
  obtain ⟨R, hR_ne, hR⟩ : ∃ R : ℂ, R ≠ 0 ∧ (J ≠ 0 → R = J) := by
    by_cases h : J = 0
    · exact ⟨1, one_ne_zero, fun h' ↦ absurd h h'⟩
    · exact ⟨J, h, fun _ ↦ rfl⟩
  refine ⟨R, hR_ne, fun F hF hF_inv hF_int c h_inner ↦ ?_⟩
  obtain ⟨h_int, h_stages⟩ :=
    integral_quotMeasure_eq_integral_cosetMeasure_prod Λ μ ν κ hi hF hF_inv hF_int
  have h_value (g : G) :
      ∫ l : L, ∫ a : H, F (i (l, a) * g) ∂Λ.quotMeasure ν ∂κ = ρ g * c := by
    obtain ⟨k, hk⟩ := h_inner g
    rwa [integral_integral_quotMeasure_translate Λ ν κ hi.continuous hF hF_inv k g] at hk
  simp only [h_value] at h_int h_stages
  rw [integral_mul_const, ← hJ] at h_stages
  by_cases hc : c = 0
  · simpa [hc] using h_stages
  suffices hJ_ne : J ≠ 0 by rw [hR hJ_ne]; exact h_stages
  intro h_zero
  have hρ_int : Integrable ρ (cosetMeasure μ (κ.prod ν) i) := by
    simpa [hc] using h_int.div_const c
  have hρ_inv (k : L × H) (g : G) : ρ (i k * g) = ρ g := by
    refine mul_right_cancel₀ hc ?_
    rw [← h_value, ← h_value,
      integral_integral_quotMeasure_translate Λ ν κ hi.continuous hF hF_inv k g]
  have h_dense := dense_re_eq_zero_of_integral_cosetMeasure_eq_zero μ (κ.prod ν) hi hρ_nonneg
    hρ_inv hρ_int h_zero
  obtain ⟨g, hg_zero, hg_ne⟩ := ((mem_closure_iff_frequently.1 (h_dense g₀)).and_eventually
    hρ_ne).exists
  exact hg_ne hg_zero

end UnfoldingInStages

/-! ## Vanishing of quotient integrals by averaging or by a twist -/

section QuotientVanishing

open MeasureTheory Measure MulAction ProbabilityTheory Subgroup

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (μ : Measure G) [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ] {F : G → V}

/-- Let `Γ ≤ H` with `H` closed. If the average over `b` of the translates of `F` by
`translator x b ∈ H` is `a F`, and these scale the Haar measure of `H` by `d ≠ a`, then every
integral over `Γ \ H` vanishes, hence so does the integral over `Γ \ G`. -/
lemma New.integral_quotMeasure_eq_zero_of_mean (hF_inv : Γ.FixesLeft F) (hF : Continuous F)
    {H : Subgroup G} [IsClosed (H : Set G)] (hΓH : Γ ≤ H)
    {C : Type*} [MeasurableSpace C] (κ : Measure C) [IsProbabilityMeasure κ]
    (translator : G → C → H) (h_meas : ∀ x : G, Measurable (translator x)) (d : NNReal)
    (h_scale : ∀ (x : G) (b : C), (haar : Measure H).map (· * translator x b) = d • haar)
    {a : ℂ} (ha : a ≠ (d : ℂ))
    (h_mean : ∀ (s : H) (x : G), ∫ b : C, F (↑(s * translator x b) * x) ∂κ = a • F (s * x)) :
    (Γ.quotMeasure μ)[F] = 0 := by
  borelize V
  let Λ : Subgroup H := Γ.subgroupOf H
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict Λ (haar : Measure H)
  have h_fibre (x : G) : ∫ s, F (s * x) ∂Λ.quotMeasure haar = 0 := by
    rw [h_eq]
    by_cases h_int : Integrable (fun s : H ↦ F (s * x)) ((haar : Measure H).restrict D)
    swap
    · exact integral_undef h_int
    have h_cont : Continuous fun s : H ↦ F (s * x) := by fun_prop
    have h_inv (γ : Λ) (s : H) : F ((γ • s : H) * x) = F (s * x) := by
      simpa [Subgroup.smul_def, mul_assoc] using hF_inv γ γ.2 (s * x)
    -- right translation by `t` multiplies integrals over `Γ \ H` by `d`
    have h_shift (b : C) : IdentDistrib (fun s : H ↦ F (s * translator x b * x))
        (fun s : H ↦ F (s * x)) (haar.restrict D) (d • haar.restrict D) := by
      set t : H := translator x b with ht
      set D' : Set H := (· * t⁻¹) ⁻¹' D with hD'_def
      have hD' : MeasurableSet D' := measurable_mul_const t⁻¹ hD
      have h_one' (s : H) : ∃! δ : Λ, δ • s ∈ D' := by
        simpa [hD'_def, Subgroup.smul_def, mul_assoc] using h_one (s * t⁻¹)
      have h_pre : (· * t) ⁻¹' D' = D := by
        ext s
        simp [hD'_def]
      have h_map : (haar.restrict D).map (· * t) = d • (haar : Measure H).restrict D' := by
        rw [← h_pre, ← Measure.restrict_map (measurable_mul_const t) hD', ht, h_scale x b,
          Measure.restrict_smul]
      have h_move : IdentDistrib (fun s : H ↦ F (s * t * x)) (fun s : H ↦ F (s * x))
          (haar.restrict D) (d • haar.restrict D') := by
        have h_shifted : Continuous fun s : H ↦ F (s * t * x) := by fun_prop
        refine ⟨h_shifted.aemeasurable, h_cont.aemeasurable, ?_⟩
        rw [← h_map, Measure.map_map h_cont.measurable (measurable_mul_const t)]
        rfl
      have h_back := identDistrib_restrict_tile (μ := (haar : Measure H)) hD' h_one' hD h_one
        h_cont.measurable h_inv
      refine h_move.trans ⟨h_cont.aemeasurable, h_cont.aemeasurable, ?_⟩
      rw [Measure.map_smul, Measure.map_smul, h_back.map_eq]
      all_goals exact h_cont.aemeasurable
    have h_prod : Integrable (Function.uncurry fun (s : H) (b : C) ↦ F (s * translator x b * x))
        ((haar.restrict D).prod κ) := by
      have h_each (b : C) :
          Integrable (fun s : H ↦ F (s * translator x b * x)) (haar.restrict D) :=
        (h_shift b).integrable_iff.2 h_int.smul_measure_nnreal
      have h_joint : StronglyMeasurable
          (Function.uncurry fun (s : H) (b : C) ↦ F (s * translator x b * x)) := by
        refine hF.stronglyMeasurable.comp_measurable (Measurable.mul_const ?_ x)
        exact measurable_subtype_coe.comp
          (measurable_fst.mul ((h_meas x).comp measurable_snd))
      rw [integrable_prod_iff' h_joint.aestronglyMeasurable]
      refine ⟨.of_forall h_each, ?_⟩
      simp [Function.uncurry, fun b ↦ (h_shift b).norm.integral_eq]
    have h_two : a • ∫ s in D, F (s * x) ∂haar = (d : ℂ) • ∫ s in D, F (s * x) ∂haar :=
      calc a • ∫ s in D, F (s * x) ∂haar
          = ∫ s in D, ∫ b, F (s * translator x b * x) ∂κ ∂haar := by
            rw [← integral_smul a]
            exact integral_congr_ae (.of_forall fun s ↦ (h_mean s x).symm)
        _ = ∫ b, ∫ s in D, F (s * translator x b * x) ∂haar ∂κ := integral_integral_swap h_prod
        _ = (d : ℂ) • ∫ s in D, F (s * x) ∂haar := by
          simp [fun b ↦ (h_shift b).integral_eq, NNReal.smul_def]
    have h_diff : (a - d) • ∫ s in D, F (s * x) ∂haar = 0 := by rw [sub_smul, h_two, sub_self]
    exact (smul_eq_zero.1 h_diff).resolve_left (sub_ne_zero.2 ha)
  by_cases h_int : Integrable F (Γ.quotMeasure μ)
  swap
  · exact integral_undef h_int
  obtain ⟨β, hβ, hβ_one⟩ : HasCutoff (haar (G := H)).inv G := inferInstance
  have h_unfold :
      MeasurePreserving (fun p : G × H ↦ p.2 • p.1) ((μ.withDensity β).prod haar) μ := by
    simpa [hβ_one] using measurePreserving_smul_prod (ν := haar (G := H)) (μ := μ) hβ
  have h_stages := (integral_quotMeasure_stages Λ haar (T := fun x : G ↦ x) H.subtype_injective
    h_unfold (map_subgroupOf_eq_of_le hΓH) hF.measurable hF_inv h_int).2
  refine h_stages.trans ?_
  have h_zero (x : G) : ∫ s : H, F (H.subtype s * x) ∂Λ.quotMeasure haar = 0 := h_fibre x
  simp only [h_zero, integral_zero]

/-- If left translation by some `u` multiplies the `Γ`-invariant `F` by `c ≠ 1` with `‖c‖ = 1`,
the integral over `Γ \ G` vanishes. -/
lemma New.integral_quotMeasure_eq_zero_of_twist (hF_inv : Γ.FixesLeft F) (hF : Continuous F)
    {u : G} {c : ℂ} (hc : ‖c‖ = 1) (hc_ne : c ≠ 1) (hu : ∀ y : G, F (u * y) = c • F y) :
    (Γ.quotMeasure μ)[F] = 0 := by
  -- the closed group of those `s` which multiply `F` by a number of modulus one
  let graph : Set (G × Circle) := {p | ∀ y : G, F (p.1 * y) = (p.2 : ℂ) • F y}
  let S : Subgroup G :=
    { carrier := {s : G | ∃ z : Circle, ∀ y : G, F (s * y) = (z : ℂ) • F y}
      one_mem' := ⟨1, by simp⟩
      mul_mem' := by
        rintro r s ⟨z, hz⟩ ⟨w, hw⟩
        exact ⟨z * w, fun y ↦ by rw [mul_assoc, hz, hw, Circle.coe_mul, mul_smul]⟩
      inv_mem' := by
        rintro s ⟨z, hz⟩
        refine ⟨z⁻¹, fun y ↦ ?_⟩
        have h := hz (s⁻¹ * y)
        rw [mul_inv_cancel_left] at h
        rw [h, Circle.coe_inv, inv_smul_smul₀ z.coe_ne_zero] }
  have : IsClosed (S : Set G) := by
    have h_closed : IsClosed graph := by
      simp only [graph, Set.ofPred_forall]
      exact isClosed_iInter fun y ↦ isClosed_eq (by fun_prop) (by fun_prop)
    have h_image : (S : Set G) = Prod.fst '' graph := by
      ext s
      constructor
      · rintro ⟨z, hz⟩
        exact ⟨(s, z), hz, rfl⟩
      · rintro ⟨⟨t, z⟩, hz, rfl⟩
        exact ⟨z, hz⟩
    rw [h_image]
    exact isClosedMap_fst_of_compactSpace _ h_closed
  have hΓS : Γ ≤ S := fun γ hγ ↦ ⟨1, fun y ↦ by simp [hF_inv γ hγ]⟩
  have huS : u ∈ S := ⟨⟨c, mem_sphere_zero_iff_norm.2 hc⟩, hu⟩
  have h_twist (s : S) (x : G) : F (s * u * x) = c • F (s * x) := by
    obtain ⟨z, hz⟩ := s.2
    rw [mul_assoc, hz, hu, hz, smul_comm]
  obtain ⟨d, hd⟩ : ∃ d : NNReal, (haar : Measure S).map (· * ⟨u, huS⟩) = d • haar :=
    ⟨_, isMulLeftInvariant_eq_smul _ haar⟩
  -- `c = d` would force `d = ‖c‖ = 1`
  have hcd : c ≠ d := fun h ↦ hc_ne (by
    have h_norm : ‖(d : ℂ)‖ = 1 := h ▸ hc
    have h_d : (d : ℝ) = 1 := by simpa using h_norm
    rw [h, NNReal.coe_eq_one.1 h_d]
    simp)
  exact integral_quotMeasure_eq_zero_of_mean μ hF_inv hF hΓS (dirac u)
    (fun _ _ ↦ ⟨u, huS⟩) (fun _ ↦ measurable_const) d (fun _ _ ↦ hd) hcd
    fun s x ↦ by simpa using h_twist s x

end QuotientVanishing
