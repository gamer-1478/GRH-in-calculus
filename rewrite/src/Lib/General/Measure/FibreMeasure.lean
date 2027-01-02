import Lib.Base

/-!
# Fibre densities as limits of slab mass over slab volume

`π : X → B`, `μ` on `X`, `ν` on the base. `New.LeFibreMeasure μ ν π b l` says that `l` is at most
"mass of the slab `π⁻¹S` divided by the volume of `S`" as the open set `S` shrinks to `b`.
The calculus model on the line is `New.tendsto_slab_average`; the general statements are Fatou's
lemma along sequences and Tonelli.
-/

namespace New

open MeasureTheory Measure Filter Topology Set ENNReal

/-- The thin-slab limit on the line: (slab mass)/(thickness) tends to the density at the centre. -/
theorem tendsto_slab_average {A : ℝ → ℝ} (hA : Continuous A) (b : ℝ) :
    Tendsto (fun ε : ℝ ↦ (∫ t in (b - ε)..(b + ε), A t) / (2 * ε)) (𝓝[>] 0) (𝓝 (A b)) := by
  set G : ℝ → ℝ := fun x ↦ ∫ t in b..x, A t with hG
  have hd : HasDerivAt G (A b) b := (hA.integral_hasStrictDerivAt b b).hasDerivAt
  have hs := hasDerivAt_iff_tendsto_slope_zero.1 hd
  have h_right : Tendsto (fun ε : ℝ ↦ ε⁻¹ • (G (b + ε) - G b)) (𝓝[>] 0) (𝓝 (A b)) :=
    hs.mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) ↦ hx.ne')
  have h_neg : Tendsto (fun ε : ℝ ↦ -ε) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ (neg_neg_of_pos hx).ne
  have h_left := hs.comp h_neg
  have h := (h_right.add h_left).div_const 2
  rw [add_self_div_two] at h
  refine h.congr fun ε ↦ ?_
  have h_add := intervalIntegral.integral_interval_sub_left (hA.intervalIntegrable (μ := volume) b (b + ε))
    (hA.intervalIntegrable (μ := volume) b (b - ε))
  have h_minus : b + -ε = b - ε := (sub_eq_add_neg b ε).symm
  simp only [Function.comp, smul_eq_mul, hG, h_minus, intervalIntegral.integral_same, sub_zero,
    inv_neg]
  rw [← h_add]
  ring

variable {X X' B B' P : Type*} [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace X']
  [MeasurableSpace X'] [TopologicalSpace B] [MeasurableSpace B] [TopologicalSpace B']
  [MeasurableSpace B'] [MeasurableSpace P]

omit [MeasurableSpace X] in
/-- Lower semicontinuity passes under the integral (Fatou along a sequence). -/
theorem lowerSemicontinuousAt_lintegral [FirstCountableTopology X] {ρ : Measure P}
    {F : X → P → ℝ≥0∞} {x₀ : X} (h_meas : ∀ x : X, Measurable (F x))
    (h_lsc : ∀ᵐ p : P ∂ρ, LowerSemicontinuousAt (F · p) x₀) :
    LowerSemicontinuousAt (fun x : X ↦ ∫⁻ p : P, F x p ∂ρ) x₀ := by
  intro c hc
  by_contra h
  rw [Filter.not_eventually] at h
  obtain ⟨x, hx, h_le⟩ := exists_seq_forall_of_frequently h
  have h_point : ∀ᵐ p ∂ρ, F x₀ p ≤ liminf (fun n ↦ F (x n) p) atTop := by
    filter_upwards [h_lsc] with p hp
    refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
    exact Filter.le_liminf_of_le (h := (hx.eventually (hp y hy)).mono fun _ hn ↦ hn.le)
  refine absurd hc (not_lt.2 ?_)
  calc ∫⁻ p, F x₀ p ∂ρ ≤ ∫⁻ p, liminf (fun n ↦ F (x n) p) atTop ∂ρ := lintegral_mono_ae h_point
    _ ≤ liminf (fun n ↦ ∫⁻ p, F (x n) p ∂ρ) atTop := lintegral_liminf_le fun n ↦ h_meas (x n)
    _ ≤ c := liminf_le_of_frequently_le' (Frequently.of_forall fun n ↦ not_lt.1 (h_le n))

/-- A lower semicontinuous density whose slab averages near `b` are `≤ C` is `≤ C` at `b`. -/
theorem le_of_setLIntegral_le [OpensMeasurableSpace B] {ν : Measure B} [ν.IsOpenPosMeasure]
    [IsLocallyFiniteMeasure ν] {A : B → ℝ≥0∞} {b : B} {C : ℝ≥0∞} (hA : LowerSemicontinuousAt A b)
    (h_mean : ∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S → ∫⁻ t : B in S, A t ∂ν ≤ C * ν S) :
    A b ≤ C := by
  by_contra h
  obtain ⟨c, hCc, hcA⟩ := exists_between (not_le.1 h)
  obtain ⟨U, hU, h_U⟩ := eventually_smallSets.1 h_mean
  obtain ⟨W, hW, hW_fin⟩ := ν.finiteAt_nhds b
  set S : Set B := interior (U ∩ W ∩ {t | c < A t}) with hS
  have hbS : b ∈ S := mem_interior_iff_mem_nhds.2 (inter_mem (inter_mem hU hW) (hA c hcA))
  have hS_sub : S ⊆ U ∩ W ∩ {t | c < A t} := interior_subset
  have h_pos : ν S ≠ 0 := (isOpen_interior.measure_pos ν ⟨b, hbS⟩).ne'
  have h_fin : ν S ≠ ∞ := ((measure_mono fun t ht ↦ (hS_sub ht).1.2).trans_lt hW_fin).ne
  have h_low : c * ν S ≤ ∫⁻ t in S, A t ∂ν := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' isOpen_interior.measurableSet fun t ht ↦ (hS_sub ht).2.le
  have h_up := h_U S (fun t ht ↦ (hS_sub ht).1.1) isOpen_interior
  exact absurd ((ENNReal.mul_le_mul_iff_left h_pos h_fin).1 (h_low.trans h_up)) (not_le.2 hCc)

/-- `l` is at most the fibre density `dμ/dν` of `π` over `b`: whenever the slabs `π⁻¹S` carry at
most `C ν(S)` of the lower semicontinuous weight `K ≥ 0`, then `∫ K dl ≤ C`. -/
def LeFibreMeasure (μ : Measure X) (ν : Measure B) (π : X → B) (b : B) (l : Measure X) : Prop :=
  ∀ K : X → ℝ≥0∞, LowerSemicontinuous K → ∀ C : ℝ≥0∞,
    (∀ᶠ S : Set B in (𝓝 b).smallSets, IsOpen S → ∫⁻ x : X in π ⁻¹' S, K x ∂μ ≤ C * ν S) →
    ∫⁻ x : X, K x ∂l ≤ C

namespace LeFibreMeasure

variable {μ μ' l l' : Measure X} {ν : Measure B} {ν' : Measure B'} {π π' : X → B} {b : B}

/-- A parametrisation `ψ t p` of part of the fibre over `t`, with density `w t p`. -/
theorem of_coordinates [OpensMeasurableSpace X] [OpensMeasurableSpace B] [FirstCountableTopology B]
    [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure ν] {ρ : Measure P} [SFinite ρ]
    {ψ : B → P → X} {w : B → P → ℝ≥0∞} {V : Set B} (hπ : Measurable π)
    (hψ : Measurable ψ.uncurry) (hw : Measurable w.uncurry) (hV : V ∈ 𝓝 b)
    (h_fibre : ∀ t ∈ V, ∀ᵐ p : P ∂ρ, w t p ≠ 0 → π (ψ t p) = t)
    (h_cont : ∀ᵐ p : P ∂ρ, ContinuousAt (ψ · p) b ∧ ContinuousAt (w · p) b)
    (h_le : ∀ K : X → ℝ≥0∞, Measurable K →
      ∫⁻ t : B in V, ∫⁻ p : P, w t p * K (ψ t p) ∂ρ ∂ν ≤ ∫⁻ x : X, K x ∂μ) :
    LeFibreMeasure μ ν π b ((ρ.withDensity (w b)).map (ψ b)) := by
  intro K hK C hC
  have hKm : Measurable K := hK.measurable
  have hψb : Measurable (ψ b) := hψ.of_uncurry_left
  have hwb : Measurable (w b) := hw.of_uncurry_left
  rw [lintegral_map hKm hψb, lintegral_withDensity_eq_lintegral_mul _ hwb
    (g := fun a ↦ K (ψ b a)) (hKm.comp hψb)]
  refine le_of_setLIntegral_le (ν := ν) (A := fun t ↦ ∫⁻ p, w t p * K (ψ t p) ∂ρ) ?_ ?_
  · refine lowerSemicontinuousAt_lintegral
      (fun t ↦ (hw.of_uncurry_left).mul (hKm.comp hψ.of_uncurry_left)) ?_
    filter_upwards [h_cont] with p hp
    rw [lowerSemicontinuousAt_iff_le_liminf]
    refine le_trans ?_ ENNReal.le_liminf_mul
    exact mul_le_mul' hp.2.tendsto.liminf_eq.ge
      (lowerSemicontinuousAt_iff_le_liminf.1 ((hK _).comp hp.1))
  · filter_upwards [hC, eventually_smallSets_subset.2 hV] with S h_bound hSV hS
    have hπS : MeasurableSet (π ⁻¹' S) := hπ hS.measurableSet
    -- The slab identity: the parametrised mass over `S` lies inside the slab `π⁻¹ S`.
    have h_slab : ∀ t ∈ S, ∫⁻ p, w t p * K (ψ t p) ∂ρ
        = ∫⁻ p, w t p * (π ⁻¹' S).indicator K (ψ t p) ∂ρ := by
      intro t ht
      refine lintegral_congr_ae ((h_fibre t (hSV ht)).mono fun p hp ↦ ?_)
      by_cases h0 : w t p = 0
      · simp [h0]
      · have : ψ t p ∈ π ⁻¹' S := by rw [mem_preimage, hp h0]; exact ht
        simp only [indicator_of_mem this]
    rw [setLIntegral_congr_fun hS.measurableSet h_slab]
    refine (lintegral_mono_set hSV).trans ((h_le _ (hKm.indicator hπS)).trans ?_)
    rw [lintegral_indicator hπS]
    exact h_bound hS

/-- Product coordinates `(t, p)` adapted to `π`: the slice `p ↦ φ (b, p)` carries the fibre measure.
This is the Fubini case of the slab limit. -/
theorem of_measurePreserving [OpensMeasurableSpace X] [OpensMeasurableSpace B]
    [FirstCountableTopology B] [ν.IsOpenPosMeasure] [IsLocallyFiniteMeasure ν] {ρ : Measure P}
    [SFinite ρ] {φ : B × P → X} (hφ : MeasurePreserving φ (ν.prod ρ) μ) (hπ : Measurable π)
    (h_fibre : ∀ (t : B) (p : P), π (φ (t, p)) = t)
    (h_cont : ∀ p : P, ContinuousAt (fun t : B ↦ φ (t, p)) b) :
    LeFibreMeasure μ ν π b (ρ.map fun p : P ↦ φ (b, p)) := by
  have h := of_coordinates (μ := μ) (ν := ν) (π := π) (b := b) (ρ := ρ)
    (ψ := fun t p ↦ φ (t, p)) (w := fun _ _ ↦ 1) (V := univ) hπ hφ.measurable measurable_const
    univ_mem (fun t _ ↦ Eventually.of_forall fun p _ ↦ h_fibre t p)
    (Eventually.of_forall fun p ↦ ⟨h_cont p, continuousAt_const⟩) (fun K hK ↦ by
      have hKφ : Measurable fun z : B × P ↦ K (φ z) := hK.comp hφ.measurable
      simp only [one_mul, Measure.restrict_univ]
      rw [← hφ.lintegral_comp hK, lintegral_prod _ hKφ.aemeasurable])
  have h1 : ρ.withDensity (fun _ : P ↦ (1 : ℝ≥0∞)) = ρ := withDensity_one
  rwa [h1] at h

/-- Monotonicity: a larger ambient measure and a smaller fibre measure. -/
theorem mono (hl : LeFibreMeasure μ ν π b l) (hμ_le : μ ≤ μ') (hl_le : l' ≤ l) :
    LeFibreMeasure μ' ν π b l' := by
  intro K hK C hC
  refine le_trans (lintegral_mono' hl_le le_rfl) (hl K hK C ?_)
  filter_upwards [hC] with S h hS
  exact le_trans (lintegral_mono' (Measure.restrict_mono subset_rfl hμ_le) le_rfl) (h hS)

/-- Only the values of `π` up to `μ`-null sets matter. -/
theorem congr (hl : LeFibreMeasure μ ν π b l) (hπ : π =ᵐ[μ] π') : LeFibreMeasure μ ν π' b l := by
  intro K hK C hC
  refine hl K hK C ?_
  filter_upwards [hC] with S h hS
  rw [setLIntegral_congr (hπ.preimage S)]
  exact h hS

/-- Both measures may be multiplied by a finite constant. -/
theorem smul (hl : LeFibreMeasure μ ν π b l) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    LeFibreMeasure (c • μ) ν π b (c • l) := by
  intro K hK C hC
  have hcK : LowerSemicontinuous fun x ↦ c * K x :=
    (ENNReal.continuous_const_mul hc).comp_lowerSemicontinuous hK mul_right_mono
  rw [lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' c K hc]
  refine hl _ hcK C ?_
  filter_upwards [hC] with S h hS
  rw [lintegral_const_mul' c K hc, ← smul_eq_mul, ← lintegral_smul_measure,
    ← Measure.restrict_smul]
  exact h hS

/-- Relabelling the base by a measure-preserving homeomorphism. -/
theorem comp_homeomorph [BorelSpace B] [BorelSpace B'] (hl : LeFibreMeasure μ ν π b l) (e : B ≃ₜ B')
    (he : MeasurePreserving e ν ν') : LeFibreMeasure μ ν' (e ∘ π) (e b) l := by
  intro K hK C hC
  refine hl K hK C ?_
  obtain ⟨U, hU, h_U⟩ := eventually_smallSets.1 hC
  refine eventually_smallSets.2 ⟨e ⁻¹' U, e.continuous.continuousAt.preimage_mem_nhds hU,
    fun S hS hS_open ↦ ?_⟩
  have h_open : IsOpen (e '' S) := e.isOpenMap S hS_open
  have h := h_U (e '' S) (image_subset_iff.2 hS) h_open
  have h_slab : (e ∘ π) ⁻¹' (e '' S) = π ⁻¹' S := by
    rw [preimage_comp, preimage_image_eq S e.injective]
  have h_vol : ν' (e '' S) = ν S := by
    rw [← he.measure_preimage h_open.measurableSet.nullMeasurableSet,
      preimage_image_eq S e.injective]
  rwa [h_slab, h_vol] at h

/-- Iterated slab limits: first along `π`, then along a continuous `π₂` inside the fibre. -/
theorem trans {π₂ : X → B'} {b' : B'} [SFinite ν'] [OpensMeasurableSpace X]
    (hl : LeFibreMeasure μ ν π b l) (hl' : LeFibreMeasure l ν' π₂ b' l') (hπ₂ : Continuous π₂) :
    LeFibreMeasure μ (ν.prod ν') (fun x : X ↦ (π x, π₂ x)) (b, b') l' := by
  intro K hK C hC
  obtain ⟨V, hV, h_V⟩ := eventually_smallSets.1 hC
  obtain ⟨W, hW, W', hW', h_WW⟩ := mem_nhds_prod_iff.1 hV
  refine hl' K hK C (eventually_smallSets.2 ⟨W', hW', fun S' hS' hS'_open ↦ ?_⟩)
  have hT : IsOpen (π₂ ⁻¹' S') := hS'_open.preimage hπ₂
  have h_cut : LowerSemicontinuous ((π₂ ⁻¹' S').indicator K) := by
    refine lowerSemicontinuous_iff_isOpen_preimage.2 fun c ↦ ?_
    have h_set : (π₂ ⁻¹' S').indicator K ⁻¹' Ioi c = π₂ ⁻¹' S' ∩ K ⁻¹' Ioi c := by
      ext x
      by_cases hx : x ∈ π₂ ⁻¹' S'
      · simp only [mem_preimage, indicator_of_mem hx, mem_inter_iff, mem_Ioi]
        exact ⟨fun h ↦ ⟨hx, h⟩, And.right⟩
      · simp only [mem_preimage, indicator_of_notMem hx, mem_inter_iff, mem_Ioi]
        exact ⟨fun h ↦ absurd h not_lt_bot, fun h ↦ absurd h.1 hx⟩
    rw [h_set]
    exact hT.inter (hK.isOpen_preimage c)
  rw [← lintegral_indicator hT.measurableSet]
  refine hl _ h_cut _ (eventually_smallSets.2 ⟨W, hW, fun S hS hS_open ↦ ?_⟩)
  have h_box : S ×ˢ S' ⊆ V := (prod_mono hS hS').trans h_WW
  have h := h_V _ h_box (hS_open.prod hS'_open)
  have h_pre : (fun x : X ↦ (π x, π₂ x)) ⁻¹' (S ×ˢ S') = π₂ ⁻¹' S' ∩ π ⁻¹' S := by
    rw [mk_preimage_prod, inter_comm]
  rw [h_pre, prod_prod] at h
  rw [lintegral_indicator hT.measurableSet, Measure.restrict_restrict hT.measurableSet,
    mul_assoc, mul_comm (ν' S')]
  exact h

/-- Averaging over a family of maps that respect `π` (Tonelli in the family parameter). -/
theorem map_prod [OpensMeasurableSpace X'] [OpensMeasurableSpace B] [FirstCountableTopology X]
    [SFinite μ] [SFinite l] {ρ : Measure P} [SFinite ρ] {φ : P × X → X'} {π₀ : X' → B}
    (hl : LeFibreMeasure μ ν π b l) (hφ : Measurable φ)
    (h_cont : ∀ p : P, Continuous fun x : X ↦ φ (p, x)) (hπ₀ : Measurable π₀)
    (h_comm : ∀ (p : P) (x : X), π₀ (φ (p, x)) = π x) :
    LeFibreMeasure ((ρ.prod μ).map φ) ν π₀ b ((ρ.prod l).map φ) := by
  intro K hK C hC
  have hKm : Measurable K := hK.measurable
  have hKφ : Measurable fun z : P × X ↦ K (φ z) := hKm.comp hφ
  -- The average of `K` over the family.
  have h_avg : LowerSemicontinuous fun x ↦ ∫⁻ p, K (φ (p, x)) ∂ρ := fun x ↦
    lowerSemicontinuousAt_lintegral (fun y ↦ hKφ.comp measurable_prodMk_right)
      (Eventually.of_forall fun p ↦ hK.comp (h_cont p) x)
  rw [lintegral_map hKm hφ, lintegral_prod_symm' _ hKφ]
  refine hl _ h_avg C ?_
  filter_upwards [hC] with S h hS
  refine le_of_eq_of_le ?_ (h hS)
  have h_pre : φ ⁻¹' (π₀ ⁻¹' S) = univ ×ˢ (π ⁻¹' S) := by
    ext ⟨p, x⟩
    simp [h_comm]
  rw [setLIntegral_map (hπ₀ hS.measurableSet) hKm hφ, h_pre, ← Measure.prod_restrict,
    Measure.restrict_univ, lintegral_prod_symm' _ hKφ]

/-- Pushing the whole picture forward by a continuous map over the base. -/
theorem map [OpensMeasurableSpace X'] [OpensMeasurableSpace B] {φ : X → X'} {π₀ : X' → B}
    (hl : LeFibreMeasure μ ν (π₀ ∘ φ) b l) (hφ : Measurable φ) (h_cont : Continuous φ)
    (hπ₀ : Measurable π₀) : LeFibreMeasure (μ.map φ) ν π₀ b (l.map φ) := by
  intro K hK C hC
  have hKm : Measurable K := hK.measurable
  rw [lintegral_map hKm hφ]
  refine hl (fun x ↦ K (φ x)) (hK.comp h_cont) C ?_
  filter_upwards [hC] with S h hS
  have h' := h hS
  rwa [setLIntegral_map (hπ₀ hS.measurableSet) hKm hφ] at h'

end LeFibreMeasure

end New
