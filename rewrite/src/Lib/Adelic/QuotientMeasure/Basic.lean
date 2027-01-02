import Lib.General.Measure.IdempotentKernel

/-!
# Integration on a quotient: fundamental domains, tiling, unfolding, periodic means

Model: as for `ℝⁿ / ℤⁿ`. An integral over `Γ \ G` is the integral of a `Γ`-periodic function over a
fundamental domain `D`, a measurable set meeting every orbit exactly once; the translates of `D`
tile `G`, so a sum over `Γ` integrated over `D` is the integral over `G`. For a group `H` that is not
discrete the indicator of `D` is replaced by a weight `β ≥ 0` with `∫ β (h • x) dν(h) = 1`
(`New.IsCutoff`). The weight `New.chosenCutoff` is the indicator of a fundamental domain whenever
there is one, so `Γ.quotMeasure μ = μ.restrict D` for discrete `Γ`
(`New.exists_quotMeasure_eq_restrict`). The lattice `ℤⁿ ⊂ ℝⁿ` with the unit box is at the end.
-/

section QuotientMeasureDefs

open MeasureTheory Measure

variable {H X G : Type*} [MeasurableSpace H] [MeasurableSpace X] [SMul H X] (ν : Measure H)
  (μ : Measure X) [Group G] (N : Subgroup G)

/-- Cocompactness: some compact `C ⊆ G` contains a translate `γ g`, `γ ∈ N`, of every `g`. -/
@[to_additive]
abbrev Subgroup.IsCocompact [TopologicalSpace G] : Prop :=
  ∃ C : Set G, IsCompact C ∧ ∀ g : G, ∃ γ ∈ N, γ * g ∈ C

/-- `F` is periodic under `N` on the left: `F (γ g) = F g`. -/
@[simp]
abbrev Subgroup.FixesLeft {W : Sort*} (F : G → W) : Prop := ∀ γ ∈ N, ∀ g : G, F (γ * g) = F g

namespace New

/-- A weight of total mass one on every orbit: `β ≥ 0` measurable, `∫ β (h • x) dν(h) = 1`. -/
@[to_additive IsAddCutoff]
def IsCutoff (β : X → ENNReal) : Prop := Measurable β ∧ ∀ x : X, ∫⁻ h : H, β (h • x) ∂ν = 1

/-- A measurable set whose indicator is such a weight: for counting measure, a fundamental
domain. -/
@[to_additive IsAddTile]
def IsTile (D : Set X) : Prop := MeasurableSet D ∧ IsCutoff ν (D.indicator fun _ ↦ (1 : ENNReal))

open Classical in
/-- The chosen weight of the action: the indicator of a chosen fundamental domain if there is one,
and otherwise a chosen weight of mass one on each orbit. -/
@[to_additive chosenAddCutoff]
noncomputable def chosenCutoff : X → ENNReal :=
  if h : ∃ D : Set X, IsTile ν D then h.choose.indicator fun _ ↦ (1 : ENNReal)
  else Classical.epsilon (IsCutoff ν)

/-- The measure `β μ`, `β` the chosen weight; it integrates invariant functions over `H \ X`. -/
@[to_additive addOrbitMeasure]
noncomputable abbrev orbitMeasure : Measure X := μ.withDensity (chosenCutoff ν)

/-- Some measurable weight has mass one on every orbit. -/
@[to_additive HasAddCutoff]
abbrev HasCutoff (X : Type*) [MeasurableSpace X] [SMul H X] : Prop :=
  Fact (∃ β : X → ENNReal, IsCutoff (X := X) ν β)

/-- With a fundamental domain present, the chosen weight is the indicator of one. -/
@[to_additive chosenAddCutoff_eq_indicator]
lemma chosenCutoff_eq_indicator (h : ∃ D : Set X, IsTile ν D) :
    ∃ D : Set X, IsTile ν D ∧ chosenCutoff ν = D.indicator fun _ ↦ (1 : ENNReal) :=
  ⟨h.choose, h.choose_spec, dif_pos h⟩

/-- The chosen weight has mass one on every orbit. -/
@[to_additive isAddCutoff_chosenAddCutoff]
lemma isCutoff_chosenCutoff [h_cutoff : HasCutoff ν X] :
    IsCutoff ν (chosenCutoff ν : X → ENNReal) := by
  unfold chosenCutoff
  split_ifs with h
  · exact h.choose_spec.2
  · exact Classical.epsilon_spec h_cutoff.out

@[to_additive measurable_chosenAddCutoff]
lemma measurable_chosenCutoff [HasCutoff ν X] : Measurable (chosenCutoff ν : X → ENNReal) :=
  (isCutoff_chosenCutoff ν).1

@[to_additive lintegral_chosenAddCutoff_vadd]
lemma lintegral_chosenCutoff_smul [HasCutoff ν X] (x : X) :
    ∫⁻ h : H, chosenCutoff ν (h • x) ∂ν = 1 :=
  (isCutoff_chosenCutoff ν).2 x

/-- Shortcut instance: a subgroup acts on the group. -/
@[to_additive]
instance (priority := high) mulActionSubgroupSelf : MulAction N G := inferInstance

/-- Shortcut instance: the scalar multiplication of a subgroup on the group. -/
@[to_additive]
instance (priority := high) smulSubgroupSelf : SMul N G := inferInstance

/-- The measure on `G` that integrates over `N \ G`: `μ` restricted to a fundamental domain when
`N` is discrete. -/
@[to_additive]
noncomputable abbrev _root_.Subgroup.quotMeasure [MeasurableSpace G]
    (μ : Measure G := by volume_tac) : Measure G :=
  orbitMeasure (@count N _) μ

end New

end QuotientMeasureDefs

/-! ## Tilings by a fundamental domain of a countable group -/

section Tiling

open MeasureTheory Measure Set ENNReal Function

namespace New

variable {H X : Type*} [Group H] [MulAction H X] [MeasurableSpace H] [MeasurableSingletonClass H]
  [MeasurableSpace X]

/-- A measurable set met exactly once by every orbit is a fundamental domain. -/
@[to_additive isAddTile_of_existsUnique]
lemma isTile_of_existsUnique [MeasurableSMul₂ H X] {D : Set X} (hD : MeasurableSet D)
    (h_one : ∀ x : X, ∃! h : H, h • x ∈ D) : IsTile (count : Measure H) D := by
  refine ⟨hD, measurable_const.indicator hD, fun x ↦ ?_⟩
  obtain ⟨h₀, h_mem, h_uni⟩ := h_one x
  rw [lintegral_count, tsum_eq_single h₀ fun h hh ↦
    indicator_of_notMem (fun hm ↦ hh (h_uni h hm)) _, indicator_of_mem h_mem]

/-- Conversely every orbit meets a fundamental domain exactly once. -/
@[to_additive existsUnique_of_isAddTile]
lemma existsUnique_of_isTile {D : Set X} (hD : IsTile (count : Measure H) D) (x : X) :
    ∃! h : H, h • x ∈ D := by
  classical
  have h_sum : ∑' h : H, D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h • x) = 1 := by
    rw [← lintegral_count]
    exact hD.2.2 x
  obtain ⟨h₀, h_mem⟩ : ∃ h : H, h • x ∈ D := by
    by_contra! h_none
    simp [h_none] at h_sum
  refine ⟨h₀, h_mem, fun h₁ h_mem₁ ↦ ?_⟩
  by_contra h_ne
  have h_two := ENNReal.sum_le_tsum (f := fun h : H ↦ D.indicator (fun _ ↦ (1 : ℝ≥0∞)) (h • x))
    {h₁, h₀}
  rw [h_sum, Finset.sum_pair h_ne, indicator_of_mem h_mem, indicator_of_mem h_mem₁] at h_two
  norm_num at h_two

variable [Countable H] [MeasurableConstSMul H X] {μ : Measure X} [SMulInvariantMeasure H X μ]
  {D D' : Set X}

omit [MeasurableSpace H] [MeasurableSingletonClass H] [Countable H] [SMulInvariantMeasure H X μ] in
/-- The translates `{x | h⁻¹ • x ∈ D}` of a fundamental domain are disjoint and cover `X`. -/
@[to_additive addTiles_cover]
lemma tiles_cover (hD : MeasurableSet D) (h_one : ∀ x : X, ∃! h : H, h • x ∈ D) :
    (∀ h : H, MeasurableSet ((h⁻¹ • · : X → X) ⁻¹' D)) ∧
      Pairwise (Disjoint on fun h : H ↦ (h⁻¹ • · : X → X) ⁻¹' D) ∧
      ⋃ h : H, (h⁻¹ • · : X → X) ⁻¹' D = univ := by
  refine ⟨fun h ↦ measurable_const_smul h⁻¹ hD, fun a b hab ↦ ?_, ?_⟩
  · exact disjoint_left.2 fun x ha hb ↦ hab (inv_injective ((h_one x).unique ha hb))
  · refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    obtain ⟨h, hh, -⟩ := h_one x
    exact ⟨h⁻¹, by simpa using hh⟩

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- Cutting an integral into translated pieces: `∫_X f = ∑_h ∫_D f (h • x)`. -/
@[to_additive lintegral_eq_tsum_addTile]
lemma lintegral_eq_tsum_tile (hD : MeasurableSet D) (h_one : ∀ x : X, ∃! h : H, h • x ∈ D)
    (f : X → ℝ≥0∞) : ∫⁻ x, f x ∂μ = ∑' h : H, ∫⁻ x in D, f (h • x) ∂μ := by
  obtain ⟨h_meas, h_disj, h_cover⟩ := tiles_cover hD h_one
  rw [← setLIntegral_univ f, ← h_cover, lintegral_iUnion h_meas h_disj]
  refine tsum_congr fun h ↦ ?_
  have h_move := (measurePreserving_smul h⁻¹ μ).setLIntegral_comp_preimage_emb
    (measurableEmbedding_const_smul h⁻¹) (fun y ↦ f (h • y)) D
  simpa only [smul_inv_smul] using h_move

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- The same decomposition for an integrable vector-valued function. -/
@[to_additive integral_eq_tsum_addTile]
lemma integral_eq_tsum_tile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hD : MeasurableSet D) (h_one : ∀ x : X, ∃! h : H, h • x ∈ D) {f : X → E}
    (hf : Integrable f μ) : ∫ x, f x ∂μ = ∑' h : H, ∫ x in D, f (h • x) ∂μ := by
  obtain ⟨h_meas, h_disj, h_cover⟩ := tiles_cover hD h_one
  rw [← setIntegral_univ, ← h_cover, integral_iUnion h_meas h_disj hf.integrableOn]
  refine tsum_congr fun h ↦ ?_
  have h_move := (measurePreserving_smul h⁻¹ μ).setIntegral_preimage_emb
    (measurableEmbedding_const_smul h⁻¹) (fun y ↦ f (h • y)) D
  simpa only [smul_inv_smul] using h_move

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- A periodic function has the same integral over any two fundamental domains. -/
@[to_additive setLIntegral_addTile_eq]
lemma setLIntegral_tile_eq (hD : MeasurableSet D) (h_one : ∀ x : X, ∃! h : H, h • x ∈ D)
    (hD' : MeasurableSet D') (h_one' : ∀ x : X, ∃! h : H, h • x ∈ D') {F : X → ℝ≥0∞}
    (hF : Measurable F) (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ∫⁻ x in D, F x ∂μ = ∫⁻ x in D', F x ∂μ := by
  have h_meas (h : H) : Measurable fun x : X ↦ D.indicator F (h • x) :=
    (hF.indicator hD).comp (measurable_const_smul h)
  rw [← lintegral_indicator hD, lintegral_eq_tsum_tile hD' h_one',
    ← lintegral_tsum fun h ↦ (h_meas h).aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  obtain ⟨h₀, h_mem, h_uni⟩ := h_one x
  rw [tsum_eq_single h₀ fun h hh ↦ indicator_of_notMem (fun hm ↦ hh (h_uni h hm)) _,
    indicator_of_mem h_mem, h_inv]

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- The same independence for Bochner integrals. -/
@[to_additive setIntegral_addTile_eq]
lemma setIntegral_tile_eq (hD : MeasurableSet D) (h_one : ∀ x : X, ∃! h : H, h • x ∈ D)
    (hD' : MeasurableSet D') (h_one' : ∀ x : X, ∃! h : H, h • x ∈ D') {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → E} (hF : StronglyMeasurable F)
    (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) (h_int : IntegrableOn F D μ) :
    ∫ x in D, F x ∂μ = ∫ x in D', F x ∂μ := by
  have h_all : Integrable (D.indicator F) μ := h_int.integrable_indicator hD
  have h_meas (h : H) : StronglyMeasurable fun x : X ↦ D.indicator F (h • x) :=
    (hF.indicator hD).comp_measurable (measurable_const_smul h)
  have h_norm : ∑' h : H, ∫⁻ x in D', ‖D.indicator F (h • x)‖ₑ ∂μ ≠ ∞ := by
    rw [← lintegral_eq_tsum_tile hD' h_one' fun x ↦ ‖D.indicator F x‖ₑ]
    exact h_all.2.ne
  rw [← integral_indicator hD, integral_eq_tsum_tile hD' h_one' h_all,
    ← integral_tsum (fun h ↦ (h_meas h).aestronglyMeasurable) h_norm]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  obtain ⟨h₀, h_mem, h_uni⟩ := h_one x
  change ∑' h : H, D.indicator F (h • x) = F x
  rw [tsum_eq_single h₀ fun h hh ↦ indicator_of_notMem (fun hm ↦ hh (h_uni h hm)) _,
    indicator_of_mem h_mem, h_inv]

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- Invariant functions have the same distribution on any two fundamental domains. -/
@[to_additive identDistrib_restrict_addTile]
lemma identDistrib_restrict_tile (hD : MeasurableSet D) (h_one : ∀ x : X, ∃! h : H, h • x ∈ D)
    (hD' : MeasurableSet D') (h_one' : ∀ x : X, ∃! h : H, h • x ∈ D') {Y : Type*}
    [MeasurableSpace Y] {F : X → Y} (hF : Measurable F) (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    ProbabilityTheory.IdentDistrib F F (μ.restrict D) (μ.restrict D') := by
  refine ⟨hF.aemeasurable, hF.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hF hs, Measure.map_apply hF hs, ← lintegral_indicator_one (hF hs),
    ← lintegral_indicator_one (hF hs)]
  refine setLIntegral_tile_eq hD h_one hD' h_one' (measurable_one.indicator (hF hs)) fun h x ↦ ?_
  simp only [indicator, Pi.one_apply]
  split_ifs with h1 h2 h2 <;> simp_all

omit [MeasurableSpace H] [MeasurableSingletonClass H] in
/-- A fundamental domain of a nonzero invariant measure has positive volume. -/
@[to_additive measure_addTile_ne_zero]
lemma measure_tile_ne_zero [NeZero μ] (hD : MeasurableSet D)
    (h_one : ∀ x : X, ∃! h : H, h • x ∈ D) : μ D ≠ 0 := by
  intro h_zero
  have h_univ : μ univ = 0 := by
    rw [← lintegral_one, lintegral_eq_tsum_tile (H := H) hD h_one]
    simp [h_zero]
  exact NeZero.ne μ (measure_univ_eq_zero.1 h_univ)

end New

end Tiling

/-! ## Unfolding by Tonelli, for any measured group -/

section QuotientMeasure

open MeasureTheory Measure ProbabilityTheory

variable {H X W Y : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Y] [NormedAddCommGroup W] [NormedSpace ℝ W] [BorelSpace W]
  {F : X → Y} {f : X → W}

namespace New

to_additive_name_hint Quot AddQuot

/-- A second description of `μ` as a union of orbits, `(z, l) ↦ σ l • T z`, gives the same
distribution to every invariant function: that of `F ∘ T`. -/
@[to_additive identDistrib_addOrbitMeasure_of_unfold]
lemma identDistrib_orbitMeasure_of_unfold [SMul H X] [MeasurableSMul₂ H X] {ν : Measure H}
    {μ : Measure X} {Z L : Type*} [MeasurableSpace Z] [MeasurableSpace L] {ρ : Measure L}
    [SFinite ρ] [c : HasCutoff ν X] {σ : L → H} (hσ_pres : MeasurePreserving σ ρ ν) {T : Z → X}
    {m : Measure Z} [SFinite m]
    (h_unfold : MeasurePreserving (fun p : Z × L ↦ σ p.2 • T p.1) (m.prod ρ) μ) (hF : Measurable F)
    (hT : Measurable T) (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F (F ∘ T) (orbitMeasure ν μ) m := by
  have hβ := measurable_chosenCutoff (X := X) ν
  have hσ : Measurable σ := hσ_pres.measurable
  -- the weight still has mass one along the parametrised orbits
  have h_mass (z : Z) : ∫⁻ l, chosenCutoff ν (σ l • T z) ∂ρ = 1 :=
    (hσ_pres.lintegral_comp (f := fun h ↦ chosenCutoff ν (h • T z))
      (hβ.comp (by fun_prop))).trans (lintegral_chosenCutoff_smul ν (T z))
  refine ⟨hF.aemeasurable, (hF.comp hT).aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  obtain ⟨χ, hχ_def⟩ : ∃ χ : Y → ENNReal, χ = s.indicator 1 := ⟨_, rfl⟩
  have hχ : Measurable χ := hχ_def ▸ measurable_one.indicator hs
  have h_pair : Measurable fun x : X ↦ chosenCutoff ν x * χ (F x) := hβ.mul (hχ.comp hF)
  have h_side : ∫⁻ x, χ (F x) ∂orbitMeasure ν μ = ∫⁻ z, χ (F (T z)) ∂m := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hβ (show Measurable fun x ↦ χ (F x) by fun_prop)]
    change ∫⁻ x, chosenCutoff ν x * χ (F x) ∂μ = _
    rw [← h_unfold.lintegral_comp h_pair,
      lintegral_prod (fun p ↦ chosenCutoff ν (σ p.2 • T p.1) * χ (F (σ p.2 • T p.1)))
        (h_pair.comp h_unfold.measurable).aemeasurable]
    refine lintegral_congr fun z ↦ ?_
    simp only [h_inv]
    rw [lintegral_mul_const _ (show Measurable fun l ↦ chosenCutoff ν (σ l • T z) by fun_prop),
      h_mass, one_mul]
  rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs, ← hχ_def, lintegral_map hχ hF,
    lintegral_map hχ (hF.comp hT)]
  exact h_side

variable [Group H] [MulAction H X] [MeasurableInv H] [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] {β : X → ENNReal}

@[to_additive]
instance {S : Subgroup H} : MeasurableSMul₂ S X :=
  ⟨by exact (measurable_subtype_coe.comp measurable_fst).smul measurable_snd⟩

/-- The substitution `y = h • x` under a double integral:
`∫∫ β x f (h • x) = ∫ (∫ β (h⁻¹ • y) dν h) f y dμ y`. -/
@[to_additive lintegral_addCutoff_unfold]
lemma lintegral_cutoff_unfold (hβ : Measurable β) {f : X → ENNReal} (hf : Measurable f) :
    ∫⁻ h : H, ∫⁻ x, β x * f (h • x) ∂μ ∂ν = ∫⁻ y, (∫⁻ h : H, β (h⁻¹ • y) ∂ν) * f y ∂μ := by
  have h_sub (h : H) : ∫⁻ x, β x * f (h • x) ∂μ = ∫⁻ y, β (h⁻¹ • y) * f y ∂μ := by
    have h_move := (measurePreserving_smul h⁻¹ μ).lintegral_comp
      (show Measurable fun x ↦ β x * f (h • x) by fun_prop)
    simpa only [smul_inv_smul] using h_move.symm
  simp only [h_sub]
  rw [lintegral_lintegral_swap (by fun_prop)]
  exact lintegral_congr fun y ↦
    lintegral_mul_const _ (show Measurable fun h : H ↦ β (h⁻¹ • y) by fun_prop)

/-- The map `(x, h) ↦ h • x` carries `(β μ) × ν` to `μ` with density `∫ β (h • y) dν⁻¹ h`. -/
@[to_additive]
lemma measurePreserving_smul_prod (hβ : Measurable β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν)
      (μ.withDensity fun x : X ↦ ∫⁻ h : H, β (h • x) ∂ν.inv) := by
  have h_act : Measurable fun p : X × H ↦ p.2 • p.1 := by fun_prop
  have h_inv_int (y : X) : ∫⁻ h : H, β (h • y) ∂ν.inv = ∫⁻ h : H, β (h⁻¹ • y) ∂ν :=
    lintegral_map (show Measurable fun h : H ↦ β (h • y) by fun_prop) measurable_inv
  refine ⟨h_act, Measure.ext_of_lintegral _ fun f hf ↦ ?_⟩
  simp only [h_inv_int]
  rw [lintegral_map hf h_act,
    lintegral_prod_symm (μ := μ.withDensity β) (ν := ν) (fun p : X × H ↦ f (p.2 • p.1))
      (hf.comp h_act).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _
      (show Measurable fun y : X ↦ ∫⁻ h : H, β (h⁻¹ • y) ∂ν by
        exact Measurable.lintegral_prod_right' (f := fun p : X × H ↦ β (p.2⁻¹ • p.1))
          (by fun_prop)) hf]
  refine Eq.trans ?_ (lintegral_cutoff_unfold hβ hf)
  exact lintegral_congr fun h ↦ lintegral_withDensity_eq_lintegral_mul _ hβ (by fun_prop)

/-- Unfolding with a weight of mass one: `(x, h) ↦ h • x` carries `(β μ) × ν` to `μ`. -/
@[to_additive]
lemma IsCutoff.measurePreserving [IsInvInvariant ν] (hβ : IsCutoff ν β) :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((μ.withDensity β).prod ν) μ := by
  have h_density : (fun x : X ↦ ∫⁻ h : H, β (h • x) ∂ν.inv) = 1 := by
    funext x
    rw [Measure.inv_eq_self ν]
    exact hβ.2 x
  have h := measurePreserving_smul_prod (ν := ν) (μ := μ) hβ.1
  rwa [h_density, withDensity_one] at h

/-- Independence of the weight: invariant functions have the same distribution under `β μ` for
every `β` of mass one on each orbit. -/
lemma identDistrib_orbitMeasure [IsInvInvariant ν] (hβ : IsCutoff ν β) (hF : Measurable F)
    (h_inv : ∀ (h : H) (x : X), F (h • x) = F x) :
    IdentDistrib F F (orbitMeasure ν μ) (μ.withDensity β) :=
  identDistrib_orbitMeasure_of_unfold (c := ⟨β, hβ⟩) (.id ν) hβ.measurePreserving hF measurable_id
    h_inv

/-- A weight of mass one on each orbit is finite almost everywhere. -/
lemma IsCutoff.ae_cutoff_lt_top [IsInvInvariant ν] (hβ : IsCutoff ν β) :
    ∀ᵐ x : X ∂μ, β x < ⊤ := by
  -- the set where `β = ∞` is met by each orbit in a `ν`-null set, so Tonelli makes it null
  set B : Set X := {x | β x = ⊤} with hB
  have hB_meas : MeasurableSet B := hβ.1 (measurableSet_singleton ⊤)
  have h_orbit (x : X) : ν {h : H | h • x ∈ B} = 0 := by
    have h_meas : Measurable fun h : H ↦ β (h • x) := hβ.1.comp (by fun_prop)
    have h_ae := ae_lt_top (μ := ν) h_meas (by simp [hβ.2 x])
    simpa [hB, ae_iff] using h_ae
  have h_pres := hβ.measurePreserving (ν := ν) (μ := μ)
  have h_null : μ B = 0 := by
    rw [← h_pres.measure_preimage hB_meas.nullMeasurableSet,
      Measure.prod_apply (h_pres.measurable hB_meas)]
    exact lintegral_eq_zero_of_ae_eq_zero (.of_forall h_orbit)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h_null] with x hx
  exact lt_top_iff_ne_top.2 hx

/-- The integral of an invariant function over the quotient is `∫ β f dμ` for any weight `β`. -/
lemma IsCutoff.integral_orbitMeasure [IsInvInvariant ν] (hβ : IsCutoff ν β)
    (h_inv : ∀ (h : H) (y : X), f (h • y) = f y) (hf : Measurable f := by fun_prop) :
    ∫ y : X, f y ∂orbitMeasure ν μ = ∫ y : X, (β y).toReal • f y ∂μ :=
  (identDistrib_orbitMeasure hβ hf h_inv).integral_eq.trans
    (integral_withDensity_eq_integral_toReal_smul hβ.1 hβ.ae_cutoff_lt_top _)

/-- Weil's formula: `(x, h) ↦ h • x` carries (quotient measure) `× ν` to `μ`. -/
@[to_additive measurePreserving_addOrbitMeasure]
lemma measurePreserving_orbitMeasure [IsInvInvariant ν] [c : HasCutoff ν X] :
    MeasurePreserving (fun p : X × H ↦ p.2 • p.1) ((orbitMeasure ν μ).prod ν) μ :=
  (isCutoff_chosenCutoff ν).measurePreserving

/-- Unfolding for nonnegative functions: `∫_{H\X} ∫_H f (h • x) = ∫_X f`. -/
@[to_additive lintegral_addOrbitMeasure_lintegral]
lemma lintegral_orbitMeasure_lintegral [IsInvInvariant ν] [c : HasCutoff ν X] {f : X → ENNReal}
    (hf : Measurable f) :
    ∫⁻ x : X, ∫⁻ h : H, f (h • x) ∂ν ∂orbitMeasure ν μ = ∫⁻ x : X, f x ∂μ := by
  have h_pres := measurePreserving_orbitMeasure (ν := ν) (μ := μ)
  rw [← h_pres.lintegral_comp hf,
    lintegral_prod (fun p : X × H ↦ f (p.2 • p.1)) (hf.comp h_pres.measurable).aemeasurable]

/-- An invariant property holding almost everywhere on the quotient holds on a dense set. -/
lemma dense_of_ae_orbitMeasure [IsInvInvariant ν] [c : HasCutoff ν X] [TopologicalSpace X]
    [BorelSpace X] [μ.IsOpenPosMeasure]
    {p : X → Prop} (h_stable : ∀ (h : H) (x : X), p x → p (h • x))
    (h_ae : ∀ᵐ x : X ∂orbitMeasure ν μ, p x) :
    Dense {x : X | p x} := by
  refine dense_iff_inter_open.2 fun U hU h_ne ↦ ?_
  by_contra h_empty
  -- no orbit through a good point enters `U`, so unfolding gives `U` volume zero
  have h_out (x : X) (hx : p x) (h : H) : h • x ∉ U := fun h_mem ↦
    h_empty ⟨h • x, h_mem, h_stable h x hx⟩
  have h_null : μ U = 0 := by
    rw [← lintegral_indicator_one hU.measurableSet, ← lintegral_orbitMeasure_lintegral (ν := ν)
      (measurable_one.indicator hU.measurableSet)]
    refine lintegral_eq_zero_of_ae_eq_zero (h_ae.mono fun x hx ↦ ?_)
    simp [Set.indicator_of_notMem (h_out x hx _)]
  exact (hU.measure_pos μ h_ne).ne' h_null

end New

end QuotientMeasure

/-! ## Existence of weights and fundamental domains; sums over a discrete subgroup -/

section CutoffExistence

open MeasureTheory Measure Set ENNReal Topology

namespace New

variable {I H X G : Type*} [MeasurableSpace I] [MeasurableSpace H] [Countable I] [Group G]
  [MeasurableSingletonClass I] [MeasurableSingletonClass H] [MeasurableSpace X] [TopologicalSpace G]

/-- Relabelling the points does not change counting. -/
lemma measurePreserving_count (e : I ≃ H) : MeasurePreserving e count count := by
  have : Countable H := e.symm.injective.countable
  refine ⟨.of_discrete, Measure.ext_of_singleton fun h ↦ ?_⟩
  have h_pre : e ⁻¹' {h} = {e.symm h} := by
    ext i
    simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply .of_discrete (measurableSet_singleton h), h_pre, count_singleton,
    count_singleton]

/-- Integration against counting measure is summation. -/
lemma integral_count_eq_tsum (f : I → ℂ) : ∫ x : I, f x ∂count = ∑' x : I, f x := by
  by_cases h : Summable fun x ↦ ‖f x‖
  · rw [integral_countable (integrable_count_iff.2 h)]
    simp [measureReal_def]
  · rw [integral_undef (mt integrable_count_iff.1 h),
      tsum_eq_zero_of_not_summable (mt Summable.norm h)]

/-- Weights of total mass one reproduce a constant. -/
lemma tsum_toReal_smul_of_tsum_eq_one {I : Type*} {f : I → ℝ≥0∞} (h : ∑' x : I, f x = 1) (z : ℂ) :
    ∑' x : I, (f x).toReal • z = z := by
  have h_top : ∑' x : I, f x ≠ ∞ := by simp [h]
  rw [(ENNReal.summable_toReal h_top).tsum_smul_const,
    ← ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top h_top), h, toReal_one, one_smul]

variable (Γ N : Subgroup G) [DiscreteTopology Γ] [Group H] [MulAction H X] [MeasurableMul H]
  [MeasurableSMul₂ H X]
  {ν : Measure H} [SFinite (α := H) ν] [IsMulRightInvariant ν] [TopologicalSpace H]

open scoped Classical in
/-- A proper action has a weight of mass one on each orbit: normalise a positive integrable series
of indicators of compact sets. -/
@[to_additive hasAddCutoff_of_proper]
instance hasCutoff_of_proper [TopologicalSpace X] [c : SigmaCompactSpace X] [T2Space X]
    [OpensMeasurableSpace X] [ProperSMul H X] [IsFiniteMeasureOnCompacts ν] [NeZero ν] :
    HasCutoff ν X := by
  obtain ⟨K, hK, h_cover⟩ : ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ ⋃ n, K n = univ :=
    c.isSigmaCompact_univ
  -- `t n x` is the time the orbit of `x` spends in `K n`
  let t (n : ℕ) (x : X) : ℝ≥0∞ := ν {h : H | h • x ∈ K n}
  have h_fin (n : ℕ) (x : X) : t n x ≠ ∞ := by
    have h_compact : IsCompact {h : H | h • x ∈ K n} := by
      simpa using ProperSMul.isCompact_setOfPred_inter_nonempty (G := H)
        (isCompact_singleton (x := x)) (hK n)
    exact h_compact.measure_ne_top
  have h_inv (n : ℕ) (x : X) (g : H) : t n (g • x) = t n x := by
    simpa [mul_smul] using measure_preimage_mul_right ν g {h | h • x ∈ K n}
  have h_meas (n : ℕ) : Measurable (t n) :=
    measurable_measure_prodMk_right (measurable_smul (hK n).measurableSet)
  let w (n : ℕ) : X → ℝ≥0∞ := (K n).indicator fun x ↦ 2⁻¹ ^ n * (1 + t n x)⁻¹
  have hw (n : ℕ) : Measurable (w n) :=
    ((measurable_const.add (h_meas n)).inv.const_mul _).indicator (hK n).measurableSet
  let V (x : X) : ℝ≥0∞ := ∑' n : ℕ, w n x
  have hV : Measurable V := Measurable.ennreal_tsum hw
  have h_act (x : X) : Measurable fun h : H ↦ h • x :=
    measurable_smul.comp (measurable_id.prodMk measurable_const)
  have h_orbit (n : ℕ) (x : X) :
      ∫⁻ h : H, w n (h • x) ∂ν = 2⁻¹ ^ n * (1 + t n x)⁻¹ * t n x := by
    have h_ind : (fun h : H ↦ w n (h • x)) =
        {h : H | h • x ∈ K n}.indicator fun _ ↦ 2⁻¹ ^ n * (1 + t n x)⁻¹ := by
      funext h
      simp [w, indicator, h_inv]
    rw [h_ind, lintegral_indicator_const (show MeasurableSet {h : H | h • x ∈ K n} from
      h_act x (hK n).measurableSet)]
  let M (x : X) : ℝ≥0∞ := ∫⁻ h : H, V (h • x) ∂ν
  have hM_tsum (x : X) : M x = ∑' n : ℕ, 2⁻¹ ^ n * (1 + t n x)⁻¹ * t n x := by
    simp only [M, V]
    rw [lintegral_tsum (f := fun n h ↦ w n (h • x)) fun n ↦ ((hw n).comp (h_act x)).aemeasurable]
    exact tsum_congr fun n ↦ h_orbit n x
  have hM_top (x : X) : M x ≠ ∞ := by
    have h_le (n : ℕ) : 2⁻¹ ^ n * (1 + t n x)⁻¹ * t n x ≤ 2⁻¹ ^ n := by
      rw [mul_assoc]
      refine mul_le_of_le_one_right' (le_trans ?_ (ENNReal.inv_mul_le_one (1 + t n x)))
      exact mul_le_mul' le_rfl le_add_self
    rw [hM_tsum]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h_le)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    exact ENNReal.ofNat_ne_top
  have hM_zero (x : X) : M x ≠ 0 := by
    obtain ⟨n, hn⟩ : ∃ n : ℕ, t n x ≠ 0 := by
      by_contra! h_null
      have h_union : ⋃ n : ℕ, {h : H | h • x ∈ K n} = univ := by
        refine eq_univ_of_forall fun h ↦ mem_iUnion.2 ?_
        obtain ⟨n, hn⟩ := mem_iUnion.1 (show h • x ∈ ⋃ n, K n by rw [h_cover]; exact mem_univ _)
        exact ⟨n, hn⟩
      have h_zero : ν univ = 0 := h_union ▸ measure_iUnion_null h_null
      exact NeZero.ne ν (measure_univ_eq_zero.1 h_zero)
    rw [hM_tsum]
    intro h_sum
    have h_term := ENNReal.tsum_eq_zero.1 h_sum n
    simp [hn, h_fin] at h_term
  have hM_inv (x : X) (g : H) : M (g • x) = M x := by
    simp only [M, ← mul_smul]
    exact lintegral_mul_right_eq_self (fun h : H ↦ V (h • x)) g
  have hM : Measurable M :=
    Measurable.lintegral_prod_right' (f := fun p : X × H ↦ V (p.2 • p.1))
      (hV.comp (measurable_smul.comp measurable_swap))
  refine ⟨fun x ↦ V x * (M x)⁻¹, hV.mul hM.inv, fun x ↦ ?_⟩
  simp only [hM_inv]
  rw [lintegral_mul_const _ (show Measurable fun h : H ↦ V (h • x) from hV.comp (h_act x))]
  exact ENNReal.mul_inv_cancel (hM_zero x) (hM_top x)

/-- On a discrete group, counting measure is a Haar measure. -/
@[to_additive /-- On a discrete additive group, counting measure is a Haar measure. -/]
instance [DiscreteTopology H] : IsHaarMeasure (count (α := H)) where
  lt_top_of_isCompact _ hK := count_apply_lt_top.2 hK.finite_of_discrete
  map_mul_left_eq_self := map_mul_left_eq_self count
  open_pos _ _ hU := count_ne_zero hU

/-- The bijection `(G ⧸ N) × N ≃ G`, `(q, u) ↦ u r⁻¹` with `r = q.out`: the elements `r⁻¹`
represent the right cosets of `N`. -/
noncomputable abbrev cosetProdEquiv : (G ⧸ N) × N ≃ G where
  toFun := fun (q, u) ↦ u * q.out⁻¹
  invFun γ :=
    (↑γ⁻¹, ⟨γ⁻¹⁻¹ * (↑γ⁻¹ : G ⧸ N).out, QuotientGroup.eq.1 (↑γ⁻¹ : G ⧸ N).out_eq.symm⟩)
  left_inv x := by aesop
  right_inv x := by aesop

omit [TopologicalSpace G] in
lemma cosetProdEquiv_apply (q : G ⧸ N) (u : N) :
    cosetProdEquiv N (q, u) = (u : G) * q.out⁻¹ := rfl

omit [TopologicalSpace G] in
lemma cosetProdEquiv_symm_apply_fst (γ : G) :
    ((cosetProdEquiv N).symm γ).1 = ((γ⁻¹ : G) : G ⧸ N) := rfl

omit [TopologicalSpace G] in
lemma cosetProdEquiv_symm_apply_snd (γ : G) :
    (((cosetProdEquiv N).symm γ).2 : G) = γ * ((γ⁻¹ : G) : G ⧸ N).out := by
  simp [cosetProdEquiv]

instance : DiscreteTopology (Γ.subgroupOf N) :=
  have h_cont : Continuous (Subtype.val : N → G) := continuous_subtype_val
  .preimage_of_continuous_injective Γ.carrier h_cont Subtype.val_injective

instance : DiscreteTopology ↥(Γ ⊓ N) :=
  .of_subset (s := (Γ : Set G)) (inferInstanceAs (DiscreteTopology Γ)) (by simp)

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {S X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  [SetLike S X] {N : S} {μ : Measure G} [IsHaarMeasure μ]

@[to_additive]
instance : Countable Γ := countable_of_Lindelof_of_discrete

instance : SecondCountableTopology N := TopologicalSpace.Subtype.secondCountableTopology _

/-- A closed subset of a locally compact space is locally compact. -/
instance locallyCompactSpace_of_isClosed [hN : IsClosed (X := X) N] : LocallyCompactSpace N :=
  hN.locallyCompactSpace

/-- A discrete subgroup has a Borel fundamental domain: take small patches `V xₙ` around a dense
sequence, and from each patch the points whose orbit has not been met before. -/
@[to_additive exists_addTile]
lemma exists_tile : ∃ D : Set G, MeasurableSet D ∧ ∀ g : G, ∃! γ : Γ, γ • g ∈ D := by
  classical
  obtain ⟨V, hV_open, hV_one, hV⟩ : ∃ V : Set G, IsOpen V ∧ (1 : G) ∈ V ∧
      ∀ v ∈ V, ∀ w ∈ V, v * w⁻¹ ∈ Γ → v = w := by
    obtain ⟨U, hU, h_trace⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set Γ))
    have hU_one : (1 : G) ∈ U := by
      have h : (1 : Γ) ∈ (Subtype.val ⁻¹' U : Set Γ) := h_trace ▸ rfl
      simpa using h
    have h_nhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' U ∈ 𝓝 ((1, 1) : G × G) :=
      (continuous_fst.mul continuous_snd.inv).continuousAt.preimage_mem_nhds
        (hU.mem_nhds (by simpa using hU_one))
    obtain ⟨V, hV_open, hV_one, h_sub⟩ := exists_nhds_square h_nhds
    refine ⟨V, hV_open, hV_one, fun v hv w hw h_mem ↦ ?_⟩
    have h : (⟨v * w⁻¹, h_mem⟩ : Γ) ∈ (Subtype.val ⁻¹' U : Set Γ) := h_sub (mk_mem_prod hv hw)
    rw [h_trace] at h
    exact mul_inv_eq_one.1 (congrArg Subtype.val h)
  let x := TopologicalSpace.denseSeq G
  let E (n : ℕ) : Set G := (fun g ↦ g * (x n)⁻¹) ⁻¹' V
  let O (n : ℕ) : Set G := ⋃ γ : Γ, (fun g ↦ γ • g) ⁻¹' E n
  have hE (n : ℕ) : MeasurableSet (E n) :=
    (hV_open.preimage (continuous_id.mul continuous_const)).measurableSet
  have hO (n : ℕ) : MeasurableSet (O n) :=
    MeasurableSet.iUnion fun γ ↦ measurable_const_smul γ (hE n)
  have h_cover (g : G) : ∃ n, g ∈ E n := by
    have h_open : IsOpen {y : G | g * y⁻¹ ∈ V} :=
      hV_open.preimage (continuous_const.mul continuous_inv)
    exact (TopologicalSpace.denseRange_denseSeq G).exists_mem_open h_open ⟨g, by simpa using hV_one⟩
  refine ⟨⋃ n, E n ∩ ⋂ m < n, (O m)ᶜ, MeasurableSet.iUnion fun n ↦ (hE n).inter
    (MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦ (hO m).compl), fun g ↦ ?_⟩
  have h_meet : ∃ n, g ∈ O n := by
    obtain ⟨n, hn⟩ := h_cover g
    exact ⟨n, mem_iUnion.2 ⟨1, by simpa using hn⟩⟩
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (Nat.find_spec h_meet)
  have h_first (δ : Γ) (m : ℕ) (hm : δ • g ∈ E m) : Nat.find h_meet ≤ m :=
    Nat.find_min' h_meet (mem_iUnion.2 ⟨δ, hm⟩)
  refine ⟨γ, mem_iUnion.2 ⟨Nat.find h_meet, hγ, mem_iInter₂.2 fun m hm h_old ↦ ?_⟩,
    fun γ' hγ' ↦ ?_⟩
  · obtain ⟨δ, hδ⟩ := mem_iUnion.1 h_old
    have h := h_first (δ * γ) m (by simpa [mul_smul] using hδ)
    omega
  · obtain ⟨n, hn, h_new⟩ := mem_iUnion.1 hγ'
    have h_le := h_first γ' n hn
    have h_eq : n = Nat.find h_meet := by
      refine le_antisymm (not_lt.1 fun h_lt ↦ ?_) h_le
      refine mem_iInter₂.1 h_new _ h_lt (mem_iUnion.2 ⟨γ * γ'⁻¹, ?_⟩)
      simpa [mul_smul] using hγ
    subst h_eq
    have h_diff : (γ' • g * (x (Nat.find h_meet))⁻¹) * (γ • g * (x (Nat.find h_meet))⁻¹)⁻¹
        = (γ' : G) * (γ : G)⁻¹ := by
      simp [Subgroup.smul_def, mul_assoc]
    have h_same := hV _ hn _ hγ (h_diff ▸ mul_mem γ'.2 (inv_mem γ.2))
    exact Subtype.ext (mul_right_cancel (mul_right_cancel h_same))

/-- A discrete subgroup, with counting measure, has a weight of mass one on each orbit. -/
@[to_additive addCutoff]
instance hasCutoff_count : HasCutoff (count (α := Γ)) G := by
  obtain ⟨D, hD, h_one⟩ := exists_tile Γ
  exact ⟨⟨_, (isTile_of_existsUnique hD h_one).2⟩⟩

/-- The model: for discrete `Γ`, integrating over `Γ \ G` is integrating over a fundamental
domain. -/
@[to_additive exists_addQuotMeasure_eq_restrict]
lemma exists_quotMeasure_eq_restrict (μ : Measure G) : ∃ D : Set G, MeasurableSet D ∧
    (∀ g : G, ∃! γ : Γ, γ • g ∈ D) ∧ Γ.quotMeasure μ = μ.restrict D := by
  obtain ⟨D₀, hD₀, h_one₀⟩ := exists_tile Γ
  obtain ⟨D, hD, h_eq⟩ := chosenCutoff_eq_indicator (count : Measure Γ)
    ⟨D₀, isTile_of_existsUnique hD₀ h_one₀⟩
  refine ⟨D, hD.1, existsUnique_of_isTile hD, ?_⟩
  change μ.withDensity (chosenCutoff (count : Measure Γ)) = μ.restrict D
  rw [h_eq]
  exact withDensity_indicator_one hD.1

/-- For the trivial subgroup the quotient measure is `μ`. -/
lemma quotMeasure_bot : Subgroup.quotMeasure ⊥ μ = μ := by
  have h_one (β : G → ℝ≥0∞) (hβ : IsCutoff (count : Measure (⊥ : Subgroup G)) β) : β = 1 := by
    funext g
    have h := hβ.2 g
    rwa [lintegral_count, tsum_eq_single 1 fun b hb ↦ absurd (Subsingleton.elim b 1) hb,
      one_smul] at h
  change μ.withDensity (chosenCutoff (count : Measure (⊥ : Subgroup G))) = μ
  rw [h_one _ (isCutoff_chosenCutoff _), withDensity_one]

/-- The periodised sum of an integrable function is integrable on the quotient. -/
lemma integrable_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) := by
  have h_pres := measurePreserving_orbitMeasure (ν := (count : Measure Γ)) (μ := μ)
  have h_pair := (h_pres.integrable_comp_of_integrable hf).integral_prod_left
  simpa only [Function.comp_def, integral_count_eq_tsum, Subgroup.smul_def, smul_eq_mul]
    using h_pair

/-- Unfolding a sum: `∫_{Γ\G} ∑_γ f (γ g) = ∫_G f`, by cutting `G` into translates of `D`. -/
lemma integral_quotMeasure_tsum_eq {f : G → ℂ} (hf : Integrable f μ) :
    ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ := by
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict Γ μ
  have h_norm : ∑' γ : Γ, ∫⁻ g in D, ‖f (γ • g)‖ₑ ∂μ ≠ ∞ := by
    rw [← lintegral_eq_tsum_tile hD h_one fun g ↦ ‖f g‖ₑ]
    exact hf.2.ne
  have h_meas (γ : Γ) : AEStronglyMeasurable (fun g ↦ f (γ • g)) (μ.restrict D) :=
    (hf.1.comp_measurePreserving (measurePreserving_smul γ μ)).restrict
  rw [h_eq, integral_eq_tsum_tile hD h_one hf, ← integral_tsum h_meas h_norm]
  rfl

/-- Weil's formula for a discrete subgroup. -/
lemma integral_quotMeasure_tsum {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g : G ↦ ∑' γ : Γ, f (γ * g)) (Γ.quotMeasure μ) ∧
      ∫ g : G, ∑' γ : Γ, f (γ * g) ∂Γ.quotMeasure μ = ∫ g : G, f g ∂μ :=
  ⟨integrable_quotMeasure_tsum Γ hf, integral_quotMeasure_tsum_eq Γ hf⟩

end New

end CutoffExistence

/-! ## Changes of variables between quotients -/

section QuotientTransport

open MeasureTheory ProbabilityTheory New

variable {H X H' Y Z : Type*} [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace H']
  [MeasurableSpace Y] [MeasurableSpace Z] [Group H] [MulAction H X] [MeasurableInv H]
  [MeasurableSMul₂ H X] {ν : Measure H} [SFinite (α := H) ν] [ν.IsInvInvariant]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ] [HasCutoff ν X]

/-- Change of variables: if `T (h • x) = σ h • T x` with `σ`, `T` measure preserving, then `F ∘ T`
on `H \ X` is distributed as `F` on `H' \ Y`. -/
@[to_additive identDistrib_addOrbitMeasure_comp]
lemma New.identDistrib_orbitMeasure_comp [SMul H' Y] [MeasurableSMul₂ H' Y] {ν' : Measure H'}
    {μ' : Measure Y} [HasCutoff ν' Y] {σ : H → H'} (hσ : MeasurePreserving σ ν ν') {T : X → Y}
    (hT : MeasurePreserving T μ μ') (h_equiv : ∀ (a : H) (x : X), T (a • x) = (σ a : H') • T x)
    {F : Y → Z} (hF_inv : ∀ (a : H') (y : Y), F (a • y) = F y) (hF : Measurable F := by fun_prop) :
    IdentDistrib (fun x : X ↦ F (T x)) F (orbitMeasure ν μ) (orbitMeasure ν' μ') := by
  have h_meas : Measurable fun p : X × H ↦ σ p.2 • T p.1 :=
    measurable_smul.comp
      ((hσ.measurable.comp measurable_snd).prodMk (hT.measurable.comp measurable_fst))
  have h_unfold : MeasurePreserving (fun p : X × H ↦ σ p.2 • T p.1)
      ((orbitMeasure ν μ).prod ν) μ' :=
    (hT.comp (measurePreserving_orbitMeasure (ν := ν) (μ := μ))).congr h_meas
      (.of_forall fun p ↦ h_equiv p.2 p.1)
  exact (identDistrib_orbitMeasure_of_unfold hσ h_unfold hF hT.measurable hF_inv).symm

/-- Right translation on the group does not change distributions on the quotient. -/
lemma New.identDistrib_orbitMeasure_mul_right [Group X] [MeasurableMul₂ X] [IsScalarTower H X X]
    [μ.IsMulRightInvariant] (g : X) {F : X → Z} (hF_inv : ∀ (h : H) (y : X), F (h • y) = (F y : Z))
    (hF : Measurable F := by fun_prop) :
    IdentDistrib (fun x : X ↦ F (x * g)) F (orbitMeasure ν μ) (orbitMeasure ν μ) :=
  identDistrib_orbitMeasure_comp (.id _) (measurePreserving_mul_right μ g)
    (fun h x ↦ smul_mul_assoc h x g) hF_inv hF

end QuotientTransport

/-! ## Finite covolume and unimodularity -/

section Unimodular

open MeasureTheory Set Measure ENNReal

namespace New

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [IsHaarMeasure μ]
  {Γ : Subgroup G} [DiscreteTopology Γ]

@[to_additive ne_addQuot]
instance : NeZero (Γ.quotMeasure μ) := by
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict Γ μ
  exact ⟨fun h_zero ↦ measure_tile_ne_zero (μ := μ) hD h_one
    (restrict_eq_zero.1 (h_eq ▸ h_zero))⟩

/-- A lattice forces unimodularity: `D g` is again a fundamental domain, so it has the volume of
`D`, while right translation scales volumes by the modular character. -/
lemma isMulRightInvariant_of_finite_covolume (_h_finite : IsFiniteMeasure (Γ.quotMeasure μ)) :
    IsMulRightInvariant μ := by
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict Γ μ
  have h_fin : μ D ≠ ∞ := by
    have h := measure_ne_top (Γ.quotMeasure μ) univ
    rwa [h_eq, restrict_apply_univ] at h
  refine ⟨fun g ↦ ?_⟩
  have h_mod : μ.map (· * g) = modularCharacterFun g • μ :=
    map_right_mul_eq_modularCharacterFun_smul μ g
  have h_one_g (x : G) : ∃! γ : Γ, γ • x ∈ (· * g) ⁻¹' D := by
    simpa [Subgroup.smul_def, mul_assoc] using h_one (x * g)
  have h_dom : μ ((· * g) ⁻¹' D) = μ D := by
    have h := setLIntegral_tile_eq (μ := μ) (measurable_mul_const g hD) h_one_g hD h_one
      (F := fun _ ↦ 1) measurable_const (fun _ _ ↦ rfl)
    simpa only [setLIntegral_one] using h
  have h_scale : (modularCharacterFun g : ℝ≥0∞) * μ D = μ D := by
    have h := Measure.map_apply (μ := μ) (measurable_mul_const g) hD
    rwa [h_mod, h_dom, Measure.coe_nnreal_smul_apply] at h
  have h_char : (modularCharacterFun g : ℝ≥0∞) = 1 :=
    (ENNReal.mul_eq_right (measure_tile_ne_zero hD h_one) h_fin).1 h_scale
  rw [h_mod, ENNReal.coe_eq_one.1 h_char, one_smul]

instance [CompactSpace G] : IsMulRightInvariant μ := by
  apply isMulRightInvariant_of_finite_covolume (Γ := ⊥)
  rw [quotMeasure_bot]
  infer_instance

instance [IsMulRightInvariant μ] : IsInvInvariant μ := by
  -- `x ↦ x⁻¹` sends `μ` to another left Haar measure `c μ`; applying it twice gives `c² = 1`
  have h_scalar := isMulLeftInvariant_eq_smul μ.inv μ
  set c := haarScalarFactor μ.inv μ
  have h_sq : (c * c) • μ = μ := by
    have h_twice : μ.inv.inv = (c • μ).inv := by rw [← h_scalar]
    have h_smul : (c • μ).inv = c • μ.inv := by
      rw [Measure.inv, Measure.inv, Measure.map_smul]
      exact measurable_inv.aemeasurable
    rw [Measure.inv_inv, h_smul, h_scalar, smul_smul] at h_twice
    exact h_twice.symm
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  have h_val : ((c * c : NNReal) : ℝ≥0∞) * μ K = μ K := by
    rw [← Measure.coe_nnreal_smul_apply, h_sq]
  have h_cc : c * c = 1 := ENNReal.coe_eq_one.1
    ((ENNReal.mul_eq_right (measure_pos_of_nonempty_interior μ K.interior_nonempty).ne'
      K.isCompact.measure_ne_top).1 h_val)
  have h_c : c = 1 := (pow_eq_one_iff.1 (by rw [sq]; exact h_cc)).resolve_right two_ne_zero
  exact ⟨by rw [h_scalar, h_c, one_smul]⟩

variable (μ)

/-- A cocompact discrete subgroup has finite covolume: `vol D ≤ vol C`, as every orbit meets `C`. -/
@[to_additive isFiniteMeasure_addOrbitMeasure]
lemma isFiniteMeasure_quotMeasure_of_cocompact :
    Γ.IsCocompact → IsFiniteMeasure (Γ.quotMeasure μ) := by
  rintro ⟨C, hC, h_meets⟩
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict Γ μ
  have h_meas (γ : Γ) : Measurable fun x : G ↦ C.indicator (1 : G → ℝ≥0∞) (γ • x) :=
    (measurable_one.indicator hC.measurableSet).comp (measurable_const_smul γ)
  have h_le : μ D ≤ μ C := by
    calc μ D = ∫⁻ _ in D, 1 ∂μ := (setLIntegral_one D).symm
      _ ≤ ∫⁻ x in D, ∑' γ : Γ, C.indicator (1 : G → ℝ≥0∞) (γ • x) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        obtain ⟨γ, hγ, h_mem⟩ := h_meets x
        refine le_trans ?_ (ENNReal.le_tsum ⟨γ, hγ⟩)
        simp [Subgroup.smul_def, h_mem]
      _ = ∑' γ : Γ, ∫⁻ x in D, C.indicator (1 : G → ℝ≥0∞) (γ • x) ∂μ :=
        lintegral_tsum fun γ ↦ (h_meas γ).aemeasurable
      _ = ∫⁻ x, C.indicator (1 : G → ℝ≥0∞) x ∂μ :=
        (lintegral_eq_tsum_tile hD h_one (C.indicator (1 : G → ℝ≥0∞))).symm
      _ = μ C := lintegral_indicator_one hC.measurableSet
  rw [h_eq]
  exact ⟨by rw [restrict_apply_univ]; exact h_le.trans_lt hC.measure_lt_top⟩

omit [T2Space G] in
/-- For unimodular `G`, an s-finite right invariant measure is a multiple of Haar measure, by
Tonelli applied twice. -/
lemma exists_eq_smul_haar [μ.IsMulRightInvariant] {ν : Measure G} [SFinite ν]
    (_hν : ν.IsMulRightInvariant) :
    ∃ d : ENNReal, ν = d • μ := by
  obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts G) := inferInstance
  set V : Set G := interior K with hV
  have hV_meas : MeasurableSet V := isOpen_interior.measurableSet
  have hV_pos : μ V ≠ 0 := (isOpen_interior.measure_pos μ K.interior_nonempty).ne'
  have hV_fin : μ V ≠ ∞ := ((measure_mono interior_subset).trans_lt K.isCompact.measure_lt_top).ne
  set χ : G → ℝ≥0∞ := V.indicator 1 with hχ_def
  have hχ : Measurable χ := measurable_one.indicator hV_meas
  set ρ : Measure G := ν.inv with hρ
  have h_key (f : G → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ x, f x ∂ρ) * μ V = (∫⁻ x, f x ∂μ) * ρ V := by
    calc (∫⁻ x, f x ∂ρ) * μ V = ∫⁻ x, ∫⁻ y, f x * χ (y * x) ∂μ ∂ρ := by
          rw [← lintegral_mul_const _ hf]
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_const_mul _ (show Measurable fun y ↦ χ (y * x) by fun_prop),
            lintegral_mul_right_eq_self χ x, hχ_def, lintegral_indicator_one hV_meas]
      _ = ∫⁻ y, ∫⁻ x, f x * χ (y * x) ∂ρ ∂μ := lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ y, ∫⁻ x, f (y⁻¹ * x) * χ x ∂ρ ∂μ := by
          refine lintegral_congr fun y ↦ ?_
          rw [← lintegral_mul_left_eq_self (fun x ↦ f (y⁻¹ * x) * χ x) y]
          simp only [inv_mul_cancel_left]
      _ = ∫⁻ x, ∫⁻ y, f (y⁻¹ * x) * χ x ∂μ ∂ρ := lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ x, (∫⁻ y, f y ∂μ) * χ x ∂ρ := by
          refine lintegral_congr fun x ↦ ?_
          rw [lintegral_mul_const _ (show Measurable fun y ↦ f (y⁻¹ * x) by fun_prop)]
          congr 1
          have h := lintegral_mul_left_eq_self (μ := μ) (fun z ↦ f z⁻¹) x⁻¹
          simp only [mul_inv_rev, inv_inv] at h
          rw [h, lintegral_inv_eq_self]
      _ = (∫⁻ x, f x ∂μ) * ρ V := by
          rw [lintegral_const_mul _ hχ, hχ_def, lintegral_indicator_one hV_meas]
  have h_rho : ρ = (ρ V * (μ V)⁻¹) • μ := by
    refine Measure.ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, mul_right_comm, mul_comm (ρ V), ← h_key f hf,
      ENNReal.mul_inv_cancel_right hV_pos hV_fin]
  refine ⟨ρ V * (μ V)⁻¹, ?_⟩
  calc ν = ρ.inv := by rw [hρ, Measure.inv_inv]
    _ = ((ρ V * (μ V)⁻¹) • μ).inv := by rw [← h_rho]
    _ = (ρ V * (μ V)⁻¹) • μ.inv := by
      rw [Measure.inv, Measure.inv, Measure.map_smul]
      exact measurable_inv.aemeasurable
    _ = (ρ V * (μ V)⁻¹) • μ := by rw [Measure.inv_eq_self]

end New

end Unimodular

/-! ## The mean of a periodic function: the average over one period

`B` is a topological abelian group, `B ⧸ B₀` compact (a torus when `B = ℝⁿ`). Functions stay on
`B` and are read on the quotient at chosen representatives `q.out`. -/

namespace New

section PeriodicMean

variable {B A : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  (B₀ : AddSubgroup B) [CompactSpace (B ⧸ B₀)]
  (F : B → ℂ) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  (A₀ : AddSubgroup A) [CompactSpace (A ⧸ A₀)] (φ : A →+ B)

/-- `F` is continuous and `B₀`-periodic. -/
def IsContPeriodic : Prop := Continuous F ∧ ∀ᵉ (γ ∈ B₀) (x : B), F (γ + x) = F x

/-- The Borel σ-algebra on the quotient `B ⧸ B₀`. -/
scoped instance IsDualFamily.quotMeasurableSpace : MeasurableSpace (B ⧸ B₀) := borel _

open IsDualFamily MeasureTheory QuotientAddGroup Function

instance : BorelSpace (B ⧸ B₀) := ⟨rfl⟩

instance : IsProbabilityMeasure (α := B ⧸ B₀) (Measure.addHaarMeasure ⊤) :=
  ⟨Measure.addHaarMeasure_self⟩

/-- The mean of `F` over one period: the integral over the compact quotient against its
translation-invariant probability measure. `New.average_quotMeasure_eq_quotMean` writes it as the
average over a fundamental domain. -/
noncomputable def quotMean : ℂ := ∫ q : B ⧸ B₀, F q.out ∂Measure.addHaarMeasure ⊤

/-- A bound for `F` bounds its mean. -/
lemma norm_quotMean_le {F : B → ℂ} {C : ℝ} (h : ∀ x : B, ‖F x‖ ≤ C) : ‖quotMean B₀ F‖ ≤ C := by
  simpa [quotMean] using norm_integral_le_of_norm_le_const (μ := .addHaarMeasure ⊤)
    (.of_forall fun q : B ⧸ B₀ ↦ h q.out)

variable {B₀ F}

@[simp]
lemma quotMean_const_mul (c : ℂ) (F : B → ℂ) :
    quotMean B₀ (fun x : B ↦ c * F x) = c * quotMean B₀ F :=
  integral_const_mul c _

@[simp]
lemma quotMean_const (c : ℂ) : quotMean B₀ (fun _ : B ↦ c) = c := by simp [quotMean]

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
/-- A periodic function does not see the choice of representative. -/
lemma IsContPeriodic.apply_out_mk (h : IsContPeriodic B₀ F) (x : B) :
    F (mk x : B ⧸ B₀).out = F x := by
  have h_diff : -x + (mk x : B ⧸ B₀).out ∈ B₀ := QuotientAddGroup.eq.1 (out_eq' (mk x)).symm
  rw [← h.2 _ h_diff x]
  congr 1
  abel

omit [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)] in
lemma IsContPeriodic.continuous_out (h : IsContPeriodic B₀ F) :
    Continuous fun q : B ⧸ B₀ ↦ F q.out :=
  (isQuotientMap_mk B₀).continuous_iff.2 (h.1.congr fun x ↦ (h.apply_out_mk x).symm)

lemma IsContPeriodic.integrable_out (h : IsContPeriodic B₀ F) :
    Integrable (fun q : B ⧸ B₀ ↦ F q.out) (Measure.addHaarMeasure ⊤) :=
  h.continuous_out.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Shifting the period does not change the mean. -/
lemma quotMean_translate (h : IsContPeriodic B₀ F) (a : B) :
    quotMean B₀ (fun x : B ↦ F (x + a)) = quotMean B₀ F := by
  have h_shift (q : B ⧸ B₀) : F (q.out + a) = F (q + (a : B ⧸ B₀)).out := by
    rw [← h.apply_out_mk (q.out + a), mk_add, out_eq']
  unfold quotMean
  simp only [h_shift]
  exact integral_add_right_eq_self (fun q : B ⧸ B₀ ↦ F q.out) ↑a

/-- Joint continuity of `(x, c) ↦ F (x + χ c)` on the two quotients. -/
lemma IsContPeriodic.continuous_out_add (h : IsContPeriodic B₀ F) {C : Type*} [AddCommGroup C]
    [TopologicalSpace C] [IsTopologicalAddGroup C] {C₀ : AddSubgroup C} {χ : C →+ B}
    (hχ : Continuous χ) (h₀ : ∀ c ∈ C₀, χ c ∈ B₀) :
    Continuous fun p : (B ⧸ B₀) × (C ⧸ C₀) ↦ F (p.1.out + χ p.2.out) := by
  refine (isOpenQuotientMap_mk.prodMap isOpenQuotientMap_mk).continuous_comp_iff.1 ?_
  have h_read : ∀ p : B × C, F ((mk p.1 : B ⧸ B₀).out + χ (mk p.2 : C ⧸ C₀).out)
      = F (p.1 + χ p.2) := by
    rintro ⟨x, c⟩
    obtain ⟨u, hu⟩ := mk_out_eq_add B₀ x
    obtain ⟨v, hv⟩ := mk_out_eq_add C₀ c
    have h_mem : (u : B) + χ v ∈ B₀ := add_mem u.2 (h₀ v v.2)
    rw [hu, hv, map_add, ← h.2 _ h_mem (x + χ c)]
    congr 1
    abel
  exact (h.1.comp (continuous_fst.add (hχ.comp continuous_snd))).congr fun p ↦ (h_read p).symm

/-- Averaging the translates `F (· + χ c)` over `c` and then over one period gives the mean of
`F`: exchange the two averages. -/
lemma quotMean_average_translates (h : IsContPeriodic B₀ F) {C : Type*} [AddCommGroup C]
    [TopologicalSpace C] [IsTopologicalAddGroup C] {C₀ : AddSubgroup C} [CompactSpace (C ⧸ C₀)]
    {χ : C →+ B} (hχ : Continuous χ) (h₀ : ∀ c ∈ C₀, χ c ∈ B₀) :
    quotMean B₀ (fun x : B ↦ quotMean C₀ fun c : C ↦ F (x + χ c)) = quotMean B₀ F := by
  unfold quotMean
  rw [integral_integral_swap_of_hasCompactSupport
    (f := fun (q : B ⧸ B₀) (r : C ⧸ C₀) ↦ F (q.out + χ r.out))
    (h.continuous_out_add hχ h₀) (.of_compactSpace _)]
  have h_inner (r : C ⧸ C₀) :
      ∫ q : B ⧸ B₀, F (q.out + χ r.out) ∂Measure.addHaarMeasure ⊤ = quotMean B₀ F :=
    quotMean_translate h (χ r.out)
  simp only [h_inner]
  simp [quotMean]

omit [IsTopologicalAddGroup B] in
/-- Integration over a compact space is continuous in a parameter from any space. -/
lemma continuous_integral_of_compactSpace {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]
    [CompactSpace Q] [MeasurableSpace Q] [OpensMeasurableSpace Q] {ρ : Measure Q}
    [IsFiniteMeasure ρ] {f : P × Q → ℂ} (hf : Continuous f) :
    Continuous fun x : P ↦ ∫ y, f (x, y) ∂ρ := by
  have h_int (g : C(Q, ℂ)) : Integrable g ρ :=
    g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h_lip : LipschitzWith (ρ.real Set.univ).toNNReal fun g : C(Q, ℂ) ↦ ∫ y, g y ∂ρ := by
    refine LipschitzWith.of_dist_le_mul fun g g' ↦ ?_
    rw [dist_eq_norm, ← integral_sub (h_int g) (h_int g'),
      Real.coe_toNNReal _ measureReal_nonneg, mul_comm]
    refine norm_integral_le_of_norm_le_const (.of_forall fun y ↦ ?_)
    rw [← dist_eq_norm]
    exact ContinuousMap.dist_apply_le_dist y
  exact h_lip.continuous.comp (ContinuousMap.curry ⟨f, hf⟩).continuous

/-- The mean may be computed in two steps along a surjection `φ : A × A' → B`: the inner average
over `A'` gives a periodic function invariant under `φ (0, ·)`, which is then averaged over `A`. -/
lemma quotMean_quotMean (h : IsContPeriodic B₀ F) [SecondCountableTopology A] {A' : Type*}
    [AddCommGroup A'] [TopologicalSpace A'] [IsTopologicalAddGroup A'] (A₁ : AddSubgroup A')
    [CompactSpace (A' ⧸ A₁)] (φ : A × A' →+ B) (hφ : Continuous φ)
    (h₀ : ∀ a ∈ A₀, ∀ b ∈ A₁, φ (a, b) ∈ B₀) (hs : Surjective φ) :
    quotMean A₀ (fun a : A ↦ quotMean A₁ fun b : A' ↦ F (φ (a, b))) = quotMean B₀ F := by
  set χ₁ : A →+ B := φ.comp (AddMonoidHom.inl A A') with hχ₁_def
  set χ₂ : A' →+ B := φ.comp (AddMonoidHom.inr A A') with hχ₂_def
  have hχ₁ : Continuous χ₁ := hφ.comp (continuous_id.prodMk continuous_const)
  have hχ₂ : Continuous χ₂ := hφ.comp (continuous_const.prodMk continuous_id)
  have h₁ : ∀ a ∈ A₀, χ₁ a ∈ B₀ := fun a ha ↦ h₀ a ha 0 (zero_mem _)
  have h₂ : ∀ b ∈ A₁, χ₂ b ∈ B₀ := fun b hb ↦ h₀ 0 (zero_mem _) b hb
  have h_split (a : A) (b : A') : φ (a, b) = χ₁ a + χ₂ b := by
    simp [hχ₁_def, hχ₂_def, ← map_add]
  set K : B → ℂ := fun x ↦ quotMean A₁ fun b : A' ↦ F (x + χ₂ b) with hK_def
  have hK : IsContPeriodic B₀ K := by
    refine ⟨?_, fun γ hγ x ↦ ?_⟩
    · have h_joint : Continuous fun p : B × (A' ⧸ A₁) ↦ F (p.1 + χ₂ p.2.out) := by
        refine (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk).continuous_comp_iff.1 ?_
        have h_read (p : B × A') : F (p.1 + χ₂ (mk p.2 : A' ⧸ A₁).out) = F (p.1 + χ₂ p.2) := by
          obtain ⟨v, hv⟩ := mk_out_eq_add A₁ p.2
          rw [hv, map_add, ← h.2 _ (h₂ v v.2) (p.1 + χ₂ p.2)]
          congr 1
          abel
        exact (h.1.comp (continuous_fst.add (hχ₂.comp continuous_snd))).congr
          fun p ↦ (h_read p).symm
      exact continuous_integral_of_compactSpace h_joint
    · simp only [hK_def, add_assoc, h.2 γ hγ]
  have hK_inv (y : B) (b : A') : K (y + χ₂ b) = K y := by
    have h_per : IsContPeriodic A₁ fun b : A' ↦ F (y + χ₂ b) := by
      refine ⟨h.1.comp (continuous_const.add hχ₂), fun γ hγ x ↦ ?_⟩
      beta_reduce
      rw [map_add, add_left_comm, h.2 _ (h₂ γ hγ)]
    refine Eq.trans ?_ (quotMean_translate h_per b)
    simp only [hK_def, map_add, add_assoc, add_comm (χ₂ b)]
  have hK_per : IsContPeriodic A₀ fun a : A ↦ K (χ₁ a) := by
    refine ⟨hK.1.comp hχ₁, fun γ hγ x ↦ ?_⟩
    beta_reduce
    rw [map_add, hK.2 _ (h₁ γ hγ)]
  -- the average over `A` of the translates of `K` does not depend on the base point
  have h_const (x : B) : quotMean A₀ (fun a : A ↦ K (x + χ₁ a))
      = quotMean A₀ fun a : A ↦ K (χ₁ a) := by
    obtain ⟨⟨a₀, b₀⟩, rfl⟩ := hs x
    have h_move (a : A) : K (φ (a₀, b₀) + χ₁ a) = K (χ₁ (a + a₀)) := by
      rw [h_split, add_right_comm, hK_inv, map_add, add_comm (χ₁ a)]
    simp only [h_move]
    exact quotMean_translate hK_per a₀
  have h_outer : quotMean A₀ (fun a : A ↦ K (χ₁ a)) = quotMean B₀ K := by
    rw [← quotMean_average_translates hK hχ₁ h₁]
    simp only [h_const, quotMean_const]
  have h_inner : quotMean B₀ K = quotMean B₀ F := quotMean_average_translates h hχ₂ h₂
  rw [← h_inner, ← h_outer]
  simp only [hK_def, h_split]

/-- The mean may be computed after pulling back along a continuous surjection. -/
lemma quotMean_comp (h : IsContPeriodic B₀ F) (h₀ : ∀ a ∈ A₀, φ a ∈ B₀) (hs : Surjective φ)
    (hφ : Continuous φ := by
      simp
      fun_prop) :
    quotMean A₀ (fun a : A ↦ F (φ a)) = quotMean B₀ F := by
  have h_per : IsContPeriodic A₀ fun a : A ↦ F (φ a) := by
    refine ⟨h.1.comp hφ, fun γ hγ x ↦ ?_⟩
    beta_reduce
    rw [map_add, h.2 _ (h₀ γ hγ)]
  have h_const (x : B) : quotMean A₀ (fun a : A ↦ F (x + φ a)) = quotMean A₀ fun a ↦ F (φ a) := by
    obtain ⟨a₀, rfl⟩ := hs x
    simp only [← map_add, add_comm a₀]
    exact quotMean_translate h_per a₀
  rw [← quotMean_average_translates h hφ h₀]
  simp only [h_const, quotMean_const]

end PeriodicMean

/-! ## The periodic mean as an average over a fundamental domain -/

section PeriodicUnfolding

open MeasureTheory Measure QuotientAddGroup IsDualFamily

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [MeasurableSpace B] [BorelSpace B] [PolishSpace B] [LocallyCompactSpace B] (B₀ : AddSubgroup B)
  (μ : Measure B) [CompactSpace (B ⧸ B₀)] [DiscreteTopology B₀] [μ.IsAddHaarMeasure]
  [IsFiniteMeasure (B₀.quotMeasure μ)]

/-- The average of a periodic function over a fundamental domain is its mean: translate the domain
and average over the translations. -/
lemma average_quotMeasure_eq_quotMean {F : B → ℂ} (hF : IsContPeriodic B₀ F) :
    ⨍ x : B, F x ∂B₀.quotMeasure μ = quotMean B₀ F := by
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_addQuotMeasure_eq_restrict B₀ μ
  have : IsFiniteMeasure (μ.restrict D) := by
    rw [← h_eq]
    infer_instance
  have h_fin : μ D ≠ ⊤ := by
    have h := measure_ne_top (μ.restrict D) Set.univ
    rwa [restrict_apply_univ] at h
  have h_periodic (γ : B₀) (x : B) : F (γ +ᵥ x) = F x := hF.2 γ γ.2 x
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x : B, ‖F x‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range hF.continuous_out.norm).bddAbove
    exact ⟨C, fun x ↦ hF.apply_out_mk x ▸ hC (Set.mem_range_self _)⟩
  have h_int : IntegrableOn F D μ :=
    .of_bound h_fin.lt_top hF.1.aestronglyMeasurable C (.of_forall hC)
  have h_shift (a : B) : ∫ x in D, F (x + a) ∂μ = ∫ x in D, F x ∂μ := by
    have h_one' (x : B) : ∃! γ : B₀, γ +ᵥ x ∈ (· + -a) ⁻¹' D := by
      simpa [AddSubgroup.vadd_def, add_assoc] using h_one (x + -a)
    have h_move := (measurePreserving_add_right μ a).setIntegral_preimage_emb
      (measurableEmbedding_addRight a) F ((· + -a) ⁻¹' D)
    have h_pre : (· + a) ⁻¹' ((· + -a) ⁻¹' D) = D := by
      ext x
      simp
    rw [h_pre] at h_move
    rw [h_move]
    exact (setIntegral_addTile_eq hD h_one (measurable_add_const (-a) hD) h_one' hF.1.stronglyMeasurable
      h_periodic h_int).symm
  have h_joint : Continuous fun p : (B ⧸ B₀) × B ↦ F (p.2 + p.1.out) := by
    refine (isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).continuous_comp_iff.1 ?_
    have h_read (p : B × B) : F (p.2 + (mk p.1 : B ⧸ B₀).out) = F (p.2 + p.1) := by
      obtain ⟨u, hu⟩ := mk_out_eq_add B₀ p.1
      rw [hu, ← add_assoc, add_comm _ (u : B), hF.2 _ u.2]
    exact (hF.1.comp (continuous_snd.add continuous_fst)).congr fun p ↦ (h_read p).symm
  have h_mean (x : B) :
      ∫ q : B ⧸ B₀, F (x + q.out) ∂addHaarMeasure ⊤ = quotMean B₀ F := by
    simp only [add_comm x]
    exact quotMean_translate hF x
  have h_swap : ∫ q : B ⧸ B₀, ∫ x in D, F (x + q.out) ∂μ ∂addHaarMeasure ⊤
      = ∫ x in D, ∫ q : B ⧸ B₀, F (x + q.out) ∂addHaarMeasure ⊤ ∂μ :=
    integral_integral_swap (.of_bound h_joint.aestronglyMeasurable C (.of_forall fun p ↦ hC _))
  have h_total : ∫ x in D, F x ∂μ = μ.real D • quotMean B₀ F := by
    simpa [h_shift, h_mean] using h_swap
  have h_pos : μ.real D ≠ 0 :=
    (measureReal_ne_zero_iff h_fin).2 (measure_addTile_ne_zero hD h_one)
  rw [h_eq, average_eq, h_total, measureReal_restrict_apply_univ, inv_smul_smul₀ h_pos]

/-- The mean of a periodised function is the integral of the function over the covolume. -/
lemma quotMean_tsum_eq_integral {F G : B → ℂ} (hF : Integrable F μ) (hG : IsContPeriodic B₀ G)
    (h_sum : ∀ x : B, HasSum (fun γ : B₀ ↦ (F (γ +ᵥ x) : ℂ)) (G x)) :
    quotMean B₀ G = ((B₀.quotMeasure μ).real Set.univ)⁻¹ • ∫ x : B, F x ∂μ := by
  obtain ⟨D, hD, h_one, h_eq⟩ := exists_addQuotMeasure_eq_restrict B₀ μ
  have h_norm : ∑' γ : B₀, ∫⁻ x in D, ‖F (γ +ᵥ x)‖ₑ ∂μ ≠ ⊤ := by
    rw [← lintegral_eq_tsum_addTile hD h_one fun x ↦ ‖F x‖ₑ]
    exact hF.2.ne
  have h_meas (γ : B₀) : AEStronglyMeasurable (fun x ↦ F (γ +ᵥ x)) (μ.restrict D) :=
    (hF.1.comp_measurePreserving (measurePreserving_vadd γ μ)).restrict
  have h_total : ∫ x, F x ∂μ = ∫ x, G x ∂B₀.quotMeasure μ := by
    rw [h_eq, integral_eq_tsum_addTile hD h_one hF, ← integral_tsum h_meas h_norm]
    exact integral_congr_ae (.of_forall fun x ↦ (h_sum x).tsum_eq)
  rw [← average_quotMeasure_eq_quotMean B₀ μ hG, average_eq, h_total]

end PeriodicUnfolding

/-! ## The calculus case: `ℤⁿ ⊂ ℝⁿ` and the unit box -/

section UnitBox

open MeasureTheory

variable (n : ℕ)

/-- The integer lattice in `ℝⁿ`. -/
def intLattice : AddSubgroup (Fin n → ℝ) :=
  AddSubgroup.pi Set.univ fun _ ↦ AddSubgroup.zmultiples (1 : ℝ)

/-- The half-open unit box `[0, 1)ⁿ`. -/
def unitBox : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ico (0 : ℝ) 1

/-- Every point of `ℝⁿ` has exactly one integer translate in the unit box. -/
lemma existsUnique_vadd_mem_unitBox (x : Fin n → ℝ) :
    ∃! γ : intLattice n, γ +ᵥ x ∈ unitBox n := by
  have h_mem : (fun i ↦ -(⌊x i⌋ : ℝ)) ∈ intLattice n := fun i _ ↦
    AddSubgroup.mem_zmultiples_iff.2 ⟨-⌊x i⌋, by simp⟩
  refine ⟨⟨_, h_mem⟩, fun i _ ↦ ?_, fun γ hγ ↦ Subtype.ext (funext fun i ↦ ?_)⟩
  · change -(⌊x i⌋ : ℝ) + x i ∈ Set.Ico (0 : ℝ) 1
    rw [neg_add_eq_sub]
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (γ.2 i (Set.mem_univ i))
    have h_box : (γ : Fin n → ℝ) i + x i ∈ Set.Ico (0 : ℝ) 1 := hγ i (Set.mem_univ i)
    rw [zsmul_one] at hk
    have h_floor : ⌊x i⌋ = -k := by
      rw [Int.floor_eq_iff, Int.cast_neg, hk]
      exact ⟨by linarith [h_box.1], by linarith [h_box.2]⟩
    change (γ : Fin n → ℝ) i = -(⌊x i⌋ : ℝ)
    rw [h_floor, Int.cast_neg, neg_neg, hk]

/-- Unfolding on `ℝⁿ`: `∫ f = ∑_{k ∈ ℤⁿ} ∫_{[0,1)ⁿ} f (x + k)`. -/
lemma integral_eq_tsum_unitBox {f : (Fin n → ℝ) → ℂ} (hf : Integrable f) :
    ∫ x, f x = ∑' γ : intLattice n, ∫ x in unitBox n, f (γ +ᵥ x) := by
  have : DiscreteTopology (intLattice n) := by
    refine discreteTopology_of_isOpen_singleton_zero ?_
    have h_ball : ({0} : Set (intLattice n)) = Subtype.val ⁻¹' Metric.ball (0 : Fin n → ℝ) 1 := by
      ext γ
      constructor
      · rintro rfl
        simp
      · intro h
        refine Subtype.ext (funext fun i ↦ ?_)
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (γ.2 i (Set.mem_univ i))
        have h_lt := (norm_le_pi_norm (γ : Fin n → ℝ) i).trans_lt (mem_ball_zero_iff.1 h)
        rw [← hk, zsmul_one, Real.norm_eq_abs, ← Int.cast_abs] at h_lt
        have h_zero : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h_lt)
        simp [← hk, h_zero]
    rw [h_ball]
    exact Metric.isOpen_ball.preimage continuous_subtype_val
  exact integral_eq_tsum_addTile (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
    (existsUnique_vadd_mem_unitBox n) hf

end UnitBox

end New
