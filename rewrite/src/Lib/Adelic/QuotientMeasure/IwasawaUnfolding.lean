import Lib.Adelic.QuotientMeasure.Basic

/-!
# Unfolding sums over orbits, and integration in Iwasawa coordinates

Model: `Γ \ G` is a fundamental domain `E`, `S \ G` (`S ≤ Γ`) a fundamental domain `F`; the latter
is tiled by copies of the former, so a sum over a block of indices integrated over `F` equals the
sum over the whole orbit of the block integrated over `E`. Iwasawa coordinates `g = n · i m · k`
(for `GL_n`: unipotent, diagonal, orthogonal) are used like polar coordinates: `dg` is a multiple of
`w m dn dm dk`, with the factor `w m` of conjugation on `N` written explicitly.
-/

section OrbitUnfolding

open MeasureTheory Measure MulAction ENNReal Set

/-- If `γ` keeps a point of the block `C` in `C` exactly when `i γ ∈ S`, and `F` is a fundamental
domain for `S`, then exactly one `γ` carries `y` into `C` and `x` into `F`. -/
lemma New.existsUnique_smul_mem_block {Λ G Y : Type*} [Group Λ] [Group G] [MulAction Λ Y]
    {i : Λ →* G} (hi : Function.Injective i) {S : Subgroup G} (hS : S ≤ i.range) {C : Set Y}
    (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S) {F : Set G}
    (hF : ∀ x : G, ∃! s : S, s • x ∈ F) {y : Y} {γ₀ : Λ} (hγ₀ : γ₀ • y ∈ C) (x : G) :
    ∃! γ : Λ, γ • y ∈ C ∧ i γ * x ∈ F := by
  obtain ⟨s, hs, h_uni⟩ := hF (i γ₀ * x)
  obtain ⟨δ, hδ⟩ := hS s.2
  have hs' : (s : G) * (i γ₀ * x) ∈ F := hs
  refine ⟨δ * γ₀, ⟨?_, ?_⟩, ?_⟩
  · rw [mul_smul]
    exact (hC δ _ hγ₀).2 (hδ ▸ s.2)
  · rwa [map_mul, hδ, mul_assoc]
  · rintro γ ⟨hγC, hγF⟩
    have h_mem : i (γ * γ₀⁻¹) ∈ S := by
      refine (hC _ _ hγ₀).1 ?_
      rwa [← mul_smul, inv_mul_cancel_right]
    have h_eq : (⟨_, h_mem⟩ : S) = s := h_uni _ <| by
      change i (γ * γ₀⁻¹) * (i γ₀ * x) ∈ F
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel_right]
    have h_δ : γ * γ₀⁻¹ = δ := hi (by rw [hδ]; exact congrArg Subtype.val h_eq)
    rw [← h_δ, inv_mul_cancel_right]

/-- `(x, y) ↦ k y x` is integrable for `ν ⊗ count` when `∑ ‖k y‖` has finite integral. -/
lemma New.integrable_prod_count_of_lintegral_lt_top {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [Countable Y] {ν : Measure X} {k : Y → X → ℂ}
    (hk_meas : ∀ y : Y, Measurable (k y)) (h_fin : ∫⁻ x : X, ∑' y : Y, ‖k y x‖ₑ ∂ν < ∞) :
    Integrable (fun p : X × Y ↦ k p.2 p.1) (ν.prod count) := by
  have h_meas : Measurable fun p : X × Y ↦ k p.2 p.1 := measurable_from_prod_countable_left hk_meas
  refine ⟨h_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ h_meas.enorm.aemeasurable]
  simpa only [lintegral_count] using h_fin

lemma New.integrable_tsum_of_lintegral_lt_top {X Y : Type*} [MeasurableSpace X] [Countable Y]
    {ν : Measure X} [SFinite ν] {k : Y → X → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (h_fin : ∫⁻ x : X, ∑' y : Y, ‖k y x‖ₑ ∂ν < ∞) :
    Integrable (fun x : X ↦ ∑' y : Y, k y x) ν := by
  let : MeasurableSpace Y := ⊤
  have h := (integrable_prod_count_of_lintegral_lt_top hk_meas h_fin).integral_prod_left
  simpa only [integral_count_eq_tsum] using h

variable {Λ G Y : Type*} [Group Λ] [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [MulAction Λ Y] [Countable Y] {i : Λ →* G}

omit [Group G] [TopologicalSpace G] in
/-- Termwise integration when `∑ ‖k y‖` has finite integral. -/
lemma New.hasSum_integral_of_lintegral_tsum_lt_top {k : Y → G → ℂ} {ν : Measure G}
    (h_fin : ∫⁻ x : G, ∑' y : Y, ‖k y x‖ₑ ∂ν < ∞)
    (h_meas : ∀ y : Y, AEStronglyMeasurable (k y) ν := by fun_prop) :
    HasSum (fun y : Y ↦ ∫ x : G, k y x ∂ν) (∫ x : G, ∑' y : Y, k y x ∂ν) := by
  rw [lintegral_tsum fun y ↦ (h_meas y).enorm] at h_fin
  have h_int (y : Y) : Integrable (k y) ν := ⟨h_meas y, (ENNReal.le_tsum y).trans_lt h_fin⟩
  refine hasSum_integral_of_summable_integral_norm h_int ?_
  exact (ENNReal.summable_toReal h_fin.ne).congr
    fun y ↦ (integral_norm_eq_lintegral_enorm (h_meas y)).symm

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [BorelSpace G]

/-- Unfolding for nonnegative terms: with `k (γ • y) (i γ * x) = k y x`, the integral over `Γ \ G`
of the sum over the union `D` of the translates of `C` is the integral over `S \ G` of the sum over
`C`. Proof: cut the domain of `S` into pieces lying in the translates of the domain of `Γ`. -/
lemma New.lintegral_tsum_block (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
    (hS : S ≤ Γ) (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C)
    {g : Y → G → ℝ≥0∞} (hg_meas : ∀ y : Y, Measurable (g y))
    (hg_inv : ∀ (γ : Λ) (y : Y) (x : G), g (γ • y) (i γ * x) = g y x) :
    ∫⁻ x : G, ∑' y : D, g y x ∂Γ.quotMeasure μ = ∫⁻ x : G, ∑' y : C, g y x ∂S.quotMeasure μ := by
  classical
  have : DiscreteTopology S := .of_subset (s := Γ) inferInstance hS
  obtain ⟨E, hE, h_oneE, h_eqE⟩ := exists_quotMeasure_eq_restrict Γ μ
  obtain ⟨F, hF, h_oneF, h_eqF⟩ := exists_quotMeasure_eq_restrict S μ
  subst hΓ
  have h_tile := lintegral_eq_tsum_tile (μ := μ) hE h_oneE
    (F.indicator fun x ↦ ∑' y : C, g y x)
  rw [lintegral_indicator hF] at h_tile
  rw [h_eqE, h_eqF, h_tile, ← lintegral_tsum (f := fun (γ : i.range) (x : G) ↦
    F.indicator (fun x ↦ ∑' y : C, g y x) (γ • x)) fun γ : i.range ↦ Measurable.aemeasurable
    (((Measurable.ennreal_tsum fun y : C ↦ hg_meas y).indicator hF).comp
      (measurable_const_smul γ))]
  refine lintegral_congr fun x ↦ ?_
  -- on a fixed point, reindex by `Λ` and exchange the two sums
  have h_term (γ : Λ) : F.indicator (fun x ↦ ∑' y : C, g y x) (i γ * x)
      = ∑' y : Y, (if γ • y ∈ C ∧ i γ * x ∈ F then g y x else 0) := by
    by_cases h : i γ * x ∈ F
    · rw [indicator_of_mem h, tsum_subtype C fun y ↦ g y (i γ * x), ← (MulAction.toPerm γ).tsum_eq]
      refine tsum_congr fun y ↦ ?_
      simp [indicator, hg_inv, h]
    · simp [indicator_of_notMem h, h]
  have h_count (y : Y) : ∑' γ : Λ, (if γ • y ∈ C ∧ i γ * x ∈ F then g y x else 0)
      = D.indicator (fun y ↦ g y x) y := by
    by_cases hy : y ∈ D
    · obtain ⟨γ₀, hγ₀⟩ := (hD y).1 hy
      obtain ⟨γ₁, h₁, h_uni⟩ := existsUnique_smul_mem_block hi hS hC h_oneF hγ₀ x
      rw [tsum_eq_single γ₁ fun γ hγ ↦ if_neg fun h ↦ hγ (h_uni γ h), if_pos h₁,
        indicator_of_mem hy]
    · have h_none (γ : Λ) : γ • y ∉ C := fun h ↦ hy ((hD y).2 ⟨γ, h⟩)
      simp [h_none, hy]
  calc ∑' y : D, g y x
      = ∑' y : Y, ∑' γ : Λ, (if γ • y ∈ C ∧ i γ * x ∈ F then g y x else 0) := by
        rw [tsum_subtype D fun y ↦ g y x]
        exact (tsum_congr h_count).symm
    _ = ∑' γ : Λ, F.indicator (fun x ↦ ∑' y : C, g y x) (i γ * x) := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun γ ↦ (h_term γ).symm
    _ = ∑' γ : i.range, F.indicator (fun x ↦ ∑' y : C, g y x) (γ • x) :=
        (i.ofInjective hi).toEquiv.tsum_eq
          fun γ : i.range ↦ F.indicator (fun x ↦ ∑' y : C, g y x) (γ • x)

lemma New.lintegral_tsum_enorm_block (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
    (hS : S ≤ Γ) (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x) :
    ∫⁻ x : G, ∑' y : D, ‖k y x‖ₑ ∂Γ.quotMeasure μ = ∫⁻ x : G, ∑' y : C, ‖k y x‖ₑ ∂S.quotMeasure μ :=
  lintegral_tsum_block hi hΓ hS hC hD (g := fun y x ↦ ‖k y x‖ₑ) (fun y ↦ (hk_meas y).enorm)
    fun γ y x ↦ by rw [hk]

/-- The same unfolding for complex terms, absolutely convergent on the `S` side. -/
lemma New.integral_tsum_eq_integral_tsum_block (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
    (hS : S ≤ Γ) (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    (h_fin : ∫⁻ x : G, ∑' y : C, ‖k y x‖ₑ ∂S.quotMeasure μ < ∞) :
    ∫ x : G, ∑' y : D, k y x ∂Γ.quotMeasure μ = ∫ x : G, ∑' y : C, k y x ∂S.quotMeasure μ := by
  classical
  have : DiscreteTopology S := .of_subset (s := Γ) inferInstance hS
  have h_abs := lintegral_tsum_enorm_block hi hΓ (μ := μ) hS hC hD hk_meas hk
  obtain ⟨E, hE, h_oneE, h_eqE⟩ := exists_quotMeasure_eq_restrict Γ μ
  obtain ⟨F, hF, h_oneF, h_eqF⟩ := exists_quotMeasure_eq_restrict S μ
  subst hΓ
  rw [h_eqE, h_eqF] at h_abs ⊢
  rw [h_eqF] at h_fin
  set f : G → ℂ := F.indicator fun x ↦ ∑' y : C, k y x with hf_def
  have hf : Integrable f μ :=
    IntegrableOn.integrable_indicator
      (integrable_tsum_of_lintegral_lt_top (fun y : C ↦ hk_meas y) h_fin) hF
  have h_meas (γ : i.range) : AEStronglyMeasurable (fun x ↦ f (γ • x)) (μ.restrict E) :=
    (hf.1.comp_measurePreserving (measurePreserving_smul γ μ)).restrict
  have h_norm : ∑' γ : i.range, ∫⁻ x in E, ‖f (γ • x)‖ₑ ∂μ ≠ ∞ := by
    rw [← lintegral_eq_tsum_tile hE h_oneE fun x ↦ ‖f x‖ₑ]
    exact hf.2.ne
  rw [← integral_indicator hF, ← hf_def, integral_eq_tsum_tile hE h_oneE hf,
    ← integral_tsum h_meas h_norm]
  have h_ae : ∀ᵐ x ∂μ.restrict E, ∑' y : D, ‖k y x‖ₑ < ∞ :=
    ae_lt_top (Measurable.ennreal_tsum fun y : D ↦ (hk_meas y).enorm) (h_abs ▸ h_fin.ne)
  refine integral_congr_ae (h_ae.mono fun x hx ↦ Eq.symm ?_)
  set Φ : Y → Λ → ℂ := fun y γ ↦ if γ • y ∈ C ∧ i γ * x ∈ F then k y x else 0 with hΦ
  have h_one (y : Y) (hy : y ∈ D) : ∃ γ₁ : Λ, (∀ γ, γ ≠ γ₁ → Φ y γ = 0) ∧ Φ y γ₁ = k y x := by
    obtain ⟨γ₀, hγ₀⟩ := (hD y).1 hy
    obtain ⟨γ₁, h₁, h_uni⟩ := existsUnique_smul_mem_block hi hS hC h_oneF hγ₀ x
    exact ⟨γ₁, fun γ hγ ↦ if_neg fun h ↦ hγ (h_uni γ h), if_pos h₁⟩
  have h_zero (y : Y) (hy : y ∉ D) (γ : Λ) : Φ y γ = 0 :=
    if_neg fun h ↦ hy ((hD y).2 ⟨γ, h.1⟩)
  have h_count (y : Y) : ∑' γ : Λ, Φ y γ = D.indicator (fun y ↦ k y x) y := by
    by_cases hy : y ∈ D
    · obtain ⟨γ₁, h₀, h₁⟩ := h_one y hy
      rw [tsum_eq_single γ₁ h₀, h₁, indicator_of_mem hy]
    · simp [h_zero y hy, hy]
  have h_count_norm (y : Y) : ∑' γ : Λ, ‖Φ y γ‖ₑ = D.indicator (fun y ↦ ‖k y x‖ₑ) y := by
    by_cases hy : y ∈ D
    · obtain ⟨γ₁, h₀, h₁⟩ := h_one y hy
      rw [tsum_eq_single γ₁ fun γ hγ ↦ by rw [h₀ γ hγ, enorm_zero], h₁, indicator_of_mem hy]
    · simp [h_zero y hy, hy]
  have h_sum : Summable (Function.uncurry Φ) := by
    refine Summable.of_enorm (ne_of_lt ?_)
    rw [ENNReal.tsum_prod' (f := fun p : Y × Λ ↦ ‖Function.uncurry Φ p‖ₑ)]
    change ∑' y, ∑' γ, ‖Φ y γ‖ₑ < ∞
    rwa [tsum_congr h_count_norm, ← tsum_subtype D fun y ↦ ‖k y x‖ₑ]
  have h_term (γ : Λ) : f (i γ * x) = ∑' y : Y, Φ y γ := by
    by_cases h : i γ * x ∈ F
    · rw [hf_def, indicator_of_mem h, tsum_subtype C fun y ↦ k y (i γ * x),
        ← (MulAction.toPerm γ).tsum_eq]
      refine tsum_congr fun y ↦ ?_
      simp [hΦ, indicator, hk, h]
    · simp [hf_def, hΦ, h]
  calc ∑' γ : i.range, f (γ • x)
      = ∑' γ : Λ, f (i γ * x) :=
        ((i.ofInjective hi).toEquiv.tsum_eq fun γ : i.range ↦ f (γ • x)).symm
    _ = ∑' γ : Λ, ∑' y : Y, Φ y γ := tsum_congr h_term
    _ = ∑' y : Y, ∑' γ : Λ, Φ y γ := h_sum.tsum_comm
    _ = ∑' y : D, k y x := by
        rw [tsum_subtype D fun y ↦ k y x]
        exact tsum_congr h_count

lemma New.tsum_integral_eq_integral_tsum_block (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
    (hS : S ≤ Γ) (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    (h_fin : ∫⁻ x : G, ∑' y : C, ‖k y x‖ₑ ∂S.quotMeasure μ < ∞) :
    ∑' y : D, ∫ x : G, k y x ∂Γ.quotMeasure μ = ∫ x : G, ∑' y : C, k y x ∂S.quotMeasure μ := by
  have h_finD : ∫⁻ x : G, ∑' y : D, ‖k y x‖ₑ ∂Γ.quotMeasure μ < ∞ :=
    (lintegral_tsum_enorm_block hi hΓ hS hC hD hk_meas hk).trans_lt h_fin
  have h_termwise := hasSum_integral_of_lintegral_tsum_lt_top (Y := D) (k := fun y x ↦ k y x) h_finD
    fun y ↦ (hk_meas y).aestronglyMeasurable
  exact h_termwise.tsum_eq.trans
    (integral_tsum_eq_integral_tsum_block hi hΓ hS hC hD hk_meas hk h_fin)

/-- Unfolding over the translates of a block: integrability and both forms of the identity, from
absolute convergence on either side. -/
lemma New.integral_tsum_block (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {C D : Set Y}
    (hS : S ≤ Γ) (hC : ∀ γ : Λ, ∀ y ∈ C, γ • y ∈ C ↔ i γ ∈ S)
    (hD : ∀ y : Y, y ∈ D ↔ ∃ γ : Λ, γ • y ∈ C) {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    (h_fin : ∫⁻ x : G, ∑' y : D, ‖k y x‖ₑ ∂Γ.quotMeasure μ < ∞ ∨
      ∫⁻ x : G, ∑' y : C, ‖k y x‖ₑ ∂S.quotMeasure μ < ∞) :
    Integrable (fun x : G ↦ ∑' y : C, k y x) (S.quotMeasure μ) ∧
    ∫ x : G, ∑' y : D, k y x ∂Γ.quotMeasure μ = ∫ x : G, ∑' y : C, k y x ∂S.quotMeasure μ ∧
    ∑' y : D, ∫ x : G, k y x ∂Γ.quotMeasure μ = ∫ x : G, ∑' y : C, k y x ∂S.quotMeasure μ := by
  have h_finC : ∫⁻ x : G, ∑' y : C, ‖k y x‖ₑ ∂S.quotMeasure μ < ∞ :=
    h_fin.elim (fun h ↦ (lintegral_tsum_enorm_block hi hΓ hS hC hD hk_meas hk).symm.trans_lt h) id
  refine ⟨integrable_tsum_of_lintegral_lt_top (fun y : C ↦ hk_meas y) h_finC, ?_, ?_⟩
  · exact integral_tsum_eq_integral_tsum_block hi hΓ hS hC hD hk_meas hk h_finC
  · exact tsum_integral_eq_integral_tsum_block hi hΓ hS hC hD hk_meas hk h_finC

omit [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [Countable Y] in
/-- The term `k y` is periodic under the image of the stabiliser of `y`. -/
lemma New.fixesLeft_map_stabilizer {S : Subgroup G} {k : Y → G → ℂ}
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    {y : Y} (h_stab : (stabilizer Λ y).map i = S) : S.FixesLeft (k y) := by
  intro s hs x
  rw [← h_stab] at hs
  obtain ⟨γ, hγ, rfl⟩ := hs
  have h := hk γ y x
  rwa [show γ • y = y from hγ] at h

/-- Unfolding over one orbit: the block is the single point `y`. -/
lemma New.integral_tsum_orbit_eq_integral_stabilizer (hi : Function.Injective i)
    [DiscreteTopology i.range] {μ : Measure G} [IsHaarMeasure μ]
    {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x) {y : Y}
    (h_fin : ∫⁻ x : G, ∑' z : orbit Λ y, ‖k z x‖ₑ ∂i.range.quotMeasure μ < ∞ ∨
      Integrable (k y) (((stabilizer Λ y).map i).quotMeasure μ)) :
    Integrable (k y) (((stabilizer Λ y).map i).quotMeasure μ) ∧
    ∫ x : G, ∑' z : orbit Λ y, k z x ∂i.range.quotMeasure μ =
      ∫ x : G, k y x ∂((stabilizer Λ y).map i).quotMeasure μ ∧
    ∑' z : orbit Λ y, ∫ x : G, k z x ∂i.range.quotMeasure μ =
      ∫ x : G, k y x ∂((stabilizer Λ y).map i).quotMeasure μ := by
  have h_block (γ : Λ) (z : Y) (hz : z ∈ ({y} : Set Y)) :
      γ • z ∈ ({y} : Set Y) ↔ i γ ∈ (stabilizer Λ y).map i := by
    rw [mem_singleton_iff.1 hz, Subgroup.mem_map_iff_mem hi]
    rfl
  have h_union (z : Y) : z ∈ orbit Λ y ↔ ∃ γ : Λ, γ • z ∈ ({y} : Set Y) := by
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨γ⁻¹, by simp⟩
    · rintro ⟨γ, hγ⟩
      exact ⟨γ⁻¹, by simp [← mem_singleton_iff.1 hγ]⟩
  have h_fin' : ∫⁻ x, ∑' z : orbit Λ y, ‖k z x‖ₑ ∂i.range.quotMeasure μ < ∞ ∨
      ∫⁻ x, ∑' z : ({y} : Set Y), ‖k z x‖ₑ ∂((stabilizer Λ y).map i).quotMeasure μ < ∞ := by
    refine h_fin.imp_right fun h ↦ ?_
    have h_single (x : G) := tsum_singleton y fun z ↦ ‖k z x‖ₑ
    simp only [h_single]
    exact h.2
  have h := integral_tsum_block hi rfl ((stabilizer Λ y).map_le_range i) h_block h_union hk_meas hk
    h_fin'
  have h_single (x : G) := tsum_singleton y fun z ↦ k z x
  simpa only [h_single, tsum_singleton y fun z ↦ ∫ x, k z x ∂i.range.quotMeasure μ] using h

/-- The orbit unfolding with `Γ`, `S` and the orbit `D` given by equations. -/
lemma New.integral_tsum_orbit_of_lt_top_or_integrable (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {D : Set Y}
    {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    {y : Y} (h_stab : (stabilizer Λ y).map i = S) (h_orbit : ∀ z : Y, z ∈ D ↔ y ∈ orbit Λ z)
    (h_fin : ∫⁻ x : G, ∑' z : Y, ‖k z x‖ₑ ∂Γ.quotMeasure μ < ∞ ∨
      Integrable (k y) (S.quotMeasure μ)) :
    Integrable (k y) (S.quotMeasure μ) ∧
    ∫ x : G, ∑' z : D, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ ∧
    ∑' z : D, ∫ x : G, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ := by
  have hD : D = orbit Λ y := Set.ext fun z ↦ (h_orbit z).trans mem_orbit_symm
  subst hD hΓ h_stab
  refine integral_tsum_orbit_eq_integral_stabilizer hi hk_meas hk (h_fin.imp_left fun h ↦ ?_)
  refine (lintegral_mono fun x ↦ ?_).trans_lt h
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective fun z ↦ ‖k z x‖ₑ

/-- Periodicity of `k y` together with the unfolding over its orbit. -/
lemma New.integral_tsum_orbit (hi : Function.Injective i) {Γ S : Subgroup G}
    [DiscreteTopology Γ] (hΓ : i.range = Γ) {μ : Measure G} [IsHaarMeasure μ] {D : Set Y}
    {k : Y → G → ℂ} (hk_meas : ∀ y : Y, Measurable (k y))
    (hk : ∀ (γ : Λ) (y : Y) (x : G), k (γ • y) (i γ * x) = k y x)
    {y : Y} (h_stab : (stabilizer Λ y).map i = S) (h_orbit : ∀ z : Y, z ∈ D ↔ y ∈ orbit Λ z) :
    S.FixesLeft (k y) ∧
    ((∫⁻ x : G, ∑' z : Y, ‖k z x‖ₑ ∂Γ.quotMeasure μ < ∞ ∨ Integrable (k y) (S.quotMeasure μ)) →
      Integrable (k y) (S.quotMeasure μ) ∧
      ∫ x : G, ∑' z : D, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ ∧
      ∑' z : D, ∫ x : G, k z x ∂Γ.quotMeasure μ = ∫ x : G, k y x ∂S.quotMeasure μ) :=
  ⟨fixesLeft_map_stabilizer hk h_stab,
    integral_tsum_orbit_of_lt_top_or_integrable hi hΓ hk_meas hk h_stab h_orbit⟩

end OrbitUnfolding

/-! ## Iwasawa coordinates `G = N · i(M) · K` -/

section IwasawaIntegration

open MeasureTheory Measure ENNReal NeZero ProbabilityTheory Function

/-- A nonconstant normalisation can be absorbed into a measurable weight. -/
lemma New.exists_measurable_mul_eq_of_scale {X : Type*} [MeasurableSpace X]
    {J : (X → ℝ≥0∞) → X → ℝ≥0∞} {x₀ : X} (hJ : ∀ f : X → ℝ≥0∞, Measurable f → Measurable (J f))
    (h_scale : ∀ y : X, ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      ∀ f : X → ℝ≥0∞, Measurable f → r * J f y = J f x₀)
    {β : X → ℝ≥0∞} (hβ : Measurable β) :
    ∃ g : X → ℝ≥0∞, Measurable g ∧
      ∀ (y : X) (f : X → ℝ≥0∞), Measurable f → g y * J f y = β y * J f x₀ := by
  -- a test function with `0 < J f₀ x₀ < ∞` reads off the factor `r y = J f₀ x₀ / J f₀ y`
  by_cases h_test : ∃ f₀ : X → ℝ≥0∞, Measurable f₀ ∧ J f₀ x₀ ≠ 0 ∧ J f₀ x₀ ≠ ∞
  · obtain ⟨f₀, hf₀, h_zero, h_top⟩ := h_test
    refine ⟨fun y ↦ β y * (J f₀ x₀ / J f₀ y), hβ.mul (measurable_const.div (hJ f₀ hf₀)),
      fun y f hf ↦ ?_⟩
    obtain ⟨r, hr_zero, hr_top, hr⟩ := h_scale y
    have h_val : J f₀ y = r⁻¹ * J f₀ x₀ := by
      rw [← hr f₀ hf₀, ← mul_assoc, ENNReal.inv_mul_cancel hr_zero hr_top, one_mul]
    have h_ratio : J f₀ x₀ / J f₀ y = r := by
      rw [h_val, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inr h_top) (.inr h_zero), inv_inv,
        mul_assoc, ENNReal.inv_mul_cancel h_zero h_top, mul_one]
    simp only [h_ratio, mul_assoc, hr f hf]
  · -- otherwise every `J f x₀` is `0` or `∞`, and these values are not changed by the factor
    refine ⟨β, hβ, fun y f hf ↦ ?_⟩
    obtain ⟨r, hr_zero, hr_top, hr⟩ := h_scale y
    have h_cases : J f x₀ = 0 ∨ J f x₀ = ∞ := by
      by_contra! h
      exact h_test ⟨f, hf, h⟩
    have h_eq : J f y = J f x₀ := by
      rcases h_cases with h | h
      · have h' := hr f hf
        rw [h] at h' ⊢
        exact (mul_eq_zero.1 h').resolve_left hr_zero
      · have h' := hr f hf
        rw [h] at h' ⊢
        rcases ENNReal.mul_eq_top.1 h' with ⟨-, h₂⟩ | ⟨h₁, -⟩
        · exact h₂
        · exact absurd h₁ hr_top
    rw [h_eq]

lemma New.ae_eq_zero_of_integrable_top_smul {X : Type*} [MeasurableSpace X] {q : Measure X}
    {F : X → ℂ} (h_int : Integrable F (∞ • q)) : F =ᵐ[q] 0 := by
  have hF : AEStronglyMeasurable F q :=
    h_int.1.mono_ac (absolutelyContinuous_smul top_ne_zero)
  have h_lt : ∫⁻ x, ‖F x‖ₑ ∂(∞ • q) < ∞ := h_int.2
  rw [lintegral_smul_measure, smul_eq_mul] at h_lt
  have h_zero : ∫⁻ x, ‖F x‖ₑ ∂q = 0 := by
    by_contra h
    rw [ENNReal.top_mul h] at h_lt
    exact lt_irrefl _ h_lt
  exact ((lintegral_eq_zero_iff' hF.enorm).1 h_zero).mono fun x hx ↦ by simpa using hx

/-- Solve `∫ F d(c • q) = V · I` for `∫ F dq`, allowing `c = ∞`. -/
lemma New.exists_integral_eq_mul_of_smul_measure {X : Type*} [MeasurableSpace X] (q : Measure X)
    {c V : ℝ≥0∞} (hc : c ≠ 0) (hV_zero : V ≠ 0) (hV_top : V ≠ ∞) :
    ∃ a ≠ (0 : ℝ), ∀ (F : X → ℂ) (I : ℂ), Measurable F → Integrable F (c • q) →
      ∫ x : X, F x ∂(c • q) = V.toReal * I → Integrable F q ∧ ∫ x : X, F x ∂q = a * I := by
  have hV : (V.toReal : ℂ) ≠ 0 := by exact_mod_cast (toReal_pos hV_zero hV_top).ne'
  by_cases hc_top : c = ∞
  · refine ⟨1, one_ne_zero, fun F I _ h_int h_eq ↦ ?_⟩
    rw [hc_top] at h_int h_eq
    have h_zero := ae_eq_zero_of_integrable_top_smul h_int
    have h_zero' : F =ᵐ[∞ • q] 0 := ae_smul_measure h_zero ∞
    rw [integral_eq_zero_of_ae h_zero'] at h_eq
    have hI : I = 0 := (mul_eq_zero.1 h_eq.symm).resolve_left hV
    exact ⟨(integrable_zero X ℂ q).congr h_zero.symm, by simp [integral_eq_zero_of_ae h_zero, hI]⟩
  · have hc_pos : (c.toReal : ℂ) ≠ 0 := by exact_mod_cast (toReal_pos hc hc_top).ne'
    refine ⟨V.toReal / c.toReal, (div_pos (toReal_pos hV_zero hV_top) (toReal_pos hc hc_top)).ne',
      fun F I _ h_int h_eq ↦ ⟨(integrable_smul_measure hc hc_top).1 h_int, ?_⟩⟩
    rw [integral_smul_measure, Complex.real_smul] at h_eq
    push_cast
    rw [div_mul_eq_mul_div, ← h_eq, mul_div_cancel_left₀ _ hc_pos]

/-- `Γ` is the disjoint union of the cosets `i (δ d) (Γ ∩ N)`. -/
lemma New.exists_equiv_prod_subgroupOf {G M D : Type*} [Group G] [Group M] {N Γ : Subgroup G}
    {i : M →* G} (h_triv : ∀ a : M, i a ∈ N → a = 1) {δ : D → M} (hδ : δ.Injective)
    (hδ_mem : ∀ d : D, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d : D, g * i (δ d) ∈ N) :
    ∃ e : D × Γ.subgroupOf N ≃ Γ,
      ∀ (d : D) (γ : Γ.subgroupOf N), (e (d, γ) : G) = i (δ d) * (γ : N) := by
  have h_mem (p : D × Γ.subgroupOf N) : i (δ p.1) * ((p.2 : N) : G) ∈ Γ :=
    mul_mem (hδ_mem p.1) p.2.2
  refine ⟨.ofBijective (fun p ↦ ⟨_, h_mem p⟩) ⟨fun p q h ↦ ?_, fun g ↦ ?_⟩, fun _ _ ↦ rfl⟩
  · have h_eq : i (δ p.1) * ((p.2 : N) : G) = i (δ q.1) * ((q.2 : N) : G) := congrArg Subtype.val h
    have h_diff : i ((δ q.1)⁻¹ * δ p.1) = ((q.2 : N) : G) * ((p.2 : N) : G)⁻¹ := by
      rw [map_mul, map_inv, eq_mul_inv_iff_mul_eq, mul_assoc, h_eq, inv_mul_cancel_left]
    have h_one := h_triv _ (h_diff ▸ mul_mem (q.2 : N).2 (inv_mem (p.2 : N).2))
    have h_d : p.1 = q.1 := hδ (inv_mul_eq_one.1 h_one).symm
    rw [h_d] at h_eq
    exact Prod.ext h_d (Subtype.ext (Subtype.ext (mul_left_cancel h_eq)))
  · obtain ⟨d, hd⟩ := hΓ _ (inv_mem g.2)
    have h_Γ : (i (δ d))⁻¹ * (g : G) ∈ Γ := mul_mem (inv_mem (hδ_mem d)) g.2
    have h_N : (i (δ d))⁻¹ * (g : G) ∈ N := by simpa [mul_inv_rev] using inv_mem hd
    exact ⟨(d, ⟨⟨_, h_N⟩, h_Γ⟩), Subtype.ext (mul_inv_cancel_left _ _)⟩

variable {G M : Type*} [Group G] [Group M] [TopologicalSpace G] [IsTopologicalGroup G]
  [PolishSpace G] (w : M → ℝ) [MeasurableSpace G] [BorelSpace G] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ]
  (ν : Measure M) [IsHaarMeasure ν]
  {N K Γ : Subgroup G} [IsMulRightInvariant ν] [CompactSpace K]
  (κ : Measure K) [IsHaarMeasure κ]
  {lam : Measure N} [IsHaarMeasure lam] (i : M →* G)

omit [IsHaarMeasure ν] [IsHaarMeasure lam] in
/-- Moving the point `y = n · i m · k` into the coordinates changes the integral by `1 / w m`. -/
lemma New.ofReal_mul_lintegral_iwasawa_translate [IsMulRightInvariant lam]
    (h_conj : ∀ (m : M) (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = ENNReal.ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    {f : G → ℝ≥0∞} (hf : Measurable f) (n : N) (m : M) (k : K) :
    ENNReal.ofReal (w m) *
        ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i a * u * (n * i m * k) * l⁻¹) ∂lam ∂ν ∂κ =
      ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i a * u * l⁻¹) ∂lam ∂ν ∂κ := by
  let P (a : M) (z : G) : ℝ≥0∞ := ∫⁻ u : N, f (i a * u * z) ∂lam
  have h_inner (a : M) (l : K) :
      ENNReal.ofReal (w m) * ∫⁻ u : N, f (i a * u * (n * i m * k) * l⁻¹) ∂lam
        = P (a * m) (k * (l : G)⁻¹) := by
    have h_n : ∫⁻ u : N, f (i a * u * (n * i m * k) * l⁻¹) ∂lam
        = ∫⁻ u : N, f (i a * u * (i m * (k * (l : G)⁻¹))) ∂lam := by
      rw [← lintegral_mul_right_eq_self (fun u : N ↦ f (i a * u * (i m * (k * (l : G)⁻¹)))) n]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    have h_c := h_conj m (fun y ↦ f (i a * y * i m * (k * (l : G)⁻¹))) (by fun_prop)
    rw [h_n]
    simp only [P, map_mul]
    simp only [mul_assoc, inv_mul_cancel_left] at h_c ⊢
    exact h_c.symm
  have h_shift (l : K) : ENNReal.ofReal (w m) *
      ∫⁻ a : M, ∫⁻ u : N, f (i a * u * (n * i m * k) * l⁻¹) ∂lam ∂ν
        = ∫⁻ a : M, P a (k * (l : G)⁻¹) ∂ν := by
    rw [← lintegral_const_mul' _ _ ofReal_ne_top]
    simp only [h_inner]
    exact lintegral_mul_right_eq_self (fun a : M ↦ P a (k * (l : G)⁻¹)) m
  rw [← lintegral_const_mul' _ _ ofReal_ne_top]
  simp only [h_shift]
  rw [← lintegral_mul_right_eq_self _ k]
  refine lintegral_congr fun l ↦ ?_
  simp [P]

omit [PolishSpace G] [IsMulRightInvariant ν] [CompactSpace K] in
/-- The weight integral `∫ g ((i a u)⁻¹ x l)` does not depend on `x`. -/
lemma New.lintegral_iwasawa_inv_mul_translate
    (h_conj : ∀ (m : M) (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = ENNReal.ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    {g : G → ℝ≥0∞} (hg : Measurable g) (n : N) (m : M) (k : K) :
    ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * (n * i m * k * l)) ∂lam ∂ν ∂κ =
      ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * l) ∂lam ∂ν ∂κ := by
  let Q (z : G) : ℝ≥0∞ := ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * z) ∂lam ∂ν
  have h_N (z : G) : Q (n * z) = Q z := by
    refine lintegral_congr fun a ↦ ?_
    have h_out (y : G) : ∫⁻ u : N, g ((i a * u)⁻¹ * y) ∂lam
        = ENNReal.ofReal (w a) * ∫⁻ u : N, g ((i a)⁻¹ * ((u : G)⁻¹ * y)) ∂lam := by
      have h_c := h_conj a (fun x ↦ g ((i a)⁻¹ * (x⁻¹ * y))) (by fun_prop)
      simpa only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] using h_c
    rw [h_out, h_out,
      ← lintegral_mul_left_eq_self (fun u : N ↦ g ((i a)⁻¹ * ((u : G)⁻¹ * (n * z)))) n]
    simp [mul_assoc]
  have h_M (z : G) : Q (i m * z) = Q z := by
    refine Eq.trans ?_ (lintegral_mul_left_eq_self
      (fun a : M ↦ ∫⁻ u : N, g ((i a * u)⁻¹ * z) ∂lam) m⁻¹)
    simp [Q, mul_assoc]
  calc _ = ∫⁻ l : K, Q (n * (i m * (k * l))) ∂κ := by simp only [Q, mul_assoc]
    _ = ∫⁻ l : K, Q (k * l) ∂κ := by simp only [h_N, h_M]
    _ = ∫⁻ l : K, Q l ∂κ := lintegral_mul_left_eq_self (fun l : K ↦ Q l) k

variable [LocallyCompactSpace G]

/-- Iwasawa integration formula: `dn dm dk` in the coordinates `i m * n * k` is `d` times Haar
measure, `d ∈ [0, ∞]`. It is the change-of-variables argument for polar coordinates: translating by
`y` costs the factor `w`, a weight absorbs it, and Tonelli moves the dependence onto a constant. -/
lemma New.lintegral_iwasawa [PolishSpace M] [LocallyCompactSpace M]
    (hN : IsClosed (N : Set G)) (_hw : Continuous w) (hw_pos : ∀ m : M, 0 < w m) (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ᵉ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ (m : M) (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = ENNReal.ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    [IsMulRightInvariant lam] :
    ∃ d : ℝ≥0∞, ∀ f : G → ℝ≥0∞, Measurable f →
      ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ = d * ∫⁻ g : G, f g ∂μ := by
  -- parameter space `(a, u, l)` with the point `b h = i a * u`
  let π : Measure ((M × N) × K) := (ν.prod lam).prod κ
  let b (p : M × N) : G := i p.1 * p.2
  have h_iter (φ : G → K → ℝ≥0∞) (hφ : Measurable (uncurry φ)) :
      ∫⁻ h, φ (b h.1) h.2 ∂π = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, φ (i a * u) l ∂lam ∂ν ∂κ := by
    rw [lintegral_prod_symm _ (by fun_prop)]
    exact lintegral_congr fun l ↦ lintegral_prod _ (by fun_prop)
  let J (f : G → ℝ≥0∞) (y : G) : ℝ≥0∞ := ∫⁻ h, f (b h.1 * y * h.2⁻¹) ∂π
  have hJ (f : G → ℝ≥0∞) (hf : Measurable f) (y : G) :
      J f y = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, f (i a * u * y * l⁻¹) ∂lam ∂ν ∂κ :=
    h_iter (fun x l ↦ f (x * y * l⁻¹)) (by fun_prop)
  have h_scale (y : G) : ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      ∀ f : G → ℝ≥0∞, Measurable f → r * J f y = J f 1 := by
    obtain ⟨n, m, k, rfl⟩ := h_dec y
    refine ⟨.ofReal (w m), (ofReal_pos.2 (hw_pos m)).ne', ofReal_ne_top, fun f hf ↦ ?_⟩
    rw [hJ f hf, hJ f hf]
    simp only [mul_one]
    exact ofReal_mul_lintegral_iwasawa_translate w ν κ i h_conj hf n m k
  obtain ⟨β, hβ, hβ_orbit⟩ := (inferInstance : HasCutoff μ G).out
  have hβ_one : ∫⁻ x, β x ∂μ = 1 := by simpa using hβ_orbit 1
  obtain ⟨g, hg, hgJ⟩ := exists_measurable_mul_eq_of_scale (J := J) (x₀ := 1)
    (fun f hf ↦ by fun_prop) h_scale hβ
  let d (x : G) : ℝ≥0∞ := ∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) ∂π
  have hd_iter (x : G) :
      d x = ∫⁻ l : K, ∫⁻ a : M, ∫⁻ u : N, g ((i a * u)⁻¹ * (x * l)) ∂lam ∂ν ∂κ :=
    h_iter (fun y l ↦ g (y⁻¹ * (x * l))) (by fun_prop)
  have hd (x : G) : d x = d 1 := by
    obtain ⟨n, m, k, rfl⟩ := h_dec x
    rw [hd_iter, hd_iter]
    simp only [one_mul]
    exact lintegral_iwasawa_inv_mul_translate w ν κ i h_conj hg n m k
  refine ⟨d 1, fun f hf ↦ ?_⟩
  have h_start : ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ = J f 1 := by
    rw [hJ f hf, ← lintegral_inv_eq_self]
    simp
  have h_weight : J f 1 = ∫⁻ y, g y * J f y ∂μ := by
    simp only [hgJ _ f hf]
    rw [lintegral_mul_const _ hβ, hβ_one, one_mul]
  have h_fubini : ∫⁻ y, g y * J f y ∂μ
      = ∫⁻ x, ∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂π ∂μ := by
    calc _ = ∫⁻ y, ∫⁻ h, g y * f (b h.1 * y * h.2⁻¹) ∂π ∂μ :=
          lintegral_congr fun y ↦ (lintegral_const_mul _ (by fun_prop)).symm
      _ = ∫⁻ h, ∫⁻ y, g y * f (b h.1 * y * h.2⁻¹) ∂μ ∂π :=
          lintegral_lintegral_swap (by fun_prop)
      _ = ∫⁻ h, ∫⁻ x, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂μ ∂π := by
          refine lintegral_congr fun h ↦ ?_
          rw [← lintegral_mul_left_eq_self _ (b h.1)⁻¹, ← lintegral_mul_right_eq_self _ (h.2 : G)]
          simp [mul_assoc]
      _ = _ := lintegral_lintegral_swap (by fun_prop)
  have h_end : ∫⁻ x, ∫⁻ h, g ((b h.1)⁻¹ * (x * h.2)) * f x ∂π ∂μ = d 1 * ∫⁻ x, f x ∂μ := by
    rw [← lintegral_const_mul _ hf]
    refine lintegral_congr fun x ↦ ?_
    rw [lintegral_mul_const _ (by fun_prop), ← hd x]
  rw [h_start, h_weight, h_fubini, h_end]

omit [TopologicalSpace M] [IsTopologicalGroup M] [MeasurableSpace M] [BorelSpace M] in
/-- On a fundamental domain of `Γ ∩ N` in `N`, the sum over `Γ` unfolds to the sum over `d` of
integrals over all of `N`: split `Γ` into cosets and tile `N`. -/
lemma New.ofReal_mul_lintegral_quotMeasure_tsum [IsMulRightInvariant lam]
    (hN : IsClosed (N : Set G))
    (h_conj : ∀ (m : M) (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = ENNReal.ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_triv : ∀ a : M, i a ∈ N → a = 1) {D : Type*} [Countable D] {δ : D → M} (hδ : δ.Injective)
    (hδ_mem : ∀ d : D, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d : D, g * i (δ d) ∈ N) [DiscreteTopology Γ]
    {f : G → ℝ≥0∞} (hf : Measurable f) (m : M) (k : G) :
    ENNReal.ofReal (w m) *
        ∫⁻ n : N, ∑' γ : Γ, f (γ * (n * (i m * k))) ∂(Γ.subgroupOf N).quotMeasure lam =
      ∑' d : D, ∫⁻ n : N, f (i (δ d * m) * n * k) ∂lam := by
  obtain ⟨e, he⟩ := exists_equiv_prod_subgroupOf h_triv hδ hδ_mem hΓ
  obtain ⟨E, hE, h_one, h_eq⟩ := exists_quotMeasure_eq_restrict (Γ.subgroupOf N) lam
  have h_split (n : N) : ∑' γ : Γ, f (γ * (n * (i m * k))) =
      ∑' d : D, ∑' γ : Γ.subgroupOf N, f (i (δ d) * ((γ • n : N) : G) * (i m * k)) := by
    rw [← e.tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun d ↦ tsum_congr fun γ ↦ ?_
    simp [he, Subgroup.smul_def, mul_assoc]
  simp only [h_eq, h_split]
  rw [lintegral_tsum fun d ↦ by fun_prop, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun d ↦ ?_
  have h_tiles : ∫⁻ n in E, ∑' γ : Γ.subgroupOf N,
        f (i (δ d) * ((γ • n : N) : G) * (i m * k)) ∂lam
      = ∫⁻ n : N, f (i (δ d) * n * (i m * k)) ∂lam := by
    rw [lintegral_eq_tsum_tile hE h_one fun n : N ↦ f (i (δ d) * n * (i m * k)),
      lintegral_tsum fun γ ↦ by fun_prop]
  have h_c := h_conj m (fun y ↦ f (i (δ d) * y * i m * k)) (by fun_prop)
  rw [h_tiles]
  simp only [map_mul, mul_assoc, inv_mul_cancel_left] at h_c ⊢
  exact h_c.symm

/-- Unfolding in Iwasawa coordinates: for `F` invariant under `N` and `Γ`,
`∫_{Γ\G} F = c ∫∫ w m F (i m * k) dα m dκ k` with `c ≠ 0`. -/
lemma New.integral_quotMeasure_iwasawa [PolishSpace M] [LocallyCompactSpace M]
    (hN : IsClosed (N : Set G)) (hw : Continuous w) (hw_pos : ∀ m : M, 0 < w m) (hi : Continuous i)
    (h_dec : ∀ g : G, ∃ᵉ (n : N) (m : M) (k : K), g = n * i m * k)
    (h_conj : ∀ (m : M) (f : G → ℝ≥0∞), Measurable f →
      ∫⁻ n : N, f (i m * n * (i m)⁻¹) ∂lam = ENNReal.ofReal (w m) * ∫⁻ n : N, f n ∂lam)
    (h_triv : ∀ a : M, i a ∈ N → a = 1) {D : Type*}
    [Countable D] {δ : D → M} (hδ : δ.Injective) (α : Measure M) [SFinite α]
    (hα : ∀ f : M → ℝ≥0∞, Measurable f → ∫⁻ m : M, f m ∂ν = ∫⁻ m : M, ∑' d : D, f (δ d * m) ∂α)
    (hδ_mem : ∀ d : D, i (δ d) ∈ Γ) (hΓ : ∀ g ∈ Γ, ∃ d : D, g * i (δ d) ∈ N) [DiscreteTopology Γ]
    (h_cocpt : (Γ.subgroupOf N).IsCocompact) :
    ∃ c ≠ (0 : ℝ), ∀ F : G → ℂ, Measurable F → N.FixesLeft F → Γ.FixesLeft F →
      Integrable (fun p : M × K ↦ (w p.1 : ℂ) * F (i p.1 * p.2)) (α.prod κ) →
      Integrable F (Γ.quotMeasure μ) ∧
      ∫ g : G, F g ∂Γ.quotMeasure μ =
        c * ∫ p : M × K, (w p.1 : ℂ) * F (i p.1 * p.2) ∂α.prod κ := by
  -- `Γ ∩ N` is a lattice in `N`: its covolume `V` is finite and `N` is unimodular
  have h_finite : IsFiniteMeasure ((Γ.subgroupOf N).quotMeasure lam) :=
    isFiniteMeasure_quotMeasure_of_cocompact lam h_cocpt
  have : lam.IsMulRightInvariant := isMulRightInvariant_of_finite_covolume h_finite
  set V : ℝ≥0∞ := (Γ.subgroupOf N).quotMeasure lam .univ with hV
  obtain ⟨r, h_iwa⟩ := lintegral_iwasawa (lam := lam) w μ ν κ i hN hw hw_pos hi h_dec h_conj
  have hr : r ≠ 0 := fun h ↦ by simpa [h, NeZero.ne] using h_iwa 1 measurable_one
  obtain ⟨E, hE, h_oneE, h_eqE⟩ := exists_quotMeasure_eq_restrict Γ μ
  have hw_meas : Measurable fun p : M × K ↦ ENNReal.ofReal (w p.1) := by fun_prop
  let ρ : Measure (M × K) := (α.prod κ).withDensity fun p ↦ .ofReal (w p.1)
  let σ (p : M × K) : G := i p.1 * p.2
  have hσ : Measurable σ := by fun_prop
  -- the basic identity for invariant nonnegative functions
  have h_main (φ : G → ℝ≥0∞) (hφ : Measurable φ) (hφN : ∀ n ∈ N, ∀ x, φ (n * x) = φ x)
      (hφΓ : ∀ γ ∈ Γ, ∀ x, φ (γ * x) = φ x) :
      r * ∫⁻ x in E, φ x ∂μ = V * ∫⁻ p, φ (σ p) ∂ρ := by
    set f : G → ℝ≥0∞ := E.indicator φ with hf_def
    have hf : Measurable f := hφ.indicator hE
    -- over each orbit of `Γ` exactly one point lies in `E`
    have h_sum (x : G) : ∑' γ : Γ, f (γ * x) = φ x := by
      obtain ⟨γ₀, h_mem, h_uni⟩ := h_oneE x
      have h_mem' : (γ₀ : G) * x ∈ E := h_mem
      rw [hf_def, tsum_eq_single (f := fun γ : Γ ↦ E.indicator φ ((γ : G) * x)) γ₀ fun γ hγ ↦
        Set.indicator_of_notMem (fun hm ↦ hγ (h_uni γ hm)) _,
        Set.indicator_of_mem h_mem', hφΓ _ γ₀.2]
    have h_fibre (m : M) (k : K) : ∑' d : D, ∫⁻ n : N, f (i (δ d * m) * n * k) ∂lam
        = ENNReal.ofReal (w m) * (V * φ (i m * k)) := by
      rw [← ofReal_mul_lintegral_quotMeasure_tsum w i hN h_conj h_triv hδ hδ_mem hΓ hf m k]
      have h_const (n : N) : φ (n * (i m * k)) = φ (i m * k) := hφN n n.2 _
      simp only [h_sum, h_const, lintegral_const, ← hV]
      rw [mul_comm V]
    calc r * ∫⁻ x in E, φ x ∂μ
        = ∫⁻ k : K, ∫⁻ m : M, ∫⁻ n : N, f (i m * n * k) ∂lam ∂ν ∂κ := by
          rw [h_iwa f hf, hf_def, lintegral_indicator hE]
      _ = ∫⁻ k : K, ∫⁻ m : M, ∑' d : D, ∫⁻ n : N, f (i (δ d * m) * n * k) ∂lam ∂α ∂κ :=
          lintegral_congr fun k ↦ hα (fun m ↦ ∫⁻ n : N, f (i m * n * k) ∂lam) (by fun_prop)
      _ = ∫⁻ p : M × K, V * (ENNReal.ofReal (w p.1) * φ (σ p)) ∂α.prod κ := by
          rw [lintegral_prod_symm _ (by fun_prop)]
          simp only [h_fibre, σ, mul_left_comm]
      _ = V * ∫⁻ p, φ (σ p) ∂ρ := by
          rw [lintegral_const_mul _ (by fun_prop),
            lintegral_withDensity_eq_lintegral_mul _ hw_meas (by fun_prop)]
          rfl
  obtain ⟨c, hc, h_div⟩ := exists_integral_eq_mul_of_smul_measure (Γ.quotMeasure μ) hr
    (NeZero.ne V) (hV ▸ measure_ne_top _ _)
  refine ⟨c, hc, fun F hF hFN hFΓ h_weighted ↦ ?_⟩
  have h_law : IdentDistrib F (fun p : M × K ↦ F (σ p)) (r • Γ.quotMeasure μ) (V • ρ) := by
    refine ⟨hF.aemeasurable, (hF.comp hσ).aemeasurable, Measure.ext fun s hs ↦ ?_⟩
    have h := h_main ((F ⁻¹' s).indicator 1) (measurable_one.indicator (hF hs))
      (fun n hn x ↦ by
        by_cases hx : x ∈ F ⁻¹' s
        · have h2 : n * x ∈ F ⁻¹' s := by simpa [Set.mem_preimage, hFN n hn x] using hx
          simp only [Set.indicator_of_mem hx, Set.indicator_of_mem h2, Pi.one_apply]
        · have h2 : n * x ∉ F ⁻¹' s := by simpa [Set.mem_preimage, hFN n hn x] using hx
          simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem h2])
      (fun γ hγ x ↦ by
        by_cases hx : x ∈ F ⁻¹' s
        · have h2 : γ * x ∈ F ⁻¹' s := by simpa [Set.mem_preimage, hFΓ γ hγ x] using hx
          simp only [Set.indicator_of_mem hx, Set.indicator_of_mem h2, Pi.one_apply]
        · have h2 : γ * x ∉ F ⁻¹' s := by simpa [Set.mem_preimage, hFΓ γ hγ x] using hx
          simp only [Set.indicator_of_notMem hx, Set.indicator_of_notMem h2])
    have h_comp : (fun p ↦ (F ⁻¹' s).indicator (1 : G → ℝ≥0∞) (σ p))
        = ((fun p ↦ F (σ p)) ⁻¹' s).indicator 1 := rfl
    rw [lintegral_indicator_one (hF hs), h_comp,
      lintegral_indicator_one (show MeasurableSet ((fun p ↦ F (σ p)) ⁻¹' s) from
        (hF.comp hσ) hs)] at h
    rw [Measure.map_apply hF hs,
      Measure.map_apply (show Measurable fun p ↦ F (σ p) from hF.comp hσ) hs, h_eqE]
    exact h
  have h_int : Integrable (fun p : M × K ↦ F (σ p)) ρ := by
    refine (integrable_withDensity_iff_integrable_smul' hw_meas (by simp)).2 ?_
    simpa [σ, toReal_ofReal (hw_pos _).le] using h_weighted
  have h_top : V ≠ ∞ := hV ▸ measure_ne_top _ _
  refine h_div F _ hF (h_law.integrable_iff.2 (h_int.smul_measure h_top)) ?_
  rw [h_law.integral_eq, integral_smul_measure,
    integral_withDensity_eq_integral_toReal_smul hw_meas (by simp)]
  simp [σ, toReal_ofReal (hw_pos _).le]

end IwasawaIntegration
