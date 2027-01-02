import Lib.Adelic.QuotientMeasure.Basic

/-!
# Moving a quotient from one variable to the other

Model: as for `ℤ ⊂ ℝ` acting on `ℝ × ℝ` by `(s, x) ↦ (s + n, x + n)`. A weight `a` with
`∑_l a(l • y) = 1` integrates invariant functions over one fundamental domain. Two such weights give
the same integral: insert `1 = ∑_l a(l • y)` under the integral against `b`, move each term by the
substitution `z = l • y` (the measure is invariant), and sum `b` over the orbit instead
(`New.lintegral_weight_exchange`). Applied to the weights `β(s)` and `β(x)` on `R × G`, this moves the
quotient by `Λ` from the variable `x` to the variable `s` (`New.integral_cutoff_swap`).

Exports: `New.IsCutoff.integrable_orbitMeasure_iff`, `New.integral_cutoff_swap`,
`New.integrable_mul_comp_inv_mul` (original names and statements), and the new
`New.lintegral_weight_exchange`, `New.identDistrib_weight_exchange`.
-/

open MeasureTheory Measure ProbabilityTheory

open scoped ENNReal

namespace New

/-! ## Exchanging two weights of mass one along the orbits of a countable group -/

section WeightExchange

variable {Λ Y : Type*} [Group Λ] [Countable Λ] [MeasurableSpace Y] {P : Measure Y}
  {T : Λ → Y → Y} {a b : Y → ℝ≥0∞}

/-- A weight of mass one along every orbit is at most one at each point: the term `l = 1` is one of
the terms of the sum. -/
lemma le_one_of_tsum_eq_one (hT_one : ∀ y, T 1 y = y) (ha_one : ∀ y, ∑' l, a (T l y) = 1) (y : Y) :
    a y ≤ 1 := by
  calc a y = a (T 1 y) := by rw [hT_one]
    _ ≤ ∑' l, a (T l y) := ENNReal.le_tsum (f := fun l ↦ a (T l y)) 1
    _ = 1 := ha_one y

/-- **Exchange of weights.** Let a countable group `Λ` act on `Y` by maps `T l` preserving `P`, and
let `a`, `b` be measurable weights with `∑_l a(T l y) = ∑_l b(T l y) = 1`. For every measurable
`g ≥ 0` constant on orbits, `∫ b g dP = ∫ a g dP`.

Insert `1 = ∑_l a(T l y)`, substitute `z = T l y` in the `l`-th term, and sum `b(T l⁻¹ z)` over
`l`. -/
lemma lintegral_weight_exchange (hT : ∀ l, MeasurePreserving (T l) P P)
    (hT_inv : ∀ l y, T l⁻¹ (T l y) = y) (ha : Measurable a) (hb : Measurable b)
    (ha_one : ∀ y, ∑' l, a (T l y) = 1) (hb_one : ∀ y, ∑' l, b (T l y) = 1) {g : Y → ℝ≥0∞}
    (hg : Measurable g) (hg_inv : ∀ l y, g (T l y) = g y) :
    ∫⁻ y, b y * g y ∂P = ∫⁻ y, a y * g y ∂P := by
  -- the `l`-th term before and after the substitution `z = T l y`
  have h_term_meas (l : Λ) : Measurable fun y ↦ b y * a (T l y) * g y :=
    (hb.mul (ha.comp (hT l).measurable)).mul hg
  have h_moved_meas (l : Λ) : Measurable fun z ↦ b (T l⁻¹ z) * a z * g z :=
    ((hb.comp (hT l⁻¹).measurable).mul ha).mul hg
  have h_subst (l : Λ) :
      ∫⁻ y, b y * a (T l y) * g y ∂P = ∫⁻ z, b (T l⁻¹ z) * a z * g z ∂P := by
    rw [← (hT l).lintegral_comp (h_moved_meas l)]
    refine lintegral_congr fun y ↦ ?_
    simp only [hT_inv, hg_inv]
  -- summing `b` along an orbit in the other direction still gives `1`
  have h_back (z : Y) : ∑' l, b (T l⁻¹ z) = 1 := by
    have h := (Equiv.inv Λ).tsum_eq (fun l ↦ b (T l z))
    simp only [Equiv.inv_apply] at h
    rw [h]
    exact hb_one z
  calc ∫⁻ y, b y * g y ∂P
      = ∫⁻ y, ∑' l, b y * a (T l y) * g y ∂P := by
        refine lintegral_congr fun y ↦ ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ha_one, mul_one]
    _ = ∑' l, ∫⁻ y, b y * a (T l y) * g y ∂P :=
        lintegral_tsum fun l ↦ (h_term_meas l).aemeasurable
    _ = ∑' l, ∫⁻ z, b (T l⁻¹ z) * a z * g z ∂P := by simp only [h_subst]
    _ = ∫⁻ z, ∑' l, b (T l⁻¹ z) * a z * g z ∂P :=
        (lintegral_tsum fun l ↦ (h_moved_meas l).aemeasurable).symm
    _ = ∫⁻ y, a y * g y ∂P := by
        refine lintegral_congr fun z ↦ ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, h_back, one_mul]

/-- The two weighted measures `b P` and `a P` give every measurable function constant on orbits the
same distribution: apply the exchange to the indicator of `F ∈ S`. -/
lemma identDistrib_weight_exchange {W : Type*} [MeasurableSpace W]
    (hT : ∀ l, MeasurePreserving (T l) P P) (hT_inv : ∀ l y, T l⁻¹ (T l y) = y)
    (ha : Measurable a) (hb : Measurable b) (ha_one : ∀ y, ∑' l, a (T l y) = 1)
    (hb_one : ∀ y, ∑' l, b (T l y) = 1) {F : Y → W} (hF : Measurable F)
    (hF_inv : ∀ l y, F (T l y) = F y) :
    IdentDistrib F F (P.withDensity b) (P.withDensity a) := by
  refine ⟨hF.aemeasurable, hF.aemeasurable, Measure.ext fun S hS ↦ ?_⟩
  have h_pre : MeasurableSet (F ⁻¹' S) := hF hS
  -- the indicator of `F ∈ S` is constant on orbits
  set g : Y → ℝ≥0∞ := fun y ↦ S.indicator 1 (F y) with hg_def
  have hg : Measurable g := (measurable_one.indicator hS).comp hF
  have hg_inv (l : Λ) (y : Y) : g (T l y) = g y := by simp only [hg_def, hF_inv]
  have h_side (c : Y → ℝ≥0∞) : P.withDensity c (F ⁻¹' S) = ∫⁻ y, c y * g y ∂P := by
    rw [withDensity_apply _ h_pre, ← lintegral_indicator h_pre]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : F y ∈ S <;> simp [hg_def, hy, Set.indicator_apply]
  rw [Measure.map_apply_of_aemeasurable hF.aemeasurable hS,
    Measure.map_apply_of_aemeasurable hF.aemeasurable hS, h_side, h_side]
  exact lintegral_weight_exchange hT hT_inv ha hb ha_one hb_one hg hg_inv

end WeightExchange

/-! ## The original statements -/

/-- Let `ν` be an inversion invariant measure on a group `H`, `μ` an `H`-invariant measure on `X`
and `β` a cutoff, that is, a measurable weight with `∫_H β (h • x) dν = 1` for every `x`. A
measurable `H`-invariant function `f` is integrable for the quotient measure `orbitMeasure ν μ`
(the measure `μ` weighted by a chosen cutoff) if and only if `β • f` is integrable for `μ`. -/
lemma IsCutoff.integrable_orbitMeasure_iff {H X : Type*} [Group H] [MeasurableSpace H]
    [MeasurableInv H] [MeasurableSpace X] [MulAction H X] [MeasurableSMul₂ H X]
    {ν : Measure H} [SFinite ν] [ν.IsInvInvariant]
    {μ : Measure X} [SFinite μ] [SMulInvariantMeasure H X μ]
    {β : X → ENNReal} (hβ : IsCutoff ν β) {f : X → ℂ}
    (h_inv : ∀ (h : H) (x : X), f (h • x) = f x) (hf : Measurable f) :
    Integrable f (orbitMeasure ν μ) ↔ Integrable (fun x : X ↦ (β x).toReal • f x) μ := by
  -- the quotient measure and `β μ` give `f` the same distribution; `β` is finite almost everywhere
  have h_same : Integrable f (orbitMeasure ν μ) ↔ Integrable f (μ.withDensity β) :=
    (identDistrib_orbitMeasure hβ hf h_inv).integrable_iff
  exact h_same.trans (integrable_withDensity_iff_integrable_smul' hβ.1 hβ.ae_cutoff_lt_top)

/-- **Moving the quotient from one variable to the other.** Let `R` be a subgroup of `G`, with left
invariant measures `ν` and `μ`, and let `i` be a homomorphism from a countable group `Λ` to `R`.
Let the translates under `Λ` of the measurable weight `β` on `G` add up to one, so that `β μ` and
`β ν` compute integrals over `Λ \ G` and `Λ \ R`. If `F` on `R × G` is measurable, invariant under
the diagonal action of `Λ` and integrable over `(Λ \ R) × G`, then
`∫_{Λ \ G} ∫_R F = ∫_{Λ \ R} ∫_G F`. -/
theorem integral_cutoff_swap {G Λ : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [Group Λ] [Countable Λ] {R : Subgroup G} [MeasurableMul R]
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (ν : Measure R) [SFinite ν] [ν.IsMulLeftInvariant] (i : Λ →* R) {β : G → ENNReal}
    (hβ : Measurable β) (hβ_one : ∀ x : G, ∑' l : Λ, β (i l * x) = 1) {F : R × G → ℂ}
    (hF : Measurable F) (hF_inv : ∀ (l : Λ) (s : R) (x : G), F (i l * s, i l * x) = F (s, x))
    (h_int : Integrable (fun p : R × G ↦ (β p.1).toReal • F p) (ν.prod μ)) :
    ∫ x : G, (β x).toReal • ∫ s : R, F (s, x) ∂ν ∂μ =
      ∫ s : R, (β s).toReal • ∫ x : G, F (s, x) ∂μ ∂ν := by
  -- `Λ` acts on `R × G` by the explicit diagonal translations `T l`, which preserve `ν × μ`.
  set P : Measure (R × G) := ν.prod μ with hP
  let T : Λ → R × G → R × G := fun l p ↦ (i l * p.1, i l * p.2)
  have hT (l : Λ) : MeasurePreserving (T l) P P :=
    (measurePreserving_mul_left ν (i l)).prod (measurePreserving_mul_left μ (i l : G))
  have hT_inv (l : Λ) (p : R × G) : T l⁻¹ (T l p) = p := by
    simp only [T, map_inv, Subgroup.coe_inv, inv_mul_cancel_left]
  have hT_one (p : R × G) : T 1 p = p := by simp [T]
  -- the two weights `a (s, x) = β s` and `b (s, x) = β x`, each of mass one along the orbits
  set a : R × G → ℝ≥0∞ := fun p ↦ β p.1 with ha_def
  set b : R × G → ℝ≥0∞ := fun p ↦ β p.2 with hb_def
  have ha : Measurable a := hβ.comp (measurable_subtype_coe.comp measurable_fst)
  have hb : Measurable b := hβ.comp measurable_snd
  have ha_one (p : R × G) : ∑' l, a (T l p) = 1 := by
    simpa [ha_def, T] using hβ_one (p.1 : G)
  have hb_one (p : R × G) : ∑' l, b (T l p) = 1 := by
    simpa [hb_def, T] using hβ_one p.2
  have hF_orbit (l : Λ) (p : R × G) : F (T l p) = F p := hF_inv l p.1 p.2
  have h_same := identDistrib_weight_exchange hT hT_inv ha hb ha_one hb_one hF hF_orbit
  -- both weights are at most one, so they are finite everywhere
  have ha_fin : ∀ᵐ p ∂P, a p < ⊤ := .of_forall fun p ↦
    (le_one_of_tsum_eq_one hT_one ha_one p).trans_lt ENNReal.one_lt_top
  have hb_fin : ∀ᵐ p ∂P, b p < ⊤ := .of_forall fun p ↦
    (le_one_of_tsum_eq_one hT_one hb_one p).trans_lt ENNReal.one_lt_top
  -- integrability with the weight `β x` follows from that with `β s`
  have h_int_b : Integrable (fun p : R × G ↦ (b p).toReal • F p) P := by
    rw [← integrable_withDensity_iff_integrable_smul' hb hb_fin, h_same.integrable_iff,
      integrable_withDensity_iff_integrable_smul' ha ha_fin]
    exact h_int
  -- the two weighted integrals over `R × G` agree
  have h_eq : ∫ p, (b p).toReal • F p ∂P = ∫ p, (a p).toReal • F p ∂P := by
    rw [← integral_withDensity_eq_integral_toReal_smul hb hb_fin,
      ← integral_withDensity_eq_integral_toReal_smul ha ha_fin]
    exact h_same.integral_eq
  -- Fubini on each side
  calc ∫ x : G, (β x).toReal • ∫ s : R, F (s, x) ∂ν ∂μ
      = ∫ x : G, ∫ s : R, (β x).toReal • F (s, x) ∂ν ∂μ := by
        simp only [integral_smul]
    _ = ∫ p, (b p).toReal • F p ∂P := (integral_prod_symm _ h_int_b).symm
    _ = ∫ p, (a p).toReal • F p ∂P := h_eq
    _ = ∫ s : R, ∫ x : G, (β s).toReal • F (s, x) ∂μ ∂ν := integral_prod _ h_int
    _ = ∫ s : R, (β s).toReal • ∫ x : G, F (s, x) ∂μ ∂ν := by
        simp only [integral_smul]

/-- If `a` is integrable on a subgroup `R` of `G` and `e` is integrable on `G` for a left invariant
measure, then `(s, x) ↦ a s * e (g * s⁻¹ * x)` is integrable on `R × G`. -/
lemma integrable_mul_comp_inv_mul {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] {R : Subgroup G} {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]
    {ν : Measure R} [SFinite ν] {a : R → ℂ} (ha : Integrable a ν) {e : G → ℂ}
    (he : Integrable e μ) (g : G) :
    Integrable (fun p : R × G ↦ a p.1 * e (g * (p.1 : G)⁻¹ * p.2)) (ν.prod μ) := by
  -- For fixed `s`, `x ↦ g s⁻¹ x` is a left translation, so the map `(s, x) ↦ (s, g s⁻¹ x)` keeps
  -- `ν × μ`; the function is the product `a(s) e(y)` read in the new coordinates `(s, y)`.
  have h_fibre (s : R) : map (fun x : G ↦ g * (s : G)⁻¹ * x) μ = μ :=
    map_mul_left_eq_self μ (g * (s : G)⁻¹)
  have h_change : MeasurePreserving (fun p : R × G ↦ (p.1, g * (p.1 : G)⁻¹ * p.2))
      (ν.prod μ) (ν.prod μ) :=
    (MeasurePreserving.id ν).skew_product (g := fun (s : R) (x : G) ↦ g * (s : G)⁻¹ * x)
      (by fun_prop) (.of_forall h_fibre)
  have h_split : Integrable (fun q : R × G ↦ a q.1 * e q.2) (ν.prod μ) := ha.mul_prod he
  exact h_change.integrable_comp_of_integrable h_split

end New
