import Lib.Adelic.QuotientMeasure.Basic

/-!
# Integral operators on ℝⁿ-type product spaces: regrouping, power tails, Schur and L² bounds

Coordinates of `α^(Σ n i)` are regrouped (volumes of boxes); `∫ u^{-A}` is bounded by writing
`u^{-A} = A ∫_u^∞ R^{-A-1} dR` and using the volume growth of `{u ≤ R}`; integral operators
`φ ↦ ∫ φ(y) k(x,y) dy` of norm `≤ 1` are closed under products (Fubini).
-/

/-! ## Regrouping coordinates -/

section ProductMeasure

open MeasureTheory Sigma

variable {Y ι κ : Type*} {α : Type*} {n : ι → Type*} [Fintype Y] [Fintype ι] [Fintype κ]
  [∀ i : ι, Fintype (n i)] [MeasureSpace α] [SigmaFinite (volume : Measure α)]

/-- A box in `α^Y` is a product of boxes in the blocks, with the same volume. -/
lemma New.measurePreserving_sigma (e : Sigma n ≃ Y) :
    MeasurePreserving fun (x : Y → α) (i : ι) (j : n i) ↦ x (e ⟨i, j⟩) := by
  let E : ((i : ι) → n i → α) ≃ᵐ (Y → α) :=
    { toFun := fun z y ↦ z (e.symm y).1 (e.symm y).2
      invFun := fun x i j ↦ x (e ⟨i, j⟩)
      left_inv := fun z ↦ by
        funext i j
        show z (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 = z i j
        rw [e.symm_apply_apply]
      right_inv := fun x ↦ by
        funext y
        show x (e ⟨(e.symm y).1, (e.symm y).2⟩) = x y
        rw [Sigma.eta, e.apply_symm_apply]
      measurable_toFun := Measurable.of_eval fun y ↦
        (measurable_pi_apply (e.symm y).2).comp (measurable_pi_apply (e.symm y).1)
      measurable_invFun := Measurable.of_eval fun i ↦
        Measurable.of_eval fun j ↦ measurable_pi_apply (e ⟨i, j⟩) }
  have hE : MeasurePreserving E := by
    refine ⟨E.measurable, (Measure.pi_eq fun s _ ↦ ?_).symm⟩
    have h_box : E ⁻¹' Set.univ.pi s
        = Set.univ.pi fun i ↦ Set.univ.pi fun j : n i ↦ s (e ⟨i, j⟩) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_univ_pi]
      constructor
      · intro h i j
        have h' : z (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2 ∈ s (e ⟨i, j⟩) := h (e ⟨i, j⟩)
        rwa [e.symm_apply_apply] at h'
      · intro h y
        have h' := h (e.symm y).1 (e.symm y).2
        rwa [Sigma.eta, e.apply_symm_apply] at h'
    rw [E.map_apply, h_box]
    simp only [volume_pi_pi]
    rw [← e.prod_comp fun y ↦ volume (s y), Fintype.prod_sigma]
  exact hE.symm E

lemma New.measurePreserving_curry : MeasurePreserving (MeasurableEquiv.curry ι κ α) :=
  New.measurePreserving_sigma (Equiv.sigmaEquivProd ι κ)

/-- Transposing the two indices of a matrix of coordinates preserves volume. -/
lemma New.measurePreserving_flip : MeasurePreserving (flip : (ι → κ → α) → κ → ι → α) :=
  (New.measurePreserving_sigma ((Equiv.sigmaEquivProd κ ι).trans (Equiv.prodComm κ ι))).comp
    (New.measurePreserving_curry.symm _)

end ProductMeasure

/-! ## Power tails under polynomial volume growth -/

section LayerCake

open MeasureTheory Set Real Filter

variable {S : Type*} [MeasurableSpace S] {ν : Measure S} {u : S → ℝ} {K A c : ℝ} {e d : ℕ}
  {V : ENNReal}

/-- `∫₀¹ t^{p-1} dt = 1/p`. -/
lemma New.lintegral_Ioc_rpow_sub_one {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1)) = ENNReal.ofReal p⁻¹ := by
  have h1 : -1 < p - 1 := by linarith
  have h_int : IntervalIntegrable (fun t : ℝ ↦ t ^ (p - 1)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' h1
  rw [← ofReal_integral_eq_lintegral_ofReal h_int.1
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun t ht ↦ rpow_nonneg ht.1.le _)),
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl h1)]
  rw [sub_add_cancel, one_rpow, zero_rpow hp.ne', sub_zero, one_div]

/-- `∫_r^∞ R^{-q-1} dR = r^{-q}/q`. -/
private lemma New.lintegral_Ioi_power_tail {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    ∫⁻ R in Ioi r, ENNReal.ofReal (R ^ (-q - 1)) = ENNReal.ofReal (r ^ (-q) / q) := by
  have h1 : -q - 1 < -1 := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h1 hr)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun t (ht : r < t) ↦ rpow_nonneg (hr.trans ht).le _)),
    integral_Ioi_rpow_of_lt h1 hr, sub_add_cancel, neg_div_neg_eq]

/-- If `vol {u ≤ R} ≤ (K R^e)^d V` then `∫ u^{-A} ≤ K^d c V` with `c ≥ A/(A - ed)`. -/
lemma New.lintegral_rpow_neg_le_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    ∫⁻ s : S, ENNReal.ofReal (u s ^ (-A)) ∂ν ≤ ENNReal.ofReal (K ^ d * c) * V := by
  have hA_pos : 0 < A := (show (0 : ℝ) ≤ e * d by positivity).trans_lt hA
  set p : ℝ := A - e * d with hp_def
  have hp : 0 < p := sub_pos.2 hA
  have hc_pos : 0 < c := by
    by_contra h
    have : c * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hp.le
    linarith
  have h_growth (R : ℝ) : (K * R ^ e) ^ d = K ^ d * R ^ (e * d) := by
    rw [mul_pow, ← pow_mul]
  by_cases hK0 : K ^ d = 0
  · have h_null : ν univ = 0 := by
      have h_cover : (univ : Set S) = ⋃ n : ℕ, {s | u s ≤ n + 1} := by
        refine (eq_univ_of_forall fun s ↦ ?_).symm
        obtain ⟨n, hn⟩ := exists_nat_ge (u s)
        exact mem_iUnion.2 ⟨n, show u s ≤ n + 1 by linarith⟩
      rw [h_cover]
      refine measure_iUnion_null fun n ↦ le_antisymm ?_ bot_le
      refine (h_vol _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans ?_
      rw [h_growth, hK0, zero_mul, ENNReal.ofReal_zero, zero_mul]
    rw [Measure.measure_univ_eq_zero.1 h_null, lintegral_zero_measure]
    exact bot_le
  have hKd : 0 < K ^ d := lt_of_le_of_ne (pow_nonneg hK d) (Ne.symm hK0)
  by_cases hV : V = ⊤
  · rw [hV, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hKd hc_pos)).ne']
    exact le_top
  have : SigmaFinite ν := by
    refine ⟨⟨{ set := fun n : ℕ ↦ {s | u s ≤ n + 1}, set_mem := fun _ ↦ trivial,
               finite := fun n ↦ ?_, spanning := ?_ }⟩⟩
    · exact (h_vol _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hV))
    · refine eq_univ_of_forall fun s ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_ge (u s)
      exact mem_iUnion.2 ⟨n, show u s ≤ n + 1 by linarith⟩
  set g : ℝ → ENNReal := fun R ↦ ENNReal.ofReal (R ^ (-A - 1)) with hg_def
  have hg : Measurable g := by fun_prop
  let T : Set (S × ℝ) := {z | u z.1 < z.2}
  have hT : MeasurableSet T := measurableSet_lt (hu_meas.comp measurable_fst) measurable_snd
  -- `u^{-A} = A ∫_{R > u} R^{-A-1} dR`.
  have h_point (s : S) : ENNReal.ofReal (u s ^ (-A))
      = ENNReal.ofReal A * ∫⁻ R in Ioi (1 : ℝ), T.indicator (fun z ↦ g z.2) (s, R) := by
    have h_ind : (fun R ↦ T.indicator (fun z ↦ g z.2) (s, R)) = (Ioi (u s)).indicator g := by
      funext R
      by_cases h : u s < R
      · rw [indicator_of_mem (show (s, R) ∈ T from h), indicator_of_mem (show R ∈ Ioi (u s) from h)]
      · rw [indicator_of_notMem (show (s, R) ∉ T from h),
          indicator_of_notMem (show R ∉ Ioi (u s) from h)]
    rw [h_ind, setLIntegral_indicator measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi (hu s)),
      New.lintegral_Ioi_power_tail hA_pos (one_pos.trans_le (hu s)),
      ← ENNReal.ofReal_mul hA_pos.le, mul_div_cancel₀ _ hA_pos.ne']
  have h_meas : Measurable (T.indicator fun z : S × ℝ ↦ g z.2) :=
    (hg.comp measurable_snd).indicator hT
  have h_slice : ∀ R ∈ Ioi (1 : ℝ), ∫⁻ s, T.indicator (fun z ↦ g z.2) (s, R) ∂ν
      ≤ (ENNReal.ofReal (K ^ d) * V) * ENNReal.ofReal (R ^ (-p - 1)) := by
    intro R (hR : 1 < R)
    have hR0 : 0 < R := one_pos.trans hR
    have h_ind : (fun s ↦ T.indicator (fun z ↦ g z.2) (s, R))
        = {s | u s < R}.indicator fun _ ↦ g R := by
      funext s
      by_cases h : u s < R
      · rw [indicator_of_mem (show (s, R) ∈ T from h),
          indicator_of_mem (show s ∈ {s | u s < R} from h)]
      · rw [indicator_of_notMem (show (s, R) ∉ T from h),
          indicator_of_notMem (show s ∉ {s | u s < R} from h)]
    have h_pow : K ^ d * R ^ (e * d) * R ^ (-A - 1) = K ^ d * R ^ (-p - 1) := by
      rw [mul_assoc, ← rpow_natCast R (e * d), ← rpow_add hR0]
      congr 2
      rw [hp_def]
      push_cast
      ring
    rw [h_ind, lintegral_indicator_const (measurableSet_lt hu_meas measurable_const)]
    calc g R * ν {s | u s < R} ≤ g R * (ENNReal.ofReal ((K * R ^ e) ^ d) * V) := by
          gcongr
          exact (measure_mono fun s (hs : u s < R) ↦ hs.le).trans (h_vol R hR.le)
      _ = (ENNReal.ofReal (K ^ d) * V) * ENNReal.ofReal (R ^ (-p - 1)) := by
          rw [hg_def, h_growth, mul_right_comm (ENNReal.ofReal (K ^ d)),
            ← ENNReal.ofReal_mul hKd.le, ← h_pow,
            ENNReal.ofReal_mul (mul_nonneg hKd.le (pow_nonneg hR0.le _))]
          ring
  calc ∫⁻ s, ENNReal.ofReal (u s ^ (-A)) ∂ν
      = ENNReal.ofReal A *
          ∫⁻ s, (∫⁻ R in Ioi (1 : ℝ), T.indicator (fun z ↦ g z.2) (s, R)) ∂ν := by
        simp_rw [h_point]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal A *
          ∫⁻ R in Ioi (1 : ℝ), ∫⁻ s, T.indicator (fun z ↦ g z.2) (s, R) ∂ν := by
        rw [lintegral_lintegral_swap (f := fun s R ↦ T.indicator (fun z : S × ℝ ↦ g z.2) (s, R))
          h_meas.aemeasurable]
    _ ≤ ENNReal.ofReal A *
          ∫⁻ R in Ioi (1 : ℝ), (ENNReal.ofReal (K ^ d) * V) * ENNReal.ofReal (R ^ (-p - 1)) :=
        mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioi h_slice)
    _ = ENNReal.ofReal A * ((ENNReal.ofReal (K ^ d) * V) * ENNReal.ofReal p⁻¹) := by
        rw [lintegral_const_mul _ (by fun_prop), New.lintegral_Ioi_power_tail hp one_pos,
          one_rpow, one_div]
    _ = ENNReal.ofReal (K ^ d * (A / p)) * V := by
        rw [div_eq_mul_inv, ENNReal.ofReal_mul hKd.le, ENNReal.ofReal_mul hA_pos.le]
        ring
    _ ≤ ENNReal.ofReal (K ^ d * c) * V := by
        gcongr
        exact (div_le_iff₀ hp).2 hc

lemma New.integrable_rpow_neg_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K) (hV : V ≠ ⊤)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) :
    Integrable (fun s : S ↦ u s ^ (-A)) ν := by
  have h := New.lintegral_rpow_neg_le_of_measure_sublevel_le (c := A / (A - e * d)) hu_meas hu hK
    h_vol hA (div_mul_cancel₀ A (sub_pos.2 hA).ne').ge
  have h_nn : 0 ≤ᵐ[ν] fun s ↦ u s ^ (-A) :=
    .of_forall fun s ↦ rpow_nonneg (zero_le_one.trans (hu s)) _
  refine ⟨(hu_meas.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h_nn]
  exact h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hV))

lemma New.integral_rpow_neg_le_of_measure_sublevel_le (hu_meas : Measurable u)
    (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K) (hV : V ≠ ⊤)
    (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    ∫ s : S, u s ^ (-A) ∂ν ≤ K ^ d * c * V.toReal := by
  have h_int := New.integrable_rpow_neg_of_measure_sublevel_le hu_meas hu hK hV h_vol hA
  have h_nn : 0 ≤ᵐ[ν] fun s ↦ u s ^ (-A) :=
    .of_forall fun s ↦ rpow_nonneg (zero_le_one.trans (hu s)) _
  have h := New.lintegral_rpow_neg_le_of_measure_sublevel_le hu_meas hu hK h_vol hA hc
  have hc0 : 0 ≤ c := by
    have hed : (0 : ℝ) ≤ e * d := by positivity
    by_contra hn
    have : c * (A - e * d) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_le.1 hn).le (sub_pos.2 hA).le
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal h_int h_nn] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hV) h
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae h_nn), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hK d) hc0)] at h'

lemma New.DiscreteSeries.integral_rpow_neg_le_of_measure_le {ν : Measure S} {u : S → ℝ} {K A c : ℝ}
    {e d : ℕ} {V : ENNReal} (hu_meas : Measurable u) (hu : ∀ s : S, 1 ≤ u s) (hK : 0 ≤ K)
    (hV : V ≠ ⊤) (h_vol : ∀ R ≥ (1 : ℝ), ν {s : S | u s ≤ R} ≤ ENNReal.ofReal ((K * R ^ e) ^ d) * V)
    (hA : e * d < A) (hc : A ≤ c * (A - e * d)) :
    Integrable (fun s : S ↦ u s ^ (-A)) ν ∧ ∫ s : S, u s ^ (-A) ∂ν ≤ K ^ d * c * V.toReal :=
  ⟨New.integrable_rpow_neg_of_measure_sublevel_le hu_meas hu hK hV h_vol hA,
    New.integral_rpow_neg_le_of_measure_sublevel_le hu_meas hu hK hV h_vol hA hc⟩

end LayerCake

/-! ## Periodic functions and cocompact subgroups -/

section CocompactIntegrable

open MeasureTheory

/-- A continuous `ℤⁿ`-periodic function on `ℝⁿ` is bounded: all its values occur on `[0,1]ⁿ`. -/
lemma New.exists_bound_of_int_periodic {m : Type*} {F : (m → ℝ) → ℂ} (hF : Continuous F)
    (h_per : ∀ (x : m → ℝ) (k : m → ℤ), F (x + fun i ↦ (k i : ℝ)) = F x) :
    ∃ M : ℝ, ∀ x, ‖F x‖ ≤ M := by
  have h_cube : IsCompact (Set.univ.pi fun _ : m ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨M, hM⟩ := h_cube.exists_bound_of_continuousOn hF.continuousOn
  refine ⟨M, fun x ↦ ?_⟩
  have h := h_per (fun i ↦ Int.fract (x i)) (fun i ↦ ⌊x i⌋)
  have hx : ((fun i ↦ Int.fract (x i)) + fun i ↦ (⌊x i⌋ : ℝ)) = x :=
    funext fun i ↦ Int.fract_add_floor (x i)
  rw [hx] at h
  rw [h]
  exact hM _ fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {Γ : Subgroup G}

/-- The same for a cocompact subgroup `Γ`: a continuous `Γ`-periodic function is integrable for
every finite measure. -/
lemma New.integrable_of_isCocompact (hΓ : Γ.IsCocompact) [MeasurableSpace G]
    [OpensMeasurableSpace G]
    {μ : Measure G} [IsFiniteMeasure μ] {F : G → ℂ} (hF_cont : Continuous F)
    (hF_inv : Γ.FixesLeft F) :
    Integrable F μ := by
  obtain ⟨C, hC, h_cover⟩ := hΓ
  have h_range : Set.range F ⊆ F '' C := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨γ, hγ, h_mem⟩ := h_cover g
    exact ⟨γ * g, h_mem, hF_inv γ hγ g⟩
  obtain ⟨M, hM⟩ := (hC.image hF_cont).isBounded.exists_norm_le
  have h_meas : AEStronglyMeasurable F μ := by
    have h_sep : TopologicalSpace.IsSeparable (Set.range F) := (hC.image hF_cont).isSeparable.mono h_range
    exact (stronglyMeasurable_iff_measurable_separable.2
      ⟨hF_cont.measurable, h_sep⟩).aestronglyMeasurable
  exact .of_bound h_meas M (.of_forall fun g ↦ hM _ (h_range ⟨g, rfl⟩))

lemma New.isCocompact_prod {Δ : Subgroup H} (hΓ : Γ.IsCocompact) (hΔ : Δ.IsCocompact) :
    (Γ.prod Δ).IsCocompact := by
  obtain ⟨C, hC, h_C⟩ := hΓ
  obtain ⟨D, hD, h_D⟩ := hΔ
  refine ⟨C ×ˢ D, hC.prod hD, fun x ↦ ?_⟩
  obtain ⟨γ, hγ, hγx⟩ := h_C x.1
  obtain ⟨δ, hδ, hδx⟩ := h_D x.2
  exact ⟨(γ, δ), Subgroup.mem_prod.2 ⟨hγ, hδ⟩, hγx, hδx⟩

end CocompactIntegrable

/-! ## Tonelli, Schur's test, L² contractions -/

section IntegralOperators

open MeasureTheory Measure Fin Fintype

namespace New

/-- Schur's test for a matrix with nonnegative entries, by Cauchy–Schwarz in each row. -/
lemma schur_test_sum {m n : Type*} [Fintype m] [Fintype n] (K : m → n → ℝ) (f : n → ℝ) {a b : ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (ha : 0 ≤ a) (hrow : ∀ x, ∑ y, K x y ≤ a)
    (hcol : ∀ y, ∑ x, K x y ≤ b) :
    ∑ x, (∑ y, K x y * f y) ^ 2 ≤ a * b * ∑ y, f y ^ 2 := by
  have h_row (x : m) : (∑ y, K x y * f y) ^ 2 ≤ a * ∑ y, K x y * f y ^ 2 := by
    have h_cs : (∑ y, K x y * f y) ^ 2 ≤ (∑ y, K x y) * ∑ y, K x y * f y ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun y _ ↦ hK x y)
        (fun y _ ↦ mul_nonneg (hK x y) (sq_nonneg _)) (fun y _ ↦ by ring)
    exact h_cs.trans (mul_le_mul_of_nonneg_right (hrow x)
      (Finset.sum_nonneg fun y _ ↦ mul_nonneg (hK x y) (sq_nonneg _)))
  calc ∑ x, (∑ y, K x y * f y) ^ 2 ≤ ∑ x, a * ∑ y, K x y * f y ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ h_row x
    _ = a * ∑ y, (∑ x, K x y) * f y ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_mul]
    _ ≤ a * ∑ y, b * f y ^ 2 := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_right (hcol y) (sq_nonneg _)) ha
    _ = a * b * ∑ y, f y ^ 2 := by rw [← Finset.mul_sum, mul_assoc]

variable {V Y X I A : Type*} [MeasurableSpace Y] {μ : Measure Y} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [MeasurableSpace X] [Monoid A]

set_option backward.isDefEq.respectTransparency false in
/-- Tonelli for `Fin N` factors, one coordinate at a time. -/
private lemma lintegral_fin_prod {N : ℕ} {X : Fin N → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] {f : ∀ i, X i → ENNReal}
    (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : (i : Fin N) → X i, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction N with
  | zero => rw [Measure.pi_of_empty]; simp [Fin.prod_univ_zero]
  | succ N ih =>
    have h_tail : Measurable fun y : (j : Fin N) → X j.succ ↦ ∏ j, f j.succ (y j) :=
      Finset.measurable_prod _ fun j _ ↦ (hf j.succ).comp (measurable_pi_apply j)
    have h_split := (measurePreserving_piFinSuccAbove μ 0).symm _
    rw [← h_split.lintegral_comp (f := fun x ↦ ∏ i, f i (x i))
      (Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i))]
    simp only [Fin.prod_univ_succ]
    have h_pt (a : X 0 × ((j : Fin N) → X j.succ)) :
        f 0 ((MeasurableEquiv.piFinSuccAbove X 0).symm a 0) *
          ∏ i : Fin N, f i.succ ((MeasurableEquiv.piFinSuccAbove X 0).symm a i.succ) =
        f 0 a.1 * ∏ j, f j.succ (a.2 j) := by
      have h0 : (MeasurableEquiv.piFinSuccAbove X 0).symm a 0 = a.1 :=
        Fin.insertNth_apply_same 0 a.1 a.2
      have hs (j : Fin N) : (MeasurableEquiv.piFinSuccAbove X 0).symm a j.succ = a.2 j :=
        Fin.insertNth_apply_succAbove 0 a.1 a.2 j
      rw [h0]
      simp only [hs]
    refine (lintegral_congr fun a ↦ h_pt a).trans ?_
    refine (lintegral_prod_mul (hf 0).aemeasurable h_tail.aemeasurable).trans ?_
    exact congrArg ((∫⁻ x, f 0 x ∂μ 0) * ·) (ih (fun j ↦ μ j.succ) fun j ↦ hf j.succ)

lemma lintegral_pi_prod {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i : ι, MeasurableSpace (X i)]
    (μ : ∀ i : ι, Measure (X i)) [∀ i : ι, SigmaFinite (μ i)] {f : ∀ i : ι, X i → ENNReal}
    (hf : ∀ i : ι, Measurable (f i)) :
    ∫⁻ x : (i : ι) → X i, ∏ i : ι, f i (x i) ∂Measure.pi μ = ∏ i : ι, ∫⁻ x : X i, f i x ∂μ i := by
  let e : Fin (card ι) ≃ ι := (equivFin ι).symm
  have h := measurePreserving_piCongrLeft μ e
  rw [← h.lintegral_comp (f := fun x ↦ ∏ i, f i (x i))
    (Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i))]
  have h_eval (y : (j : Fin (card ι)) → X (e j)) :
      ∏ i, f i (MeasurableEquiv.piCongrLeft X e y i) = ∏ j, f (e j) (y j) := by
    rw [← e.prod_comp]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [MeasurableEquiv.piCongrLeft_apply_apply]
  simp_rw [h_eval]
  rw [lintegral_fin_prod (fun j ↦ μ (e j)) fun j ↦ hf (e j)]
  exact e.prod_comp fun i ↦ ∫⁻ x, f i x ∂μ i

lemma enorm_toReal_smul_le (x : ENNReal) (v : V) : ‖x.toReal • v‖ₑ ≤ x * ‖v‖ₑ := by
  rw [enorm_smul, Real.enorm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul' ENNReal.ofReal_toReal_le le_rfl

lemma integrable_toReal_smul {φ : Y → ENNReal} {F : Y → V} (hφ : Measurable φ)
    (hF : AEStronglyMeasurable F μ) (h_fin : ∫⁻ y : Y, φ y * ‖F y‖ₑ ∂μ < ⊤) :
    Integrable (fun y : Y ↦ (φ y).toReal • F y) μ := by
  refine ⟨hφ.ennreal_toReal.aestronglyMeasurable.smul hF, ?_⟩
  exact lt_of_le_of_lt (lintegral_mono fun y ↦ enorm_toReal_smul_le _ _) h_fin

@[fun_prop]
lemma measurable_integral [SFinite μ] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
    {f : X → Y → V} (hf : Measurable ↿f) :
    Measurable fun x : X ↦ ∫ y : Y, f x y ∂μ := by
  have h : StronglyMeasurable (Function.uncurry f) := hf.stronglyMeasurable
  exact h.integral_prod_right.measurable

/-- The operator `φ ↦ (∫ φ(y) kᵢ(x,y) dμ(y))ᵢ` has `L²(n) → L²(m)` norm at most one. -/
def IsL2Contraction [Fintype I] (m : Measure X) (μ n : Measure Y) (k : I → X → Y → ℂ) : Prop :=
  ∀ (φ : Y → ℂ) (C : ℝ), Measurable φ → (∀ y : Y, ‖φ y‖ ≤ C) →
    ∫⁻ x : X, ∑ i : I, ‖∫ y : Y, φ y * k i x y ∂μ‖ₑ ^ 2 ∂m ≤ ∫⁻ y : Y, ‖φ y‖ₑ ^ 2 ∂n

/-- Tensor product of contractions: apply the first in `y`, then the second in `y'`. -/
lemma IsL2Contraction.prod {X' Y' I' : Type*} [MeasurableSpace X'] [MeasurableSpace Y'] [Fintype I]
    [Fintype I'] {m : Measure X} {m' : Measure X'} {n : Measure Y} {μ' n' : Measure Y'} [SFinite m]
    [SFinite m'] [SFinite μ] [SFinite μ'] [SFinite n] [SFinite n'] {k : I → X → Y → ℂ}
    {k' : I' → X' → Y' → ℂ} (hk : ∀ i : I, Measurable ↿(k i)) (hk' : ∀ i : I', Measurable ↿(k' i))
    (hi : ∀ (i : I) (x : X), Integrable (k i x) μ)
    (hi' : ∀ (i : I') (x : X'), Integrable (k' i x) μ') (h : IsL2Contraction m μ n k)
    (h' : IsL2Contraction m' μ' n' k') :
    IsL2Contraction (m.prod m') (μ.prod μ') (n.prod n')
      fun (i : I × I') (x : X × X') (y : Y × Y') ↦ k i.1 x.1 y.1 * k' i.2 x.2 y.2 := by
  intro φ C hφ hC
  -- `G i x y'` is the first operator applied to the slice `φ(·, y')`.
  set G : I → X → Y' → ℂ := fun i x y' ↦ ∫ y, φ (y, y') * k i x y ∂μ with hG_def
  have hG_meas (i : I) : Measurable fun z : X × Y' ↦ G i z.1 z.2 := by
    have hk1 : Measurable fun w : (X × Y') × Y ↦ k i w.1.1 w.2 :=
      (hk i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have hφ1 : Measurable fun w : (X × Y') × Y ↦ φ (w.2, w.1.2) :=
      hφ.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact (hφ1.mul hk1).stronglyMeasurable.integral_prod_right'.measurable
  have hG_sec (i : I) (x : X) : Measurable (G i x) := (hG_meas i).comp measurable_prodMk_left
  have hG_bound (i : I) (x : X) (y' : Y') : ‖G i x y'‖ ≤ C * ∫ y, ‖k i x y‖ ∂μ := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi i x).norm.const_mul C) (.of_forall fun y ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  have h_iter (i : I) (i' : I') (x : X) (x' : X') :
      ∫ y : Y × Y', φ y * (k i x y.1 * k' i' x' y.2) ∂μ.prod μ'
        = ∫ y', G i x y' * k' i' x' y' ∂μ' := by
    have h_int : Integrable (fun y : Y × Y' ↦ φ y * (k i x y.1 * k' i' x' y.2)) (μ.prod μ') :=
      ((hi i x).mul_prod (hi' i' x')).bdd_mul hφ.aestronglyMeasurable (.of_forall hC)
    rw [integral_prod_symm _ h_int]
    refine integral_congr_ae (.of_forall fun y' ↦ ?_)
    simp only [hG_def, ← mul_assoc]
    exact integral_mul_const _ _
  have h_apply (i : I) (i' : I') : Measurable fun w : (X × X') ↦
      ∫ y', G i w.1 y' * k' i' w.2 y' ∂μ' := by
    have h1 : Measurable fun z : (X × X') × Y' ↦ G i z.1.1 z.2 :=
      (hG_meas i).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun z : (X × X') × Y' ↦ k' i' z.1.2 z.2 :=
      (hk' i').comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable
  have h_total : Measurable fun w : X × X' ↦
      ∑ i, ∑ i', ‖∫ y', G i w.1 y' * k' i' w.2 y' ∂μ'‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun i' _ ↦
      (h_apply i i').enorm.pow_const 2
  simp only [sum_prod_type, h_iter]
  rw [lintegral_prod _ h_total.aemeasurable]
  have h_second (x : X) : ∫⁻ x', ∑ i, ∑ i', ‖∫ y', G i x y' * k' i' x' y' ∂μ'‖ₑ ^ 2 ∂m'
      ≤ ∫⁻ y', ∑ i, ‖G i x y'‖ₑ ^ 2 ∂n' := by
    have h_m (i : I) : Measurable fun x' ↦ ∑ i', ‖∫ y', G i x y' * k' i' x' y' ∂μ'‖ₑ ^ 2 :=
      Finset.measurable_sum _ fun i' _ ↦
        ((h_apply i i').comp (measurable_prodMk_left (x := x))).enorm.pow_const 2
    rw [lintegral_finsetSum _ fun i _ ↦ h_m i,
      lintegral_finsetSum _ fun i _ ↦ (hG_sec i x).enorm.pow_const 2]
    exact Finset.sum_le_sum fun i _ ↦ h' (G i x) _ (hG_sec i x) (hG_bound i x)
  have h_sq : Measurable fun z : X × Y' ↦ ∑ i, ‖G i z.1 z.2‖ₑ ^ 2 :=
    Finset.measurable_sum _ fun i _ ↦ (hG_meas i).enorm.pow_const 2
  have h_norm : Measurable fun y : Y × Y' ↦ ‖φ y‖ₑ ^ 2 := hφ.enorm.pow_const 2
  refine (lintegral_mono h_second).trans ?_
  rw [lintegral_lintegral_swap h_sq.aemeasurable, lintegral_prod_symm _ h_norm.aemeasurable]
  exact lintegral_mono fun y' ↦ h (fun y ↦ φ (y, y')) C (hφ.comp measurable_prodMk_right)
    fun y ↦ hC _

/-- Contractions are preserved by relabelling and volume-preserving changes of variables. -/
lemma IsL2Contraction.of_comp_equiv {X' Y' I' : Type*} [MeasurableSpace X'] [MeasurableSpace Y']
    [Fintype I] [Fintype I'] {m : Measure X} {m' : Measure X'} {n : Measure Y} {μ' n' : Measure Y'}
    {k : I → X → Y → ℂ} {k' : I' → X' → Y' → ℂ} (EI : I' ≃ I) {EX : X' ≃ᵐ X} {EY : Y' ≃ᵐ Y}
    (hm : MeasurePreserving EX m' m) (hμ : MeasurePreserving EY μ' μ)
    (hn : MeasurePreserving EY n' n)
    (h_kernel : ∀ (i : I') (x : X') (y : Y'), k (EI i) (EX x) (EY y) = k' i x y)
    (h : IsL2Contraction m' μ' n' k') :
    IsL2Contraction m μ n k := by
  intro φ C hφ hC
  have h_op (i : I') (x : X') : ∫ y, φ y * k (EI i) (EX x) y ∂μ
      = ∫ y, φ (EY y) * k' i x y ∂μ' := by
    rw [← hμ.integral_comp' (fun y ↦ φ y * k (EI i) (EX x) y)]
    simp only [h_kernel]
  have h_norm : ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂n = ∫⁻ y, ‖φ (EY y)‖ₑ ^ 2 ∂n' :=
    (hn.lintegral_comp_emb EY.measurableEmbedding fun y ↦ ‖φ y‖ₑ ^ 2).symm
  rw [← hm.lintegral_comp_emb EX.measurableEmbedding, h_norm]
  simp only [← EI.sum_comp, h_op]
  exact h (fun y ↦ φ (EY y)) C (hφ.comp EY.measurable) fun y ↦ hC _

/-- `N` factors, by induction: peel off the first coordinate. -/
lemma IsL2Contraction.pi_fin {N : ℕ} {I : Fin N → Type*} [∀ j : Fin N, Fintype (I j)]
    {m : Fin N → Measure X} {μ n : Fin N → Measure Y} [∀ j : Fin N, SigmaFinite (m j)]
    [∀ j : Fin N, SigmaFinite (μ j)] [∀ j : Fin N, SigmaFinite (n j)]
    {k : ∀ j : Fin N, I j → X → Y → ℂ} (hk : ∀ (j : Fin N) (i : I j), Measurable ↿(k j i))
    (hi : ∀ (j : Fin N) (i : I j) (x : X), Integrable (k j i x) (μ j))
    (h : ∀ j : Fin N, IsL2Contraction (m j) (μ j) (n j) (k j)) :
    IsL2Contraction (Measure.pi m) (Measure.pi μ) (Measure.pi n)
      fun (i : ∀ j : Fin N, I j) (x : Fin N → X) (y : Fin N → Y) ↦
        ∏ j : Fin N, k j (i j) (x j) (y j) := by
  induction N with
  | zero =>
    intro φ C _ _
    rw [Measure.pi_of_empty, Measure.pi_of_empty, Measure.pi_of_empty]
    simp [Fin.prod_univ_zero]
  | succ N ih =>
    have h_tail := ih (I := fun j ↦ I j.succ) (m := fun j ↦ m j.succ) (μ := fun j ↦ μ j.succ)
      (n := fun j ↦ n j.succ) (k := fun j ↦ k j.succ) (fun j ↦ hk j.succ) (fun j ↦ hi j.succ)
      fun j ↦ h j.succ
    have h_meas (i : ∀ j : Fin N, I j.succ) :
        Measurable ↿(fun (x : Fin N → X) (y : Fin N → Y) ↦ ∏ j, k j.succ (i j) (x j) (y j)) := by
      show Measurable fun p : (Fin N → X) × (Fin N → Y) ↦ ∏ j, k j.succ (i j) (p.1 j) (p.2 j)
      refine Finset.measurable_prod _ fun j _ ↦ ?_
      exact Measurable.comp (g := ↿(k j.succ (i j)))
        (f := fun p : (Fin N → X) × (Fin N → Y) ↦ (p.1 j, p.2 j)) (hk j.succ (i j)) (by fun_prop)
    have h_int (i : ∀ j : Fin N, I j.succ) (x : Fin N → X) :
        Integrable (fun y : Fin N → Y ↦ ∏ j, k j.succ (i j) (x j) (y j))
          (Measure.pi fun j ↦ μ j.succ) :=
      Integrable.fintype_prod_dep fun j ↦ hi j.succ (i j) (x j)
    have h_both := IsL2Contraction.prod (hk 0) h_meas (hi 0) h_int (h 0) h_tail
    refine IsL2Contraction.of_comp_equiv (Fin.consEquiv I)
      (EX := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ X) 0).symm)
      (EY := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ Y) 0).symm)
      ((measurePreserving_piFinSuccAbove m 0).symm _)
      ((measurePreserving_piFinSuccAbove μ 0).symm _)
      ((measurePreserving_piFinSuccAbove n 0).symm _) (fun i x y ↦ ?_) h_both
    simp [Fin.prod_univ_succ, Fin.consEquiv, MeasurableEquiv.piFinSuccAbove_symm_apply,
      Fin.insertNthEquiv, Fin.insertNth_zero']

lemma IsL2Contraction.pi {ι : Type*} [Fintype ι] [DecidableEq ι] {I : ι → Type*}
    [∀ v : ι, Fintype (I v)] {m : ι → Measure X} {μ n : ι → Measure Y} [∀ v : ι, SigmaFinite (m v)]
    [∀ v : ι, SigmaFinite (μ v)] [∀ v : ι, SigmaFinite (n v)] {k : ∀ v : ι, I v → X → Y → ℂ}
    (hk : ∀ (v : ι) (i : I v), Measurable ↿(k v i))
    (hi : ∀ (v : ι) (i : I v) (x : X), Integrable (k v i x) (μ v))
    (h : ∀ v : ι, IsL2Contraction (m v) (μ v) (n v) (k v)) :
    IsL2Contraction (Measure.pi m) (Measure.pi μ) (Measure.pi n)
      fun (i : ∀ v : ι, I v) (x : ι → X) (y : ι → Y) ↦ ∏ v : ι, k v (i v) (x v) (y v) := by
  let e : Fin (card ι) ≃ ι := (equivFin ι).symm
  have h_num := IsL2Contraction.pi_fin (I := fun j ↦ I (e j)) (m := fun j ↦ m (e j))
    (μ := fun j ↦ μ (e j)) (n := fun j ↦ n (e j)) (k := fun j ↦ k (e j))
    (fun j ↦ hk (e j)) (fun j ↦ hi (e j)) fun j ↦ h (e j)
  refine IsL2Contraction.of_comp_equiv (e.piCongrLeft I)
    (EX := MeasurableEquiv.piCongrLeft (fun _ ↦ X) e)
    (EY := MeasurableEquiv.piCongrLeft (fun _ ↦ Y) e)
    (measurePreserving_piCongrLeft m e) (measurePreserving_piCongrLeft μ e)
    (measurePreserving_piCongrLeft n e) (fun i x y ↦ ?_) h_num
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [MeasurableEquiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply,
    Equiv.piCongrLeft_apply_apply]

/-! ### Padded tuples and units -/

/-- The tuple `c`, then `t` at index `n`, then `1`. -/
def padTuple {C : Type*} {n : ℕ} [One C] (c : Fin n → C) (t : C) (a : ℕ) : C :=
  if h : a < n then c ⟨a, h⟩ else if a = n then t else 1

open scoped Classical in
/-- `c` as a unit if invertible, else `1`. -/
noncomputable def unitOrOne (c : A) : Aˣ := if h : IsUnit c then h.unit else 1

@[simp]
lemma unitOrOne_val (c : Aˣ) : unitOrOne (c : A) = c := by
  unfold unitOrOne
  rw [dif_pos c.isUnit]
  exact Units.ext rfl

lemma continuousAt_unitOrOne (c : Aˣ) [TopologicalSpace A] [h : IsOpenUnits A] :
    ContinuousAt unitOrOne (c : A) := by
  have h_id : unitOrOne ∘ (Units.val : Aˣ → A) = id := by
    funext u
    exact unitOrOne_val u
  refine h.isOpenEmbedding_unitsVal.continuousAt_iff.1 ?_
  rw [h_id]
  exact continuousAt_id

end New

end IntegralOperators
