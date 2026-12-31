import Lib.General.Measure.IntegralOperators

/-!
# Packing bounds and Sobolev trace inequalities

Model: separated points are centres of disjoint balls (volume count); power sums are recovered from
the counting function by a layer-cake integral; a point value is bounded through the fundamental
theorem of calculus and Cauchy–Schwarz, one coordinate at a time.
-/

/-! ## Packing bounds and sums over separated points -/

section Packing

open Module MeasureTheory Measure Metric Set

namespace New

variable {V I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : I → V} {m R A c : ℝ}

/-- Disjoint balls of radius `m/2` in a ball of radius `R + m/2`. -/
lemma card_le_of_separated (hm : 0 < m) (hR : 0 ≤ R) (T : Finset I)
    (hf : (T : Set I).Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) (hf_le : ∀ i ∈ T, ‖f i‖ ≤ R) :
    (T.card : ℝ) ≤ (1 + 2 * R / m) ^ finrank ℝ V := by
  borelize V
  have h_disj : (T : Set I).PairwiseDisjoint fun i ↦ ball (f i) (m / 2) := by
    intro i hi j hj hij
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm, add_halves]
    exact hf hi hj hij
  have h_sub : (⋃ i ∈ T, ball (f i) (m / 2)) ⊆ ball (0 : V) ((1 + 2 * R / m) * (m / 2)) := by
    refine iUnion₂_subset fun i hi ↦ ball_subset_ball' ?_
    have h1 : (1 + 2 * R / m) * (m / 2) = m / 2 + R := by field_simp
    rw [h1, dist_zero_right]
    exact add_le_add le_rfl (hf_le i hi)
  have h_vol : (T.card : ENNReal) * addHaar (ball (0 : V) (m / 2)) ≤
      ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ V) * addHaar (ball (0 : V) (m / 2)) := by
    rw [← addHaar.addHaar_ball_mul_of_pos 0 (by positivity) (m / 2)]
    refine le_trans ?_ (measure_mono h_sub)
    rw [measure_biUnion_finset h_disj fun _ _ ↦ measurableSet_ball]
    simp [addHaar_ball_center]
  have h := (ENNReal.mul_le_mul_iff_left (measure_ball_pos addHaar (0 : V) (half_pos hm)).ne'
    measure_ball_ne_top).1 h_vol
  rwa [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h

lemma encard_le_of_separated (hm : 0 < m) (hR : 0 ≤ R) {S : Set I}
    (hf : S.Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) (hf_le : ∀ i ∈ S, ‖f i‖ ≤ R) :
    S.encard ≤ ENNReal.ofReal ((1 + 2 * R / m) ^ finrank ℝ V) := by
  have hfin : ∀ T : Finset I, (T : Set I) ⊆ S → (T.card : ℝ) ≤ (1 + 2 * R / m) ^ finrank ℝ V :=
    fun T hT ↦ card_le_of_separated hm hR T (hf.mono hT) fun i hi ↦ hf_le i (hT hi)
  have hS : S.Finite := by
    by_contra h
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 + 2 * R / m) ^ finrank ℝ V)
    obtain ⟨T, hT, hTc⟩ := Set.Infinite.exists_subset_card_eq h n
    exact absurd (hfin T hT) (by rw [hTc]; exact not_le.2 hn)
  have h1 := hfin hS.toFinset (by simp)
  rw [hS.encard_eq_coe_toFinset_card, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h1

/-- **Layer cake**: `u^{-A} = ∫_u^∞ A r^{-A-1} dr`, so a power sum is an integral of the counting
function. -/
lemma tsum_le_of_separated (hm : 0 < m) (hR : 0 ≤ R)
    (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖) {u : I → ℝ} (hu_one : ∀ i : I, 1 ≤ u i)
    (hu : ∀ i : I, ‖f i‖ ≤ R * u i) (hA : finrank ℝ V < A) (hc : A ≤ c * (A - finrank ℝ V)) :
    Summable (fun i : I ↦ u i ^ (-A)) ∧
    ∑' i : I, u i ^ (-A) ≤ (1 + 2 * R / m) ^ finrank ℝ V * c := by
  classical
  set d := finrank ℝ V with hd
  set K : ℝ := 1 + 2 * R / m with hKdef
  have hK : 0 ≤ K := by positivity
  have hA0 : 0 < A := lt_of_le_of_lt (Nat.cast_nonneg d) hA
  have hu0 : ∀ i, 0 < u i := fun i ↦ one_pos.trans_le (hu_one i)
  let F : ℝ → ℝ := fun r ↦ A * r ^ (-A - 1)
  have hF_int : IntegrableOn F (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul A
  have hlayer : ∀ i, u i ^ (-A) = ∫ r in Ioi (1 : ℝ), (Ioi (u i)).indicator F r := by
    intro i
    rw [setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_eq_right.2 (hu_one i),
      integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (hu0 i),
      show -A - 1 + 1 = -A by ring]
    field_simp
  have hbound : ∀ S : Finset I, ∑ i ∈ S, u i ^ (-A) ≤ K ^ d * c := by
    intro S
    have hInd : ∀ i, IntegrableOn ((Ioi (u i)).indicator F) (Ioi 1) :=
      fun i ↦ hF_int.indicator measurableSet_Ioi
    have hG_int : IntegrableOn (fun r : ℝ ↦ A * K ^ d * r ^ ((d : ℝ) - A - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
    have hpt : ∀ r ∈ Ioi (1 : ℝ), ∑ i ∈ S, (Ioi (u i)).indicator F r
        ≤ A * K ^ d * r ^ ((d : ℝ) - A - 1) := by
      intro r hr
      have hr1 : (1 : ℝ) < r := hr
      have hr0 : (0 : ℝ) < r := one_pos.trans hr1
      set T := S.filter fun i ↦ u i < r with hT
      have hsum : ∑ i ∈ S, (Ioi (u i)).indicator F r = T.card * F r := by
        simp only [indicator_apply, mem_Ioi]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hcount : (T.card : ℝ) ≤ (K * r) ^ d := by
        have h1 := card_le_of_separated (R := R * r) hm (by positivity) T (hf.set_pairwise _)
          fun i hi ↦ (hu i).trans (mul_le_mul_of_nonneg_left (Finset.mem_filter.1 hi).2.le hR)
        refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ d)
        have h2 : K * r = r + 2 * (R * r) / m := by rw [hKdef]; ring
        rw [h2]
        linarith
      rw [hsum]
      refine (mul_le_mul_of_nonneg_right hcount
        (mul_nonneg hA0.le (Real.rpow_nonneg hr0.le _))).trans_eq ?_
      have h3 : r ^ d * r ^ (-A - 1) = r ^ ((d : ℝ) - A - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hr0]
        congr 1
        ring
      simp only [F]
      rw [mul_pow, ← h3]
      ring
    calc ∑ i ∈ S, u i ^ (-A)
        = ∫ r in Ioi (1 : ℝ), ∑ i ∈ S, (Ioi (u i)).indicator F r := by
          rw [integral_finsetSum _ fun i _ ↦ hInd i]
          exact Finset.sum_congr rfl fun i _ ↦ hlayer i
      _ ≤ ∫ r in Ioi (1 : ℝ), A * K ^ d * r ^ ((d : ℝ) - A - 1) :=
          setIntegral_mono_on (integrable_finsetSum _ fun i _ ↦ hInd i) hG_int measurableSet_Ioi hpt
      _ = K ^ d * (A / (A - d)) := by
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
          have h1 : A - d ≠ 0 := (sub_pos.2 hA).ne'
          have h2 : (d : ℝ) - A - 1 + 1 = -(A - d) := by ring
          rw [h2, neg_div_neg_eq]
          ring
      _ ≤ K ^ d * c := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hK d)
          rwa [div_le_iff₀ (sub_pos.2 hA)]
  have hnn : ∀ i, 0 ≤ u i ^ (-A) := fun i ↦ Real.rpow_nonneg (hu0 i).le _
  have hsumm : Summable fun i ↦ u i ^ (-A) := summable_of_sum_le hnn hbound
  exact ⟨hsumm, hsumm.tsum_le_of_sum_le hbound⟩

lemma tsum_inv_pow_le_of_separated (hm : 0 < m) (hf : Pairwise fun i j : I ↦ m ≤ ‖f i - f j‖)
    (hf_ge : ∀ i : I, m ≤ ‖f i‖) {n : ℕ} (hn : finrank ℝ V + 2 ≤ n) :
    Summable (fun i : I ↦ ‖f i‖⁻¹ ^ n) ∧ ∑' i : I, ‖f i‖⁻¹ ^ n ≤ (5 / m) ^ n := by
  have hc : (n : ℝ) ≤ (1 + n / 2) * (n - finrank ℝ V) := by
    have h : (finrank ℝ V : ℝ) + 2 ≤ n := by exact_mod_cast hn
    nlinarith
  have hd : (finrank ℝ V : ℝ) < n := by exact_mod_cast (by omega : finrank ℝ V < n)
  obtain ⟨hs, hle⟩ := tsum_le_of_separated (u := fun i ↦ ‖f i‖ / m) hm hm.le hf
    (fun i ↦ (one_le_div hm).2 (hf_ge i)) (fun i ↦ (mul_div_cancel₀ _ hm.ne').symm.le) hd hc
  have h_scale : ∀ i : I, ‖f i‖⁻¹ ^ n = (m⁻¹) ^ n * (‖f i‖ / m) ^ (-(n : ℝ)) := by
    intro i
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, div_pow, inv_div, inv_pow, inv_pow]
    have := pow_ne_zero n hm.ne'
    field_simp
  simp_rw [h_scale]
  refine ⟨hs.mul_left _, ?_⟩
  rw [tsum_mul_left, div_pow, div_eq_inv_mul, inv_pow]
  refine mul_le_mul_of_nonneg_left (hle.trans ?_) (by positivity)
  have h3 : (1 + 2 * m / m : ℝ) = 3 := by
    rw [mul_div_cancel_right₀ _ hm.ne']; norm_num
  have hB : (1 + n / 2 : ℝ) ≤ (3 / 2) ^ n := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) n
    norm_num at this ⊢
    linarith
  rw [h3]
  calc (3 : ℝ) ^ finrank ℝ V * (1 + n / 2)
      ≤ 3 ^ n * (3 / 2) ^ n :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hB (by positivity) (by positivity)
    _ ≤ 5 ^ n := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) n

end New

end Packing

/-! ## Sobolev trace inequality on an interval and at the corner of a cube -/

section SobolevChain

open MeasureTheory Function Set ENNReal Fintype Measure

/-- `‖g 0‖² = ∫₀^ε d/dt [‖g‖² (t-ε)/ε]`, then Cauchy–Schwarz. -/
lemma New.sobolev_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g : ℝ → E}
    {b : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ t ∈ Icc 0 ε, ∃ c : E, HasDerivAt g c t ∧ ‖c‖ ≤ b t) :
    ‖g 0‖ₑ ^ 2 ≤ ∫⁻ t : ℝ in Icc 0 ε, ENNReal.ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by
  let φ : ℝ → ℝ := fun t ↦ ‖g t‖ ^ 2 * ((t - ε) / ε)
  have hφ : ∀ t ∈ Icc 0 ε, DifferentiableAt ℝ φ t ∧
      |deriv φ t| ≤ 2 / ε * (‖g t‖ ^ 2 + b t ^ 2) := by
    intro t ht
    obtain ⟨g', hg', hb⟩ := h_deriv t ht
    have h : HasDerivAt φ (2 * inner ℝ (g t) g' * ((t - ε) / ε) + ‖g t‖ ^ 2 * (1 / ε)) t :=
      hg'.norm_sq.mul (((hasDerivAt_id t).sub_const ε).div_const ε)
    refine ⟨h.differentiableAt, ?_⟩
    rw [h.deriv]
    have h1 : |(t - ε) / ε| ≤ 1 / ε := by
      rw [abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hε.le
    have h2 : |inner ℝ (g t) g'| ≤ ‖g t‖ * b t :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
    have hb0 : 0 ≤ b t := (norm_nonneg _).trans hb
    -- `|(t-ε)/ε| ≤ 1` for the cross term and `ε ≤ 1` to compare
    have h1' : |(t - ε) / ε| ≤ 1 := by
      rw [abs_div, abs_of_pos hε, div_le_one hε]
      exact abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h3 : |2 * inner ℝ (g t) g' * ((t - ε) / ε)| ≤ ‖g t‖ ^ 2 + b t ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      calc 2 * |inner ℝ (g t) g'| * |(t - ε) / ε| ≤ 2 * (‖g t‖ * b t) * 1 := by gcongr
        _ ≤ ‖g t‖ ^ 2 + b t ^ 2 := by nlinarith [sq_nonneg (‖g t‖ - b t)]
    have h4 : ‖g t‖ ^ 2 + b t ^ 2 ≤ (‖g t‖ ^ 2 + b t ^ 2) / ε := by
      rw [le_div_iff₀ hε]
      exact mul_le_of_le_one_right (by positivity) hε_le
    have h5 : |‖g t‖ ^ 2 * (1 / ε)| ≤ (‖g t‖ ^ 2 + b t ^ 2) / ε := by
      rw [abs_of_nonneg (by positivity), mul_one_div]
      exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hε.le
    refine (abs_add_le _ _).trans ?_
    have h6 : 2 / ε * (‖g t‖ ^ 2 + b t ^ 2)
        = (‖g t‖ ^ 2 + b t ^ 2) / ε + (‖g t‖ ^ 2 + b t ^ 2) / ε := by ring
    rw [h6]
    exact add_le_add (h3.trans h4) h5
  have hle : ∫⁻ t in Icc 0 ε, ‖deriv φ t‖ₑ ≤
      ∫⁻ t : ℝ in Icc 0 ε, ENNReal.ofReal (2 / ε * (‖g t‖ ^ 2 + b t ^ 2)) := by
    refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hφ t ht).2
  refine le_trans ?_ hle
  by_cases htop : ∫⁻ t in Icc 0 ε, ‖deriv φ t‖ₑ = ⊤
  · rw [htop]; exact le_top
  have hint : IntervalIntegrable (deriv φ) volume 0 ε := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hε.le]
    exact ⟨(measurable_deriv φ).aestronglyMeasurable, lt_top_iff_ne_top.2 htop⟩
  have hftc : ∫ t in (0 : ℝ)..ε, deriv φ t = φ ε - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ (hφ t (by rwa [uIcc_of_le hε.le] at ht)).1.hasDerivAt) hint
  have hval : φ ε - φ 0 = ‖g 0‖ ^ 2 := by
    simp [φ, neg_div, div_self hε.ne']
  have h1 : ‖g 0‖ ^ 2 = ‖∫ t in Icc 0 ε, deriv φ t‖ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hε.le, hftc, hval,
      Real.norm_of_nonneg (sq_nonneg _)]
  rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _), h1, ofReal_norm_eq_enorm]
  exact enorm_integral_le_lintegral_enorm _

/-- The trace inequality integrated over a parameter. -/
lemma New.lintegral_sobolev_trace {Ω I L : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [Fintype L] [Fintype I] {g : ℝ → Ω → EuclideanSpace ℂ I}
    {h : L → ℝ → Ω → EuclideanSpace ℂ I} (hg : Measurable ↿g) (hh : ∀ l : L, Measurable ↿(h l))
    {ε Λ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ t ∈ Icc 0 ε, ∃ c : EuclideanSpace ℂ I,
      HasDerivAt (fun s : ℝ ↦ g s ω) c t ∧ ‖c‖ ≤ ∑ l : L, Λ * ‖h l t ω‖) :
    ∫⁻ ω : Ω, ‖g 0 ω‖ₑ ^ 2 ∂σ ≤ ∫⁻ t : ℝ in Icc 0 ε, ENNReal.ofReal (2 / ε) *
      (∫⁻ ω : Ω, ‖g t ω‖ₑ ^ 2 ∂σ +
        ENNReal.ofReal (card L * Λ ^ 2) * ∑ l : L, ∫⁻ ω : Ω, ‖h l t ω‖ₑ ^ 2 ∂σ) := by
  have hg1 : ∀ t, Measurable (g t) := fun t ↦ hg.comp measurable_prodMk_left
  have hh1 : ∀ l t, Measurable (h l t) := fun l t ↦ (hh l).comp measurable_prodMk_left
  have hsq : ∀ v : EuclideanSpace ℂ I, ENNReal.ofReal (‖v‖ ^ 2) = ‖v‖ₑ ^ 2 := fun v ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]
  -- the pointwise bound, with Cauchy–Schwarz over the letters
  have hpt : ∀ t ω, ENNReal.ofReal (2 / ε * (‖g t ω‖ ^ 2 + (∑ l, Λ * ‖h l t ω‖) ^ 2)) ≤
      ENNReal.ofReal (2 / ε) * (‖g t ω‖ₑ ^ 2 +
        ENNReal.ofReal (card L * Λ ^ 2) * ∑ l, ‖h l t ω‖ₑ ^ 2) := by
    intro t ω
    have hcs : (∑ l, Λ * ‖h l t ω‖) ^ 2 ≤ card L * Λ ^ 2 * ∑ l, ‖h l t ω‖ ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l ↦ Λ * ‖h l t ω‖)).trans_eq ?_
      simp only [mul_pow, ← Finset.mul_sum, Finset.card_univ]
      ring
    have hs : ENNReal.ofReal (∑ l, ‖h l t ω‖ ^ 2) = ∑ l, ‖h l t ω‖ₑ ^ 2 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      exact Finset.sum_congr rfl fun l _ ↦ hsq _
    rw [← hsq, ← hs, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (sq_nonneg _) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcs) (by positivity))
  calc ∫⁻ ω : Ω, ‖g 0 ω‖ₑ ^ 2 ∂σ
      ≤ ∫⁻ ω, (∫⁻ t in Icc 0 ε, ENNReal.ofReal (2 / ε) * (‖g t ω‖ₑ ^ 2 +
          ENNReal.ofReal (card L * Λ ^ 2) * ∑ l, ‖h l t ω‖ₑ ^ 2)) ∂σ :=
        lintegral_mono_ae (h_deriv.mono fun ω hω ↦
          (New.sobolev_trace hε hε_le hω).trans (lintegral_mono fun t ↦ hpt t ω))
    _ = ∫⁻ t in Icc 0 ε, ∫⁻ ω, ENNReal.ofReal (2 / ε) * (‖g t ω‖ₑ ^ 2 +
          ENNReal.ofReal (card L * Λ ^ 2) * ∑ l, ‖h l t ω‖ₑ ^ 2) ∂σ := by
        rw [lintegral_lintegral_swap (by fun_prop)]
    _ = _ := by
        refine lintegral_congr fun t ↦ ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum]
        exact fun l _ ↦ by fun_prop

/-- **Sobolev bound at a corner of a cube**, one coordinate at a time. -/
lemma New.sobolev_trace_cube {Ω I L D : Type*} [MeasurableSpace Ω] {σ : Measure Ω} [SFinite σ]
    [Fintype L] [Fintype I] [Fintype D] [DecidableEq D]
    (f : List L → (D → ℝ) → Ω → EuclideanSpace ℂ I) (h_meas : ∀ i : List L, Measurable ↿(f i))
    {ε Λ : ℝ} {K : ℝ≥0∞} (hε : 0 < ε) (hε_le : ε ≤ 1)
    (h_deriv : ∀ᵐ ω : Ω ∂σ, ∀ (i : List L) (d : D) (x : D → ℝ) (t : ℝ),
      update x d t ∈ Icc 0 (fun _ : D ↦ ε) →
      ∃ f' : EuclideanSpace ℂ I,
        HasDerivAt (fun s : ℝ ↦ f i (update x d s) ω) f' t ∧
        ‖f'‖ ≤ ∑ l : L, Λ * ‖f (l :: i) (update x d t) ω‖)
    (h_cube : ∀ i : List L, i.length ≤ card D →
      ∫⁻ x : D → ℝ in Icc 0 fun _ : D ↦ ε, ∫⁻ ω : Ω, ‖f i x ω‖ₑ ^ 2 ∂σ ≤ K) :
    ∫⁻ ω : Ω, ‖f [] 0 ω‖ₑ ^ 2 ∂σ ≤
      ENNReal.ofReal ((2 / ε * (1 + (card L * Λ) ^ 2)) ^ card D) * K := by
  set c : ℝ := 2 / ε * (1 + (card L * Λ) ^ 2) with hc
  let G : List L → (D → ℝ) → ℝ≥0∞ := fun i x ↦ ∫⁻ ω, ‖f i x ω‖ₑ ^ 2 ∂σ
  let μ : D → Measure ℝ := fun _ ↦ volume.restrict (Icc 0 ε)
  have hG : ∀ i, Measurable (G i) := fun i ↦ by fun_prop
  -- one coordinate: the trace inequality on the slice through `x`
  have hslice : ∀ (i : List L) (d : D) (x : D → ℝ), x ∈ Icc 0 (fun _ : D ↦ ε) → x d = 0 →
      G i x ≤ ∫⁻ t, ENNReal.ofReal (2 / ε) * (G i (update x d t) +
        ENNReal.ofReal (card L * Λ ^ 2) * ∑ l, G (l :: i) (update x d t)) ∂μ d := by
    intro i d x hx hxd
    have hcube : ∀ t ∈ Icc 0 ε, update x d t ∈ Icc 0 (fun _ : D ↦ ε) := fun t ht ↦
      ⟨le_update_iff.2 ⟨ht.1, fun j _ ↦ hx.1 j⟩, update_le_iff.2 ⟨ht.2, fun j _ ↦ hx.2 j⟩⟩
    have h0 : update x d 0 = x := update_eq_self_iff.2 hxd.symm
    have h := New.lintegral_sobolev_trace (σ := σ) (g := fun t ↦ f i (update x d t))
      (h := fun l t ↦ f (l :: i) (update x d t)) (by fun_prop) (fun l ↦ by fun_prop) (Λ := Λ)
      hε hε_le (h_deriv.mono fun ω hω t ht ↦ hω i d x t (hcube t ht))
    simpa only [G, μ, h0] using h
  have hind : ∀ (s : Finset D) (M : ℝ≥0∞),
      (∀ i : List L, i.length ≤ s.card → (∫⋯∫⁻_s, G i ∂μ) 0 ≤ M) →
      G [] 0 ≤ ENNReal.ofReal (c ^ s.card) * M := by
    intro s
    induction s using Finset.induction with
    | empty => intro M hM; simpa using hM [] (by simp)
    | insert d s hd ih =>
      intro M hM
      rw [Finset.card_insert_of_notMem hd] at hM ⊢
      rw [pow_succ, ENNReal.ofReal_mul (by positivity), mul_assoc]
      refine ih _ fun i hi ↦ ?_
      let H : List L → (D → ℝ) → ℝ≥0∞ := fun j x ↦ ∫⁻ t, G j (update x d t) ∂μ d
      have hH : ∀ j, Measurable (H j) := fun j ↦
        ((hG j).comp measurable_update').lintegral_prod_right'
      have hHM : ∀ j : List L, j.length ≤ s.card + 1 → (∫⋯∫⁻_s, H j ∂μ) 0 ≤ M := by
        intro j hj
        have h := hM j hj
        rwa [lmarginal_insert' _ (hG j) hd] at h
      have hmono : (∫⋯∫⁻_s, G i ∂μ) 0 ≤ (∫⋯∫⁻_s, fun x ↦ ENNReal.ofReal (2 / ε) *
          (H i x + ENNReal.ofReal (card L * Λ ^ 2) * ∑ l, H (l :: i) x) ∂μ) 0 := by
        simp only [lmarginal, μ, ← restrict_pi_pi]
        refine setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) fun y hy ↦ ?_
        have hx : updateFinset (0 : D → ℝ) s y ∈ Icc 0 (fun _ : D ↦ ε) := by
          have hz : ∀ j, updateFinset (0 : D → ℝ) s y j ∈ Icc 0 ε := by
            intro j
            by_cases hj : j ∈ s
            · simpa [updateFinset, hj] using hy ⟨j, hj⟩ (mem_univ _)
            · simp [updateFinset, hj, hε.le]
          exact ⟨fun j ↦ (hz j).1, fun j ↦ (hz j).2⟩
        have hxd : updateFinset (0 : D → ℝ) s y d = 0 := by simp [updateFinset, hd]
        refine (hslice i d _ hx hxd).trans_eq ?_
        have hGm : ∀ j : List L, Measurable fun t ↦ G j (update (updateFinset 0 s y) d t) :=
          fun j ↦ (hG j).comp (measurable_update _)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hGm i),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun l _ ↦ hGm _]
      have hsplit : (∫⋯∫⁻_s, fun x ↦ ENNReal.ofReal (2 / ε) *
          (H i x + ENNReal.ofReal (card L * Λ ^ 2) * ∑ l, H (l :: i) x) ∂μ) 0
          = ENNReal.ofReal (2 / ε) * ((∫⋯∫⁻_s, H i ∂μ) 0 +
            ENNReal.ofReal (card L * Λ ^ 2) * ∑ l, (∫⋯∫⁻_s, H (l :: i) ∂μ) 0) := by
        have hm : ∀ j, Measurable fun y : s → ℝ ↦ H j (updateFinset 0 s y) :=
          fun j ↦ (hH j).comp measurable_updateFinset
        simp only [lmarginal]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (hm i),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_finsetSum _ fun l _ ↦ hm _]
      refine hmono.trans (hsplit.trans_le ?_)
      have hsum : ∑ l, (∫⋯∫⁻_s, H (l :: i) ∂μ) 0 ≤ ∑ _l : L, M :=
        Finset.sum_le_sum fun l _ ↦ hHM _ (by simpa using Nat.succ_le_succ hi)
      have h1 : (∫⋯∫⁻_s, H i ∂μ) 0 ≤ M := hHM i (hi.trans (Nat.le_succ _))
      refine (mul_le_mul_right (add_le_add h1 (mul_le_mul_right hsum _)) _).trans_eq ?_
      have hcoef : ENNReal.ofReal c = ENNReal.ofReal (2 / ε) *
          (1 + ENNReal.ofReal (card L * Λ ^ 2) * card L) := by
        rw [← ENNReal.ofReal_natCast (card L), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
          ← ENNReal.ofReal_mul (by positivity), hc]
        congr 1
        ring
      rw [hcoef, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      ring
  refine hind Finset.univ K fun i hi ↦ ?_
  have h := h_cube i hi
  rw [volume_pi, ← pi_univ_Icc, restrict_pi_pi, lintegral_eq_lmarginal_univ 0] at h
  exact h

end SobolevChain
