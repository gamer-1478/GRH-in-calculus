import Lib.Analytic.EntireLFunction

/-!
# A Tauberian theorem with a power of the logarithm

Model: Gaussian smoothing and one rectangle. With `z = s - 1` and `g_σ` the Gaussian of width `σ`,
`∫₀^∞ R(v) g_σ(v - u) dv = (2π)⁻¹ ∫ Φ(2 + iτ) e^{zu + σ²z²/2} dτ`, `z = 2 + iτ`.
Cauchy's theorem moves the segment `|τ| ≤ T` to `re z = -l^{-A}`, where `e^{zu}` is small; the
Gaussian factor kills the horizontal sides and the tails. The Lipschitz bound removes the
smoothing. Here `σ = u^{-(B+1)}`, `T = u^{2B+4}`, `l = (2B+5) log u`.
-/

open Complex Filter MeasureTheory Metric Set Topology

open scoped Real

namespace New

/-- The Gaussian of standard deviation `σ`. -/
noncomputable def gaussKernel (σ w : ℝ) : ℝ := rexp (-w ^ 2 / (2 * σ ^ 2)) / (σ * √(2 * π))

/-- Exponential moments of the Gaussian, by completing the square. -/
lemma integrable_and_integral_gaussKernel_mul_exp {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    Integrable (fun w ↦ gaussKernel σ w * rexp (a * w)) ∧
      ∫ w, gaussKernel σ w * rexp (a * w) = rexp (a ^ 2 * σ ^ 2 / 2) := by
  set b : ℝ := 1 / (2 * σ ^ 2) with hb
  have hb0 : 0 < b := by positivity
  set c : ℝ := rexp (a ^ 2 * σ ^ 2 / 2) / (σ * √(2 * π)) with hc
  have square : (fun w ↦ gaussKernel σ w * rexp (a * w)) =
      fun w ↦ c * rexp (-b * (w - a * σ ^ 2) ^ 2) := by
    funext w
    have e : -w ^ 2 / (2 * σ ^ 2) + a * w =
        a ^ 2 * σ ^ 2 / 2 + -b * (w - a * σ ^ 2) ^ 2 := by
      rw [hb]; field_simp; ring
    rw [gaussKernel, hc, div_mul_eq_mul_div, ← Real.exp_add, e, Real.exp_add]
    ring
  have hint : Integrable fun w ↦ rexp (-b * (w - a * σ ^ 2) ^ 2) :=
    (integrable_exp_neg_mul_sq hb0).comp_sub_right _
  rw [square]
  refine ⟨hint.const_mul c, ?_⟩
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun w ↦ rexp (-b * w ^ 2)) (a * σ ^ 2), integral_gaussian]
  have hroot : √(π / b) = σ * √(2 * π) := by
    have e : π / b = σ ^ 2 * (2 * π) := by rw [hb]; field_simp
    rw [e, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have : 0 < σ * √(2 * π) := by positivity
  rw [hroot, hc, div_mul_cancel₀ _ this.ne']

/-- The mean distance from the centre is at most `4σ`. -/
lemma integrable_and_integral_gaussKernel_mul_abs_le {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun w ↦ gaussKernel σ w * |w|) ∧ ∫ w, gaussKernel σ w * |w| ≤ 4 * σ := by
  have hg0 (w : ℝ) : 0 ≤ gaussKernel σ w := by unfold gaussKernel; positivity
  obtain ⟨i1, v1⟩ := integrable_and_integral_gaussKernel_mul_exp hσ (1 / σ)
  obtain ⟨i2, v2⟩ := integrable_and_integral_gaussKernel_mul_exp hσ (-(1 / σ))
  have pointwise (w : ℝ) : gaussKernel σ w * |w| ≤
      σ * (gaussKernel σ w * rexp (1 / σ * w) + gaussKernel σ w * rexp (-(1 / σ) * w)) := by
    have h : |w / σ| ≤ rexp (1 / σ * w) + rexp (-(1 / σ) * w) := by
      have e1 : 1 / σ * w = w / σ := by ring
      have e2 : -(1 / σ) * w = -(w / σ) := by ring
      rw [e1, e2]
      refine abs_le.2 ⟨?_, ?_⟩
      · linarith [Real.add_one_le_exp (-(w / σ)), Real.exp_pos (w / σ)]
      · linarith [Real.add_one_le_exp (w / σ), Real.exp_pos (-(w / σ))]
    rw [abs_div, abs_of_pos hσ, div_le_iff₀' hσ] at h
    exact (mul_le_mul_of_nonneg_left h (hg0 w)).trans_eq (by ring)
  have major := (i1.add i2).const_mul σ
  have hint : Integrable fun w ↦ gaussKernel σ w * |w| := by
    refine major.mono' (by unfold gaussKernel; fun_prop) (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hg0 w) (abs_nonneg w))]
    exact pointwise w
  refine ⟨hint, (integral_mono hint major pointwise).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add i1 i2, v1, v2]
  have e : (1 / σ) ^ 2 * σ ^ 2 / 2 = 1 / 2 := by field_simp
  rw [neg_sq, e]
  have hhalf : rexp (1 / 2) ≤ 2 := by
    have h : rexp (1 / 2) * rexp (1 / 2) = rexp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
  nlinarith

/-- The Gaussian as a Fourier integral along the vertical line `re z = c`. -/
lemma gaussKernel_eq_integral_line {σ : ℝ} (hσ : 0 < σ) (c w : ℝ) :
    (gaussKernel σ w : ℂ) =
      (1 / (2 * π) : ℝ) * ∫ τ : ℝ, cexp ((σ : ℂ) ^ 2 * (c + τ * I) ^ 2 / 2 - (c + τ * I) * w) := by
  have hb : (-((σ : ℂ) ^ 2) / 2).re < 0 := by
    have e : -((σ : ℂ) ^ 2) / 2 = ((-(σ ^ 2) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e, ofReal_re]
    have := pow_pos hσ 2
    linarith
  have expand (τ : ℝ) : (σ : ℂ) ^ 2 * (c + τ * I) ^ 2 / 2 - (c + τ * I) * w =
      -((σ : ℂ) ^ 2) / 2 * τ ^ 2 + (I * ((σ : ℂ) ^ 2 * c - w)) * τ +
        ((σ : ℂ) ^ 2 * c ^ 2 / 2 - c * w) := by
    linear_combination ((σ : ℂ) ^ 2 * τ ^ 2 / 2) * I_sq
  simp only [expand]
  rw [integral_cexp_quadratic hb]
  have hσC : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 hσ.ne'
  have e1 : (π : ℂ) / -(-((σ : ℂ) ^ 2) / 2) = ((2 * π / σ ^ 2 : ℝ) : ℂ) := by
    push_cast; field_simp
  have e2 : (σ : ℂ) ^ 2 * c ^ 2 / 2 - c * w -
      (I * ((σ : ℂ) ^ 2 * c - w)) ^ 2 / (4 * (-((σ : ℂ) ^ 2) / 2)) =
      ((-w ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) := by
    rw [mul_pow, I_sq]; push_cast; field_simp; ring
  have e3 : ((2 * π / σ ^ 2 : ℝ) : ℂ) ^ (1 / 2 : ℂ) = ((√(2 * π) / σ : ℝ) : ℂ) := by
    have h : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h, ← ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  rw [e1, e2, e3, ← ofReal_exp, ← ofReal_mul, ← ofReal_mul, gaussKernel]
  congr 1
  have h2 : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  have h3 : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp
  linear_combination -h2

/-- Unit steps chain to a global Lipschitz bound on `[0, ∞)`. -/
lemma abs_sub_le_of_unit_steps {R : ℝ → ℝ} {L : ℝ}
    (h_step : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u)) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) : |R v - R u| ≤ L * |v - u| := by
  have chain : ∀ n : ℕ, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ a + (n + 1) → |R b - R a| ≤ L * (b - a) := by
    intro n
    induction n with
    | zero => exact fun a b ha hab hb ↦ h_step a b ha hab (by simpa using hb)
    | succ n ih =>
      intro a b ha hab hb
      rcases le_or_gt b (a + 1) with h | h
      · exact h_step a b ha hab h
      have h1 := h_step a (a + 1) ha (by linarith) le_rfl
      have h2 := ih (a + 1) b (by linarith) h.le (by push_cast at hb; linarith)
      have h3 := abs_sub_le (R b) (R (a + 1)) (R a)
      have e : L * (b - a) = L * (b - (a + 1)) + L * (a + 1 - a) := by ring
      linarith
  have ordered (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) : |R b - R a| ≤ L * (b - a) := by
    obtain ⟨n, hn⟩ := exists_nat_ge (b - a)
    exact chain n a b ha hab (by linarith)
  rcases le_total u v with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]; exact ordered u v hu h
  · rw [abs_sub_comm, abs_sub_comm v, abs_of_nonneg (sub_nonneg.2 h)]; exact ordered v u hv h

/-- Removing the smoothing: the Gaussian mean of `R` at `u ≥ 1` is close to `R u`. -/
lemma abs_gaussian_mean_sub_le {R : ℝ → ℝ} {L σ u : ℝ} (hR : Measurable R) (hL : 0 ≤ L)
    (h_lip : ∀ x : ℝ, 0 ≤ x → ∀ y : ℝ, 0 ≤ y → |R y - R x| ≤ L * |y - x|)
    (hσ : 0 < σ) (hu : 1 ≤ u) :
    |(∫ v in Ioi (0 : ℝ), R v * gaussKernel σ (v - u)) - R u| ≤ (|R 0| + L) * (4 * σ) := by
  set K := |R 0| + L with hK
  have hK0 : 0 ≤ K := add_nonneg (abs_nonneg _) hL
  have hg0 (w : ℝ) : 0 ≤ gaussKernel σ w := by unfold gaussKernel; positivity
  set P : ℝ → ℝ := (Ioi 0).indicator R with hP
  have near (v : ℝ) : |P v - R u| ≤ K * |v - u| := by
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · rw [hP, indicator_of_mem hv]
      refine (h_lip u (by linarith) v (le_of_lt hv)).trans ?_
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (abs_nonneg _)
    · rw [hP, indicator_of_notMem hv, zero_sub, abs_neg]
      have hv0 : v ≤ 0 := not_lt.1 hv
      have h1 : |R u| ≤ |R 0| + L * u := by
        have h := h_lip 0 le_rfl u (by linarith)
        rw [sub_zero, abs_of_nonneg (by linarith : 0 ≤ u)] at h
        linarith [abs_sub_abs_le_abs_sub (R u) (R 0)]
      have h2 : u ≤ |v - u| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      have h3 : |R 0| + L * u ≤ K * u := by
        rw [hK]; nlinarith [abs_nonneg (R 0)]
      exact h1.trans (h3.trans (mul_le_mul_of_nonneg_left h2 hK0))
  obtain ⟨mass_int, mass⟩ := integrable_and_integral_gaussKernel_mul_exp hσ 0
  simp at mass_int mass
  obtain ⟨abs_int, abs_le'⟩ := integrable_and_integral_gaussKernel_mul_abs_le hσ
  have major : Integrable fun v ↦ K * (gaussKernel σ (v - u) * |v - u|) :=
    (abs_int.comp_sub_right u).const_mul K
  have bound (v : ℝ) : ‖(P v - R u) * gaussKernel σ (v - u)‖ ≤
      K * (gaussKernel σ (v - u) * |v - u|) := by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (hg0 _)]
    exact (mul_le_mul_of_nonneg_right (near v) (hg0 _)).trans_eq (by ring)
  have diff_int : Integrable fun v ↦ (P v - R u) * gaussKernel σ (v - u) := by
    refine major.mono' ?_ (Eventually.of_forall bound)
    have : Measurable P := hR.indicator measurableSet_Ioi
    unfold gaussKernel; fun_prop
  have const_int : Integrable fun v ↦ R u * gaussKernel σ (v - u) :=
    (mass_int.comp_sub_right u).const_mul _
  have eqn : (∫ v in Ioi (0 : ℝ), R v * gaussKernel σ (v - u)) - R u =
      ∫ v, (P v - R u) * gaussKernel σ (v - u) := by
    have h1 : (∫ v in Ioi (0 : ℝ), R v * gaussKernel σ (v - u)) =
        ∫ v, P v * gaussKernel σ (v - u) := by
      rw [← integral_indicator measurableSet_Ioi]
      congr 1; funext v
      rw [hP, indicator_mul_left]
    have h2 : ∫ v, R u * gaussKernel σ (v - u) = R u := by
      rw [integral_const_mul, integral_sub_right_eq_self (gaussKernel σ) u, mass, mul_one]
    have h3 : Integrable fun v ↦ P v * gaussKernel σ (v - u) :=
      (diff_int.add const_int).congr (Eventually.of_forall fun v ↦ by
        simp only [Pi.add_apply]; ring)
    rw [h1]
    nth_rewrite 1 [← h2]
    rw [← integral_sub h3 const_int]
    congr 1; funext v; ring
  rw [eqn, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le major (Eventually.of_forall bound)).trans ?_
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun w ↦ gaussKernel σ w * |w|) u]
  exact mul_le_mul_of_nonneg_left abs_le' hK0

/-- The growth assumptions used below: for large `u`, with `l = c log u`. -/
lemma eventually_log_pow_le_and_pow_le_exp_sqrt (c : ℝ) (A j : ℕ) : ∀ᶠ u : ℝ in atTop,
    (c * u.log) ^ (2 * A) ≤ u ∧ u ^ j ≤ rexp (√u) := by
  have h_log : (fun u : ℝ ↦ (c * u.log) ^ (2 * A)) =o[atTop] id := by
    simpa [mul_pow] using
      (Real.isLittleO_pow_log_id_atTop (n := 2 * A)).const_mul_left (c ^ (2 * A))
  have h_exp : ∀ᶠ t : ℝ in atTop, t ^ (2 * j) * rexp (-t) < 1 :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * j)).eventually_lt_const one_pos
  filter_upwards [h_log.eventuallyLE, Real.tendsto_sqrt_atTop.eventually h_exp,
    eventually_ge_atTop 0] with u h1 h2 hu
  refine ⟨(le_abs_self _).trans (h1.trans_eq (abs_of_nonneg hu)), ?_⟩
  rw [pow_mul, Real.sq_sqrt hu, Real.exp_neg, ← div_eq_mul_inv,
    div_lt_one (Real.exp_pos _)] at h2
  exact h2.le

set_option maxHeartbeats 16000000 in
/-- **Tauberian theorem.** -/
theorem eventually_abs_le_inv_pow_of_transform {R : ℝ → ℝ} {F : ℂ → ℂ} {L : ℝ} (hR : Measurable R)
    (h_lip : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ u + 1 → |R v - R u| ≤ L * (v - u))
    (h_transform : ∀ s : ℂ, 2 < s.re →
      (F s - F 1) / (s - 1) = ∫ v in Ioi (0 : ℝ), R v * cexp ((1 - s) * v)) {A : ℕ}
    (hF : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ A ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A) (B : ℕ) :
    ∀ᶠ u : ℝ in atTop, |R u| ≤ 1 / u ^ B := by
  have hL : 0 ≤ L := by
    have := (abs_nonneg _).trans (h_lip 0 1 le_rfl zero_le_one (by simp))
    simpa using this
  have lip := fun x (hx : (0 : ℝ) ≤ x) y (hy : (0 : ℝ) ≤ y) ↦ abs_sub_le_of_unit_steps h_lip hx hy
  set K := |R 0| + L with hK
  have hK0 : 0 ≤ K := add_nonneg (abs_nonneg _) hL
  have R_le (v : ℝ) (hv : 0 ≤ v) : |R v| ≤ K * rexp v := by
    have h := lip 0 le_rfl v hv
    rw [sub_zero, abs_of_nonneg hv] at h
    have h2 : |R v| ≤ K * (v + 1) := by
      rw [hK]
      nlinarith [abs_sub_abs_le_abs_sub (R v) (R 0), abs_nonneg (R 0)]
    exact h2.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) hK0)
  have weight_int : IntegrableOn (fun v : ℝ ↦ |R v| * rexp (-2 * v)) (Ioi 0) ∧
      ∫ v in Ioi (0 : ℝ), |R v| * rexp (-2 * v) ≤ K := by
    have major : IntegrableOn (fun v : ℝ ↦ K * rexp (-1 * v)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul K
    have le : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), |R v| * rexp (-2 * v) ≤ K * rexp (-1 * v) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
      refine (mul_le_mul_of_nonneg_right (R_le v hv.le) (Real.exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← Real.exp_add]; ring_nf
    have int : IntegrableOn (fun v : ℝ ↦ |R v| * rexp (-2 * v)) (Ioi 0) := by
      refine major.mono' (by fun_prop) (le.mono fun v hv ↦ ?_)
      rwa [Real.norm_of_nonneg (by positivity)]
    refine ⟨int, (integral_mono_ae int major le).trans_eq ?_⟩
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0)]
    simp
  have h_log : Tendsto (fun u : ℝ ↦ (2 * B + 5 : ℕ) * u.log) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  filter_upwards [h_log.eventually hF, h_log.eventually_ge_atTop 1,
    eventually_ge_atTop (20 + 8 * K), eventually_ge_atTop 16,
    eventually_log_pow_le_and_pow_le_exp_sqrt (2 * B + 5 : ℕ) A (3 * B + 7)]
    with u hFl hl1 huK hu16 ⟨hlog_pow, hpow_exp⟩
  set l : ℝ := (2 * B + 5 : ℕ) * u.log with l_def
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  set σ : ℝ := 1 / u ^ (B + 1) with hσ_def
  have hσ : 0 < σ := by positivity
  have hσ1 : σ ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hu1) (by positivity)
  set T : ℝ := u ^ (2 * B + 4) with hT_def
  have hT1 : 1 ≤ T := one_le_pow₀ hu1
  set η : ℝ := 1 / l ^ A with hη_def
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hl1) (by positivity)
  have hexpl : rexp l = u * T := by
    rw [l_def, Real.exp_nat_mul, Real.exp_log hu0, hT_def, ← pow_succ']
  have h3T : T + 3 ≤ rexp l := by
    rw [hexpl]; nlinarith
  -- the three small quantities
  have hσT : 3 * u + 2 ≤ σ ^ 2 * T ^ 2 / 4 := by
    have h1 : u ^ 2 ≤ σ ^ 2 * T ^ 2 := by
      have e : σ * T = u ^ (B + 3) := by
        rw [hσ_def, hT_def, show 2 * B + 4 = (B + 1) + (B + 3) by omega, pow_add]
        field_simp
        ring
      rw [← mul_pow, e]
      exact pow_le_pow_left₀ hu0.le (le_self_pow₀ hu1 (by omega)) 2
    nlinarith
  have decay_sqrt : rexp (-√u) ≤ 1 / u ^ (3 * B + 7) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (pow_pos hu0 _) hpow_exp
  have decay : rexp (-u) ≤ 1 / u ^ (3 * B + 7) := by
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) decay_sqrt
    rw [Real.sqrt_le_left hu0.le]; nlinarith
  have left_decay : rexp (-(η * u)) ≤ 1 / u ^ (3 * B + 7) := by
    refine le_trans (Real.exp_le_exp.2 (neg_le_neg ?_)) decay_sqrt
    have h1 : l ^ A ≤ √u := Real.le_sqrt_of_sq_le (by rwa [← pow_mul, mul_comm])
    have h2 : 0 < l ^ A := by positivity
    rw [hη_def, one_div_mul_eq_div, le_div_iff₀ h2]
    calc √u * l ^ A ≤ √u * √u := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = u := Real.mul_self_sqrt hu0.le
  have absorb (k : ℕ) (hk : k + (B + 1) ≤ 3 * B + 7) :
      u ^ k * (1 / u ^ (3 * B + 7)) ≤ 1 / u ^ (B + 1) := by
    rw [mul_one_div, div_le_div_iff₀ (pow_pos hu0 _) (pow_pos hu0 _), one_mul, ← pow_add]
    exact pow_le_pow_right₀ hu1 hk
  -- the integrand on the `z`-plane
  set H : ℂ → ℂ := fun z ↦ dslope F 1 (1 + z) * cexp (z * u + (σ : ℂ) ^ 2 * z ^ 2 / 2) with hH
  have norm_exp_part (x y : ℝ) : ‖cexp (((x : ℂ) + y * I) * u + (σ : ℂ) ^ 2 *
      ((x : ℂ) + y * I) ^ 2 / 2)‖ = rexp (x * u + σ ^ 2 * (x ^ 2 - y ^ 2) / 2) := by
    rw [norm_exp]
    congr 1
    have e : ((x : ℂ) + y * I) * u + (σ : ℂ) ^ 2 * ((x : ℂ) + y * I) ^ 2 / 2 =
        ((x * u + σ ^ 2 * (x ^ 2 - y ^ 2) / 2 : ℝ) : ℂ) + ((y * u + σ ^ 2 * x * y : ℝ) : ℂ) * I := by
      push_cast
      linear_combination ((σ : ℂ) ^ 2 * y ^ 2 / 2) * I_sq
    rw [e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  set D : Set ℂ := {s | 1 - η ≤ s.re ∧ ‖s‖ ≤ T + 3} with hD
  have hFD (s : ℂ) (hs : s ∈ D) : DifferentiableAt ℂ F s ∧ ‖F s‖ ≤ l ^ A :=
    hFl s hs.1 (hs.2.trans h3T)
  have h1D : (1 : ℂ) ∈ D := ⟨by simp; linarith, by simp; linarith⟩
  have D_nhds : D ∈ 𝓝 (1 : ℂ) := by
    have h1 : ∀ᶠ s : ℂ in 𝓝 1, 1 - η < s.re :=
      Complex.continuous_re.continuousAt.eventually_const_lt (by simp; linarith)
    have h2 : ∀ᶠ s : ℂ in 𝓝 1, ‖s‖ < T + 3 :=
      continuous_norm.continuousAt.eventually_lt_const (by simp; linarith)
    filter_upwards [h1, h2] with s a b using ⟨a.le, b.le⟩
  have slope_diff : DifferentiableOn ℂ (dslope F 1) D :=
    (differentiableOn_dslope D_nhds).2 fun s hs ↦ (hFD s hs).1.differentiableWithinAt
  have rect_mem (x y : ℝ) (hx : x ∈ Icc (-η) 2) (hy : y ∈ Icc (-T) T) :
      1 + ((x : ℂ) + y * I) ∈ D := by
    refine ⟨by simp; linarith [hx.1], ?_⟩
    have h1 : |x| ≤ 2 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
    have h2 : |y| ≤ T := abs_le.2 hy
    have h3 := norm_add_le (1 : ℂ) ((x : ℂ) + y * I)
    have h4 := norm_add_le (x : ℂ) ((y : ℂ) * I)
    rw [norm_one] at h3
    rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs] at h4
    linarith
  have slope_le (x y : ℝ) (hx : x ∈ Icc (-η) 2) (hy : y ∈ Icc (-T) T)
      (hz : η ≤ ‖(x : ℂ) + y * I‖) : ‖dslope F 1 (1 + ((x : ℂ) + y * I))‖ ≤ 2 * u := by
    set z : ℂ := (x : ℂ) + y * I
    have hs := rect_mem x y hx hy
    have h1 : z * dslope F 1 (1 + z) = F (1 + z) - F 1 := by
      have h := sub_smul_dslope F 1 (1 + z)
      rwa [add_sub_cancel_left, smul_eq_mul] at h
    have h2 : η * ‖dslope F 1 (1 + z)‖ ≤ 2 * l ^ A := by
      refine (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans ?_
      rw [← norm_mul, h1, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hFD _ hs).2 (hFD 1 h1D).2)
    have h3 : 2 * l ^ A / η = 2 * l ^ (2 * A) := by
      rw [hη_def, two_mul A, pow_add]; field_simp
    have h4 : ‖dslope F 1 (1 + z)‖ ≤ 2 * l ^ A / η := (le_div_iff₀' hη).2 h2
    rw [h3] at h4
    linarith
  have H_le (x y : ℝ) (hx : x ∈ Icc (-η) 2) (hy : y ∈ Icc (-T) T)
      (hz : η ≤ ‖(x : ℂ) + y * I‖) :
      ‖H (x + y * I)‖ ≤ 2 * u * rexp (x * u + σ ^ 2 * (x ^ 2 - y ^ 2) / 2) := by
    rw [hH]
    dsimp only
    rw [norm_mul, norm_exp_part]
    exact mul_le_mul_of_nonneg_right (slope_le x y hx hy hz) (Real.exp_pos _).le
  -- left side of the rectangle
  have left : ‖∫ y in -T..T, H (((-η : ℝ) : ℂ) + y * I)‖ ≤ 8 * (1 / u ^ (B + 1)) := by
    have h : ∀ y ∈ uIoc (-T) T, ‖H (((-η : ℝ) : ℂ) + y * I)‖ ≤ 4 * u * rexp (-(η * u)) := by
      intro y hy
      rw [uIoc_of_le (by linarith)] at hy
      have hz : η ≤ ‖((-η : ℝ) : ℂ) + y * I‖ := by
        have h := abs_re_le_norm (((-η : ℝ) : ℂ) + y * I)
        simpa [abs_of_pos hη] using h
      refine (H_le (-η) y ⟨le_rfl, by linarith⟩ (Ioc_subset_Icc_self hy) hz).trans ?_
      have he : rexp (-η * u + σ ^ 2 * ((-η) ^ 2 - y ^ 2) / 2) ≤ 2 * rexp (-(η * u)) := by
        have h1 : σ ^ 2 * ((-η) ^ 2 - y ^ 2) / 2 ≤ 1 / 2 := by
          have ha : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
          have hb : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
          nlinarith [mul_le_mul ha hb (sq_nonneg η) zero_le_one,
            mul_nonneg (sq_nonneg σ) (sq_nonneg y)]
        have h2 : rexp (1 / 2) ≤ 2 := by
          have h : rexp (1 / 2) * rexp (1 / 2) = rexp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_one_lt_three, Real.exp_pos (1 / 2)]
        rw [Real.exp_add, neg_mul, mul_comm 2]
        exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 h1).trans h2) (Real.exp_pos _).le
      exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    calc 4 * u * rexp (-(η * u)) * (T + T) = 8 * (u ^ (2 * B + 5) * rexp (-(η * u))) := by
          rw [hT_def]; ring
      _ ≤ 8 * (u ^ (2 * B + 5) * (1 / u ^ (3 * B + 7))) := by gcongr
      _ ≤ 8 * (1 / u ^ (B + 1)) := by gcongr; exact absorb _ (by omega)
  -- horizontal sides
  have side (y : ℝ) (hy : |y| = T) : ‖∫ x in -η..2, H (x + y * I)‖ ≤ 6 * (1 / u ^ (B + 1)) := by
    have h : ∀ x ∈ uIoc (-η) 2, ‖H (x + y * I)‖ ≤ 2 * u * rexp (-u) := by
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      have hz : η ≤ ‖(x : ℂ) + y * I‖ := by
        have h := abs_im_le_norm ((x : ℂ) + y * I)
        simp [hy] at h
        linarith
      refine (H_le x y (Ioc_subset_Icc_self hx) (abs_le.1 hy.le) hz).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have hy2 : y ^ 2 = T ^ 2 := by rw [← sq_abs, hy]
      have hx2 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
      have ha : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
      have h1 : σ ^ 2 * x ^ 2 ≤ 4 := by
        nlinarith [mul_le_mul ha hx2 (sq_nonneg x) zero_le_one]
      have h2 : x * u ≤ 2 * u := mul_le_mul_of_nonneg_right hx.2 hu0.le
      have h3 : 0 ≤ σ ^ 2 * T ^ 2 := by positivity
      rw [hy2, mul_sub]
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le_const h).trans ?_
    rw [sub_neg_eq_add, abs_of_nonneg (by linarith)]
    calc 2 * u * rexp (-u) * (2 + η) ≤ 2 * u * rexp (-u) * 3 := by gcongr; linarith
      _ = 6 * (u ^ 1 * rexp (-u)) := by ring
      _ ≤ 6 * (u ^ 1 * (1 / u ^ (3 * B + 7))) := by gcongr
      _ ≤ 6 * (1 / u ^ (B + 1)) := by gcongr; exact absorb _ (by omega)
  -- Cauchy's theorem on the rectangle
  have H_diff : DifferentiableOn ℂ H (uIcc (-η) 2 ×ℂ uIcc (-T) T) := by
    clear_value H D η T σ l K
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    have hzD : 1 + z ∈ D := by
      have h := rect_mem z.re z.im hz.1 hz.2
      rwa [re_add_im] at h
    have inner : DifferentiableWithinAt ℂ (fun z ↦ dslope F 1 (1 + z))
        (uIcc (-η) 2 ×ℂ uIcc (-T) T) z := by
      refine (slope_diff _ hzD).comp z (by fun_prop) fun w hw ↦ ?_
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hw
      have h := rect_mem w.re w.im hw.1 hw.2
      rwa [re_add_im] at h
    have hexp : DifferentiableWithinAt ℂ (fun z : ℂ ↦ cexp (z * u + (σ : ℂ) ^ 2 * z ^ 2 / 2))
        (uIcc (-η) 2 ×ℂ uIcc (-T) T) z := by fun_prop
    rw [hH]
    exact inner.mul hexp
  have rect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
    ⟨-η, -T⟩ ⟨2, T⟩ H_diff
  dsimp only at rect
  have right : ‖∫ y in -T..T, H (((2 : ℝ) : ℂ) + y * I)‖ ≤ 20 * (1 / u ^ (B + 1)) := by
    set P := ∫ x in -η..2, H (x + ((-T : ℝ) : ℂ) * I)
    set Q := ∫ x in -η..2, H (x + (T : ℂ) * I)
    set V := ∫ y in -T..T, H (((2 : ℝ) : ℂ) + y * I)
    set W := ∫ y in -T..T, H (((-η : ℝ) : ℂ) + y * I)
    have e : I • V = I • W + (Q - P) := by linear_combination rect
    have h : ‖V‖ ≤ ‖W‖ + (‖Q‖ + ‖P‖) := by
      have h1 := norm_add_le (I • W) (Q - P)
      have h2 := norm_sub_le Q P
      rw [← e, norm_smul, norm_smul, norm_I, one_mul, one_mul] at h1
      linarith
    have hP : ‖P‖ ≤ 6 * (1 / u ^ (B + 1)) := side (-T) (by rw [abs_neg, abs_of_nonneg (by linarith)])
    have hQ : ‖Q‖ ≤ 6 * (1 / u ^ (B + 1)) := side T (abs_of_nonneg (by linarith))
    linarith
  -- the Fourier representation of the smoothed function
  set z : ℝ → ℂ := fun τ ↦ ((2 : ℝ) : ℂ) + τ * I with hz_def
  set Φ : ℂ → ℂ := fun w ↦ ∫ v in Ioi (0 : ℝ), R v * cexp (-w * v) with hΦ
  set G : ℝ → ℝ → ℂ := fun v τ ↦
    R v * cexp ((σ : ℂ) ^ 2 * z τ ^ 2 / 2 - z τ * ((v - u : ℝ) : ℂ)) with hG
  have norm_G (v τ : ℝ) : ‖G v τ‖ =
      (|R v| * rexp (-2 * v)) * (rexp (2 * u + 2 * σ ^ 2) * rexp (-(σ ^ 2 / 2) * τ ^ 2)) := by
    have e : (σ : ℂ) ^ 2 * z τ ^ 2 / 2 - z τ * ((v - u : ℝ) : ℂ) =
        ((σ ^ 2 * (4 - τ ^ 2) / 2 - 2 * (v - u) : ℝ) : ℂ) +
          ((2 * σ ^ 2 * τ - τ * (v - u) : ℝ) : ℂ) * I := by
      simp only [hz_def]
      push_cast
      linear_combination ((σ : ℂ) ^ 2 * τ ^ 2 / 2) * I_sq
    have hre : ((σ : ℂ) ^ 2 * z τ ^ 2 / 2 - z τ * ((v - u : ℝ) : ℂ)).re =
        -2 * v + (2 * u + 2 * σ ^ 2) + -(σ ^ 2 / 2) * τ ^ 2 := by
      rw [e, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      ring
    simp only [hG]
    rw [norm_mul, norm_real, Real.norm_eq_abs, norm_exp, hre, Real.exp_add, Real.exp_add]
    ring
  have gauss_int : Integrable fun τ : ℝ ↦
      rexp (2 * u + 2 * σ ^ 2) * rexp (-(σ ^ 2 / 2) * τ ^ 2) :=
    (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  have G_int : Integrable (Function.uncurry G) ((volume.restrict (Ioi 0)).prod volume) := by
    refine (weight_int.1.mul_prod gauss_int).mono' ?_ (Eventually.of_forall fun p ↦ (norm_G _ _).le)
    have : Measurable (Function.uncurry G) := by
      simp only [hG, hz_def, Function.uncurry_def]; fun_prop
    exact this.aestronglyMeasurable
  have inner_eq (τ : ℝ) : ∫ v in Ioi (0 : ℝ), G v τ =
      Φ (z τ) * cexp (z τ * u + (σ : ℂ) ^ 2 * z τ ^ 2 / 2) := by
    rw [hΦ]
    dsimp only
    rw [← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp only [hG]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  set V : ℝ → ℂ := fun τ ↦ Φ (z τ) * cexp (z τ * u + (σ : ℂ) ^ 2 * z τ ^ 2 / 2) with hV
  have V_int : Integrable V :=
    G_int.integral_prod_right.congr (Eventually.of_forall inner_eq)
  have representation :
      ((∫ v in Ioi (0 : ℝ), R v * gaussKernel σ (v - u) : ℝ) : ℂ) =
        (1 / (2 * π) : ℝ) * ∫ τ, V τ := by
    have h1 (v : ℝ) : ((R v * gaussKernel σ (v - u) : ℝ) : ℂ) =
        (1 / (2 * π) : ℝ) * ∫ τ, G v τ := by
      rw [ofReal_mul, gaussKernel_eq_integral_line hσ 2 (v - u)]
      simp only [hG, hz_def, integral_const_mul]
      ring
    rw [← integral_complex_ofReal]
    simp only [h1]
    rw [integral_const_mul, integral_integral_swap G_int]
    simp only [inner_eq, hV]
  have V_norm (τ : ℝ) : ‖V τ‖ ≤
      K * (rexp (2 * u + 2 * σ ^ 2) * rexp (-(σ ^ 2 / 2) * τ ^ 2)) := by
    rw [hV]
    dsimp only
    rw [← inner_eq]
    refine (norm_integral_le_of_norm_le
      (weight_int.1.mul_const (rexp (2 * u + 2 * σ ^ 2) * rexp (-(σ ^ 2 / 2) * τ ^ 2)))
      (Eventually.of_forall fun v ↦ (norm_G v τ).le)).trans ?_
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right weight_int.2 (by positivity)
  -- the central segment
  have central : ∫ τ in Ioc (-T) T, V τ = ∫ y in -T..T, H (((2 : ℝ) : ℂ) + y * I) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
    have hre : (z τ).re = 2 := by simp [hz_def]
    have hs : 2 < (1 + z τ).re := by rw [add_re, one_re, hre]; norm_num
    have hs1 : 1 + z τ ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
    have hslope : dslope F 1 (1 + z τ) = Φ (z τ) := by
      rw [dslope_of_ne _ hs1, slope_def_field, h_transform _ hs, hΦ]
      dsimp only
      rw [show (1 : ℂ) - (1 + z τ) = -z τ by ring]
    change Φ (z τ) * _ = dslope F 1 (1 + z τ) * _
    rw [hslope]
  -- the two tails
  have tails : ‖∫ τ in (Ioc (-T) T)ᶜ, V τ‖ ≤ 4 * K * (1 / u ^ (B + 1)) := by
    set c : ℝ := K * (rexp (2 * u + 2 * σ ^ 2) * rexp (-(σ ^ 2 * T ^ 2 / 4))) with hc
    have major : Integrable fun τ : ℝ ↦ c * rexp (-(σ ^ 2 / 4) * τ ^ 2) :=
      (integrable_exp_neg_mul_sq (by positivity)).const_mul c
    have bound : ∀ᵐ τ ∂volume.restrict (Ioc (-T) T)ᶜ,
        ‖V τ‖ ≤ c * rexp (-(σ ^ 2 / 4) * τ ^ 2) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc.compl fun τ hτ ↦ (V_norm τ).trans ?_
      have hτT : T ^ 2 ≤ τ ^ 2 := by
        rw [mem_compl_iff, mem_Ioc, not_and_or, not_lt, not_le] at hτ
        rcases hτ with h | h <;> nlinarith
      have h : rexp (-(σ ^ 2 / 2) * τ ^ 2) ≤
          rexp (-(σ ^ 2 * T ^ 2 / 4)) * rexp (-(σ ^ 2 / 4) * τ ^ 2) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_left hτT (sq_nonneg σ)]
      rw [hc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
        hK0).trans_eq (by ring)
    refine (norm_integral_le_of_norm_le major.restrict bound).trans ?_
    refine (setIntegral_le_integral major (Eventually.of_forall fun τ ↦ by positivity)).trans ?_
    rw [integral_const_mul, integral_gaussian]
    have hroot : √(π / (σ ^ 2 / 4)) ≤ 4 / σ := by
      rw [Real.sqrt_le_left (by positivity), div_pow (4 : ℝ) σ 2,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_lt_four, sq_nonneg σ]
    have hexp : rexp (2 * u + 2 * σ ^ 2) * rexp (-(σ ^ 2 * T ^ 2 / 4)) ≤ rexp (-u) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have : σ ^ 2 ≤ 1 := pow_le_one₀ hσ.le hσ1
      linarith
    calc c * √(π / (σ ^ 2 / 4)) ≤ K * rexp (-u) * (4 / σ) := by
          rw [hc]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp hK0) hroot (Real.sqrt_nonneg _)
            (by positivity)
      _ = 4 * K * (u ^ (B + 1) * rexp (-u)) := by rw [hσ_def]; field_simp
      _ ≤ 4 * K * (u ^ (B + 1) * (1 / u ^ (3 * B + 7))) := by gcongr
      _ ≤ 4 * K * (1 / u ^ (B + 1)) := by gcongr; exact absorb _ (by omega)
  have smooth_le : |∫ v in Ioi (0 : ℝ), R v * gaussKernel σ (v - u)| ≤
      (20 + 4 * K) * (1 / u ^ (B + 1)) := by
    have hπ : ‖((1 / (2 * π) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    have htot : ‖∫ τ, V τ‖ ≤ (20 + 4 * K) * (1 / u ^ (B + 1)) := by
      rw [← integral_add_compl (measurableSet_Ioc (a := -T) (b := T)) V_int, central]
      refine (norm_add_le _ _).trans ?_
      linarith
    rw [← Real.norm_eq_abs, ← norm_real, representation, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hπ).trans htot
  have unsmooth := abs_gaussian_mean_sub_le hR hL lip hσ hu1
  have final : |R u| ≤ (20 + 8 * K) * (1 / u ^ (B + 1)) := by
    have h := abs_sub_abs_le_abs_sub (R u) (∫ v in Ioi (0 : ℝ), R v * gaussKernel σ (v - u))
    rw [abs_sub_comm (R u)] at h
    have e : (|R 0| + L) * (4 * σ) = 4 * K * (1 / u ^ (B + 1)) := by rw [hσ_def, hK]; ring
    linarith
  refine final.trans ?_
  rw [mul_one_div, div_le_div_iff₀ (pow_pos hu0 _) (pow_pos hu0 _), one_mul, pow_succ']
  exact mul_le_mul_of_nonneg_right huK (pow_pos hu0 _).le

end New
