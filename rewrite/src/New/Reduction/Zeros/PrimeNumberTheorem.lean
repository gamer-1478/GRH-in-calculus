import Lib.Analytic.PrimeNumberTheorem.Tauberian
import Lib.Analytic.PrimeNumberTheorem.ZeroFreeRegion
import New.Reduction.Zeros.PrimeError

/-!
# The prime number theorem for the remainders `R_q`

Model: areas under step functions. `∫₁^y (∑_{n ≤ t} λ(n)) t⁻² dt` is a finite sum of areas, one
per jump; the slow variation of `R_q` follows directly from the `1`-Lipschitz bound for positive
parts, without integration. Decay comes from a Tauberian theorem for the Laplace transform.
-/

open ArithmeticFunction.vonMangoldt Complex Filter Finset MeasureTheory Nat Real Topology

namespace New

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

/-- Chebyshev: `∑_{n ≤ z} Λ(n) ≤ 6 z`. -/
lemma sum_Icc_vonMangoldt_le_six_mul {z : ℝ} (hz : 0 ≤ z) : ∑ n ∈ Icc 0 ⌊z⌋₊, Λ n ≤ 6 * z := by
  have h4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]
  rw [← Chebyshev.psi_eq_sum_Icc]
  exact (Chebyshev.psi_le_const_mul_self hz).trans (mul_le_mul_of_nonneg_right (by linarith) hz)

variable (d q) in
/-- `E(t) = ∑_{n ≤ t} λ(n) - t / φ(q)`. -/
noncomputable def countError (t : ℝ) : ℝ := ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n - t / φ q

omit [NeZero q] in
/-- The height of the step function: `0 ≤ ∑_{n ∈ [a, t]} λ(n) ≤ 12 t`. -/
lemma sum_lambdaKResidueClass_mem_Icc (a : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ n ∈ Icc a ⌊t⌋₊, lambdaKResidueClass d q n ∈ Set.Icc 0 (12 * t) := by
  refine ⟨sum_nonneg fun n _ ↦ lambdaKResidueClass_nonneg d q n, ?_⟩
  have h1 : ∑ n ∈ Icc a ⌊t⌋₊, lambdaKResidueClass d q n ≤ ∑ n ∈ Icc 0 ⌊t⌋₊, 2 * Λ n :=
    (sum_le_sum fun n _ ↦ lambdaKResidueClass_le_two_mul_vonMangoldt n).trans
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_left (Nat.zero_le a))
        fun _ _ _ ↦ mul_nonneg zero_le_two ArithmeticFunction.vonMangoldt_nonneg)
  rw [← mul_sum] at h1
  linarith [sum_Icc_vonMangoldt_le_six_mul ht]

lemma abs_countError_le {t : ℝ} (ht : 0 ≤ t) : |countError d q t| ≤ 13 * t := by
  obtain ⟨h0, h12⟩ := sum_lambdaKResidueClass_mem_Icc (d := d) (q := q) 0 ht
  have hφ : t / φ q ≤ t := div_le_self ht (mod_cast totient_pos.2 (NeZero.pos q))
  have hφ0 : (0 : ℝ) ≤ t / φ q := by positivity
  rw [countError, abs_le]
  constructor <;> linarith

/-- A monotone step function times `t⁻²` is integrable away from `0`. -/
lemma intervalIntegrable_monotone_div_sq {S : ℝ → ℝ} (hS : Monotone S) {y z : ℝ} (hy : 0 < y)
    (hz : 0 < z) : IntervalIntegrable (fun t ↦ S t / t ^ 2) volume y z := by
  have h_inv : ContinuousOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Set.uIcc y z) := by
    refine (continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (ne_of_gt ?_)
    exact lt_of_lt_of_le (lt_min hy hz) ht.1
  simpa only [div_eq_mul_inv] using (hS.intervalIntegrable (μ := volume)).mul_continuousOn h_inv

lemma intervalIntegrable_countError_div_sq {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    IntervalIntegrable (fun t : ℝ ↦ countError d q t / t ^ 2) volume y z := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hz0 : 0 < z := hy0.trans_le hyz
  have hS : Monotone fun t : ℝ ↦ ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n := fun a b hab ↦
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hab))
      fun n _ _ ↦ lambdaKResidueClass_nonneg d q n
  have hL : Monotone fun t : ℝ ↦ t / φ q := fun a b hab ↦
    div_le_div_of_nonneg_right hab (Nat.cast_nonneg _)
  simpa only [countError, sub_div] using
    (intervalIntegrable_monotone_div_sq hS hy0 hz0).sub
      (intervalIntegrable_monotone_div_sq hL hy0 hz0)

/-- `∫₁^y (∑_{n ≤ t} λ(n)) t⁻² dt = ∑_{n ≤ y} λ(n) (1/n - 1/y)`: each `n` contributes the area
`λ(n) ∫_n^y t⁻² dt`. -/
lemma integral_count_div_sq {y : ℝ} (hy : 1 ≤ y) :
    ∫ t in 1..y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n) / t ^ 2 =
      ∑ n ∈ Icc 1 ⌊y⌋₊, lambdaKResidueClass d q n * (1 / n - 1 / y) := by
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  set w := lambdaKResidueClass d q with hw
  have hw0 : w 0 = 0 := by simp [hw, lambdaKResidueClass]
  set J : ℕ → ℝ → ℝ := fun n t ↦ if (n : ℝ) ≤ t then w n else 0 with hJ
  have hJ_mono (n : ℕ) : Monotone (J n) := by
    intro a b hab
    have h0 : 0 ≤ w n := lambdaKResidueClass_nonneg d q n
    simp only [hJ]
    split_ifs with ha hb
    exacts [le_rfl, absurd (ha.trans hab) hb, h0, le_rfl]
  have h_split : ∀ t ∈ Set.uIcc 1 y,
      (∑ n ∈ Icc 0 ⌊t⌋₊, w n) / t ^ 2 = ∑ n ∈ Icc 1 ⌊y⌋₊, J n t / t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    have ht0 : 0 ≤ t := zero_le_one.trans ht.1
    have h_drop : ∑ n ∈ Icc 1 ⌊t⌋₊, w n = ∑ n ∈ Icc 0 ⌊t⌋₊, w n := by
      refine sum_subset (Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn hn' ↦ ?_
      have : n = 0 := by simp only [mem_Icc] at hn hn'; omega
      rw [this, hw0]
    have h_filter : Icc 1 ⌊t⌋₊ = (Icc 1 ⌊y⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ t) := by
      ext n
      have := Nat.floor_mono ht.2
      simp only [mem_filter, mem_Icc, ← Nat.le_floor_iff ht0]
      omega
    rw [← sum_div, ← h_drop, h_filter, sum_filter]
  rw [intervalIntegral.integral_congr h_split, intervalIntegral.integral_finsetSum fun n _ ↦
    intervalIntegrable_monotone_div_sq (hJ_mono n) one_pos (lt_of_lt_of_le one_pos hy)]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (mem_Icc.1 hn).1
  have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0).1 (mem_Icc.1 hn).2
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le one_pos hn1
  have hy' : 0 < y := lt_of_lt_of_le one_pos hy
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_monotone_div_sq (hJ_mono n) one_pos hn0)
    (intervalIntegrable_monotone_div_sq (hJ_mono n) hn0 hy')]
  have h_before : ∫ t in (1 : ℝ)..n, J n t / t ^ 2 = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    filter_upwards [volume.ae_ne (n : ℝ)] with t htn ht
    rw [Set.uIoc_of_le hn1] at ht
    simp [hJ, not_le.2 (lt_of_le_of_ne ht.2 htn)]
  have h_after : ∫ t in (n : ℝ)..y, J n t / t ^ 2 = ∫ t in (n : ℝ)..y, w n * (t ^ 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hny] at ht
    simp [hJ, ht.1, div_eq_mul_inv]
  have h_pos : ∀ t ∈ Set.uIcc (n : ℝ) y, t ≠ 0 := by
    intro t ht
    rw [Set.uIcc_of_le hny] at ht
    exact ne_of_gt (hn0.trans_le ht.1)
  have h_area : ∫ t in (n : ℝ)..y, (t ^ 2)⁻¹ = -y⁻¹ - -(n : ℝ)⁻¹ := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ -t⁻¹)
      (fun t ht ↦ by simpa using (hasDerivAt_inv (h_pos t ht)).neg) ?_
    exact ContinuousOn.intervalIntegrable
      ((continuousOn_id.pow 2).inv₀ fun t ht ↦ pow_ne_zero 2 (h_pos t ht))
  rw [h_before, zero_add, h_after, intervalIntegral.integral_const_mul, h_area, one_div, one_div]
  ring

lemma primeRemainder_eq_integral_countError_sub {y : ℝ} (hy : 1 ≤ y) :
    primeRemainder d q y = (∫ t in 1..y, countError d q t / t ^ 2) - re (logDerivMean d q 1) := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have h_pos : ∀ t ∈ Set.uIcc 1 y, 0 < t := by
    intro t ht
    rw [Set.uIcc_of_le hy] at ht
    exact lt_of_lt_of_le one_pos ht.1
  have hS : Monotone fun t : ℝ ↦ ∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n := fun a b hab ↦
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hab))
      fun n _ _ ↦ lambdaKResidueClass_nonneg d q n
  have h_cont : IntervalIntegrable (fun t : ℝ ↦ (φ q : ℝ)⁻¹ * t⁻¹) volume 1 y :=
    ContinuousOn.intervalIntegrable
      (continuousOn_const.mul (continuousOn_id.inv₀ fun t ht ↦ (h_pos t ht).ne'))
  have h_count : ∫ t in 1..y, countError d q t / t ^ 2 =
      (∫ t in 1..y, (∑ n ∈ Icc 0 ⌊t⌋₊, lambdaKResidueClass d q n) / t ^ 2) -
        (φ q : ℝ)⁻¹ * y.log := by
    have h_log : ∫ t in 1..y, (φ q : ℝ)⁻¹ * t⁻¹ = (φ q : ℝ)⁻¹ * y.log := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos hy0, div_one]
    rw [← h_log, ← intervalIntegral.integral_sub
      (intervalIntegrable_monotone_div_sq hS one_pos hy0) h_cont]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have := (h_pos t ht).ne'
    simp only [countError]
    field_simp
  rw [primeRemainder_eq_sum_posPart hy0 le_rfl, h_count, integral_count_div_sq hy,
    inv_mul_eq_div]
  congr 2
  refine sum_congr rfl fun n hn ↦ ?_
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (mem_Icc.1 hn).1
  have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).1 (mem_Icc.1 hn).2
  rw [posPart_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hn0 hny))]

/-- `|R_q(z) - R_q(y)| ≤ 13 (z - y)/y`: each weight `(1/n - 1/x)⁺` moves by at most `1/y - 1/z`. -/
lemma abs_primeRemainder_sub_le {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 13 * ((z - y) / y) := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hz0 : 0 < z := hy0.trans_le hyz
  set h : ℝ := (z - y) / y with hh
  have h0 : 0 ≤ h := div_nonneg (sub_nonneg.2 hyz) hy0.le
  set A := ⌊z⌋₊ with hA
  set Δ : ℕ → ℝ := fun n ↦ (1 / (n : ℝ) - 1 / z)⁺ - (1 / (n : ℝ) - 1 / y)⁺ with hΔ
  have h_gap : 0 ≤ 1 / y - 1 / z := sub_nonneg.2 (one_div_le_one_div_of_le hy0 hyz)
  have hΔ_mem (n : ℕ) : Δ n ∈ Set.Icc 0 (1 / y - 1 / z) := by
    have hab : 1 / (n : ℝ) - 1 / y ≤ 1 / (n : ℝ) - 1 / z := by linarith
    refine ⟨sub_nonneg.2 (posPart_mono hab), ?_⟩
    have : (1 / (n : ℝ) - 1 / z)⁺ ≤ (1 / (n : ℝ) - 1 / y)⁺ + (1 / y - 1 / z) := by
      rw [posPart_def, posPart_def]
      change max _ 0 ≤ max _ 0 + _
      exact max_le (by linarith [le_max_left (1 / (n : ℝ) - 1 / y) 0])
        (by linarith [le_max_right (1 / (n : ℝ) - 1 / y) 0])
    simp only [hΔ]
    linarith
  set S : ℝ := ∑ n ∈ Icc 1 A, lambdaKResidueClass d q n * Δ n with hS
  have hS0 : 0 ≤ S :=
    sum_nonneg fun n _ ↦ mul_nonneg (lambdaKResidueClass_nonneg d q n) (hΔ_mem n).1
  have hS1 : S ≤ 12 * h := by
    have h1 : S ≤ (∑ n ∈ Icc 1 A, lambdaKResidueClass d q n) * (1 / y - 1 / z) := by
      rw [sum_mul]
      exact sum_le_sum fun n _ ↦
        mul_le_mul_of_nonneg_left (hΔ_mem n).2 (lambdaKResidueClass_nonneg d q n)
    have h2 := (sum_lambdaKResidueClass_mem_Icc (d := d) (q := q) 1 hz0.le).2
    have h3 : 12 * z * (1 / y - 1 / z) = 12 * h := by
      rw [hh]
      field_simp
    exact h1.trans ((mul_le_mul_of_nonneg_right h2 h_gap).trans_eq h3)
  set L : ℝ := (z.log - y.log) / φ q with hL
  have hlog0 : 0 ≤ z.log - y.log := sub_nonneg.2 (Real.log_le_log hy0 hyz)
  have hlog1 : z.log - y.log ≤ h := by
    have := Real.log_le_sub_one_of_pos (div_pos hz0 hy0)
    rw [Real.log_div hz0.ne' hy0.ne'] at this
    refine this.trans_eq ?_
    rw [hh, sub_div, div_self hy0.ne']
  have hL0 : 0 ≤ L := div_nonneg hlog0 (Nat.cast_nonneg _)
  have hL1 : L ≤ h :=
    (div_le_self hlog0 (mod_cast totient_pos.2 (NeZero.pos q))).trans hlog1
  have h_diff : primeRemainder d q z - primeRemainder d q y = S - L := by
    rw [primeRemainder_eq_sum_posPart hz0 (le_of_eq hA.symm),
      primeRemainder_eq_sum_posPart hy0 (Nat.floor_mono hyz), ← hA]
    simp only [hS, hΔ, hL, mul_sub, sum_sub_distrib]
    ring
  rw [h_diff, abs_le]
  constructor <;> linarith

/-- `v ↦ R_q(e^v)` is Lipschitz with constant `26` (convexity: `e^h ≤ 1 + 2h` on `[0, 1]`). -/
lemma abs_primeRemainder_exp_sub_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvu : v ≤ u + 1) :
    |primeRemainder d q (rexp v) - primeRemainder d q (rexp u)| ≤ 26 * (v - u) := by
  set t := v - u with ht
  have ht0 : 0 ≤ t := sub_nonneg.2 huv
  have ht1 : t ≤ 1 := by linarith
  have hchord : Real.exp t ≤ 1 + 2 * t := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ 1) (sub_nonneg.2 ht1) ht0
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at h
    nlinarith [Real.exp_one_lt_three]
  have hratio : (rexp v - rexp u) / rexp u = rexp t - 1 := by
    rw [ht, Real.exp_sub, sub_div, div_self (Real.exp_pos u).ne']
  have h := abs_primeRemainder_sub_le (d := d) (q := q) (Real.one_le_exp hu) (Real.exp_le_exp.2 huv)
  rw [hratio] at h
  linarith

lemma analyticAt_logDerivMean {s : ℂ} (h_char : ∀ ψ : DirichletCharacter ℂ q, entireL ψ s ≠ 0)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, entireL (quadTwist ψ d) s ≠ 0) :
    AnalyticAt ℂ (logDerivMean d q) s :=
  analyticAt_logDerivMean_of_forall_ne d q h_char h_twist

lemma norm_logDerivMean_le {s : ℂ} {C : ℝ}
    (h_char : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL ψ) s‖ ≤ C)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ C) :
    ‖logDerivMean d q s‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) + 1 := by
  set T : DirichletCharacter ℂ q → ℂ := fun ψ ↦
    deriv (entireL (quadTwist ψ d)) s / entireL (quadTwist ψ d) s -
      deriv (entireL ψ) s / entireL ψ s with hT
  have hTle : ∀ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)), ‖T ψ‖ ≤ 2 * C := by
    intro ψ _
    have h1 := h_twist ψ
    have h2 := h_char ψ
    rw [logDeriv_apply] at h1 h2
    exact (norm_sub_le _ _).trans (by linarith)
  have hsum : ‖∑ ψ, T ψ‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) := by
    refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hTle).trans_eq ?_)
    rw [card_univ, nsmul_eq_mul]
  have hφ : (1 : ℝ) ≤ φ q := mod_cast totient_pos.2 (NeZero.pos q)
  have hnum : ‖(∑ ψ, T ψ) - 1‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) + 1 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  change ‖((∑ ψ, T ψ) - 1) / (φ q : ℂ)‖ ≤ _
  rw [norm_div, Complex.norm_natCast]
  exact (div_le_self (norm_nonneg _) hφ).trans hnum

/-- For large `l`: `G_q(s)/s` is holomorphic with norm `≤ l^26` on
`re s ≥ 1 - l^{-26}`, `|s| ≤ e^l`. -/
lemma eventually_norm_logDerivMean_div_le : ∀ᶠ l : ℝ in atTop, ∀ s : ℂ,
    1 - 1 / l ^ 26 ≤ s.re → ‖s‖ ≤ rexp l →
      DifferentiableAt ℂ (fun z : ℂ ↦ logDerivMean d q z / z) s ∧
        ‖logDerivMean d q s / s‖ ≤ l ^ 26 := by
  set K : ℝ := (Fintype.card (DirichletCharacter ℂ q) : ℝ) with hK
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hregion := (eventually_all.2 fun ψ : DirichletCharacter ℂ q ↦
      eventually_norm_logDeriv_entireL_le ψ).and
    (eventually_all.2 fun ψ : DirichletCharacter ℂ q ↦
      eventually_norm_logDeriv_entireL_le (quadTwist ψ d))
  filter_upwards [hregion, eventually_ge_atTop (8 * K + 2)] with l hreg hl s hre hnorm
  have hl1 : (1 : ℝ) ≤ l := by linarith
  have hpow : l ^ 25 * (8 * K + 2) ≤ l ^ 26 := by
    rw [pow_succ l 25]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  have hP : (1 : ℝ) ≤ l ^ 25 := one_le_pow₀ hl1
  have h2P : 2 ≤ l ^ 25 := (show (2 : ℝ) ≤ l by linarith).trans (le_self_pow₀ hl1 (by norm_num))
  have hinv : 1 / l ^ 26 ≤ 1 / l ^ 25 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hl1 (by norm_num))
  have hre' : 1 - 1 / l ^ 25 ≤ s.re := by linarith
  have hhalf : 1 / 2 ≤ s.re := by
    have := one_div_le_one_div_of_le two_pos h2P
    linarith
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hhalf; norm_num at hhalf
  have hA := fun ψ ↦ hreg.1 ψ s hre' hnorm
  have hB := fun ψ ↦ hreg.2 ψ s hre' hnorm
  refine ⟨(analyticAt_logDerivMean (fun ψ ↦ (hA ψ).1) fun ψ ↦ (hB ψ).1).differentiableAt.div
    differentiableAt_id hs0, ?_⟩
  have hG := norm_logDerivMean_le (d := d) (q := q) (fun ψ ↦ (hA ψ).2) fun ψ ↦ (hB ψ).2
  rw [← hK] at hG
  have hs_norm : 1 / 2 ≤ ‖s‖ := hhalf.trans (re_le_norm s)
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hs0)]
  have hbig : K * (2 * (2 * l ^ 25)) + 1 ≤ l ^ 26 * (1 / 2) := by nlinarith
  exact hG.trans (hbig.trans (mul_le_mul_of_nonneg_left hs_norm (by positivity)))

/-- **Prime number theorem** in the class `1 (mod q)`: `|R_q(y)| ≤ (log y)^{-B}` eventually. -/
theorem eventually_abs_primeRemainder_le (hd : d ≠ 2) (h_cop : q.Coprime d) (B : ℕ) :
    ∀ᶠ y : ℝ in atTop, |primeRemainder d q y| ≤ 1 / y.log ^ B := by
  have h_meas : Measurable fun v : ℝ ↦ primeRemainder d q (rexp v) := by
    have h (r : ℕ) := (measurable_lambdaKSum d q r).comp Real.measurable_exp
    exact (((h 0).sub (h 1)).sub
      ((Real.measurable_log.comp Real.measurable_exp).div_const _)).sub_const _
  have h_decay : ∀ᶠ v : ℝ in atTop, |primeRemainder d q (rexp v)| ≤ 1 / v ^ B := by
    refine eventually_abs_le_inv_pow_of_transform (F := fun s ↦ logDerivMean d q s / s) h_meas
      (fun u v ↦ abs_primeRemainder_exp_sub_le) (fun s hs ↦ ?_)
      eventually_norm_logDerivMean_div_le B
    rw [integral_primeRemainder hd h_cop hs, ofReal_re_logDerivMean_one hd h_cop, div_one]
  filter_upwards [Real.tendsto_log_atTop.eventually h_decay, eventually_gt_atTop 0] with y hy h0
  simpa only [Real.exp_log h0] using hy

theorem tendsto_primeRemainder (hd : d ≠ 2) (h_cop : q.Coprime d) :
    Tendsto (primeRemainder d q) atTop (𝓝 0) := by
  have h_up : Tendsto (fun y : ℝ ↦ (y.log)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h_low := h_up.neg
  rw [neg_zero] at h_low
  have h := eventually_abs_primeRemainder_le (d := d) (q := q) hd h_cop 1
  simp only [pow_one, one_div, abs_le] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low h_up (h.mono fun _ h ↦ h.1)
    (h.mono fun _ h ↦ h.2)

end New
