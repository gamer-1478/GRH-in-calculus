import Lib.CM.Sigma.Basic

/-!
# Circle means, Taylor coefficient tables, a power bound, and smooth matrix operations

Model: mean values are integrals over the angle (Cauchy's formula); a Taylor series is the table of
numbers `f⁽ⁿ⁾(0)/n!`, multiplied by convolution; matrix operations are polynomial in the entries.
-/

/-! ## Circle averages and a halving criterion -/

section CircleMean

open MeasureTheory Real AddCircle

/-- Averaging over rotations does not change an integral (Fubini). -/
theorem New.integral_eq_of_circle_mean {G : Type*} [MeasurableSpace G] {μ : Measure G} [SFinite μ]
    {f g : G → ℂ} {T : UnitAddCircle → G → G} (hT_meas : Measurable T.uncurry)
    (hT : ∀ θ : UnitAddCircle, MeasurePreserving (T θ) μ μ) (hf : Integrable f μ)
    (h_mean : ∀ x : G, ∫ θ : UnitAddCircle, f (T θ x) = g x) :
    ∫ x : G, f x ∂μ = ∫ x : G, g x ∂μ := by
  -- the double integral of `f (T θ x)` in both orders
  have hskew := integral_integral_skew_product (μa := volume) (μb := μ) (μc := μ)
    (f := fun _ : UnitAddCircle ↦ fun y : G ↦ f y) (g := T) (fun θ ↦ (hT θ).map_eq)
    (hf.comp_snd _) hT_meas
  have hconst : ∫ _ : UnitAddCircle, (∫ x : G, f x ∂μ) = ∫ x : G, f x ∂μ := by
    simp [Measure.real]
  rw [← hconst, ← hskew]
  simp only [h_mean]

/-- **Mean value property** from Cauchy's formula `∮ f(z)/z dz = 2πi f(0)`. -/
theorem New.integral_comp_toCircle_eq_apply_zero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 1)) :
    ∫ θ : UnitAddCircle, f θ.toCircle = f 0 := by
  have h1 : ∫ θ : UnitAddCircle, f θ.toCircle = ∫ t in (0 : ℝ)..1, f (circleMap 0 1 (2 * π * t)) := by
    rw [← AddCircle.intervalIntegral_preimage 1 0, zero_add]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [toCircle_apply_mk, circleMap, Circle.coe_exp]
  have h2 : (∮ z in C(0, 1), (z - 0)⁻¹ • f z) = (2 * π * Complex.I) • f 0 :=
    hf.circleIntegral_sub_inv_smul (Metric.mem_ball_self one_pos)
  have h3 : (∮ z in C(0, 1), (z - 0)⁻¹ • f z)
      = Complex.I * ∫ t in (0 : ℝ)..2 * π, f (circleMap 0 1 t) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have h0 : circleMap 0 1 t ≠ 0 := circleMap_ne_center one_ne_zero
    simp only [deriv_circleMap, sub_zero, smul_eq_mul]
    field_simp
  have h4 : ∫ t in (0 : ℝ)..1, f (circleMap 0 1 (2 * π * t))
      = (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, f (circleMap 0 1 t) := by
    rw [intervalIntegral.integral_comp_mul_left (fun t ↦ f (circleMap 0 1 t)) (by positivity),
      mul_zero, mul_one]
  have h5 : ∫ t in (0 : ℝ)..2 * π, f (circleMap 0 1 t) = (2 * π) * f 0 := by
    refine mul_left_cancel₀ Complex.I_ne_zero ?_
    rw [← h3, h2, smul_eq_mul]
    ring
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  rw [h1, h4, h5, Complex.real_smul]
  push_cast
  field_simp

/-- If every bound `M` can be halved wherever `f > c`, then `f ≤ c`. -/
lemma New.le_of_halving {X : Sort*} {f : X → ℝ} {c B : ℝ} (hB : ∀ x : X, f x ≤ B) (hc : 0 ≤ c)
    (h_halve : ∀ M ≥ (0 : ℝ), (∀ x : X, f x ≤ M) → ∀ x : X, f x ≤ M / 2 ∨ f x ≤ c) (x : X) :
    f x ≤ c := by
  -- the bounds `c + |B| / 2ⁿ` hold for all `n`
  have key : ∀ n : ℕ, ∀ y, f y ≤ max c (|B| / 2 ^ n) := by
    intro n
    induction n with
    | zero => exact fun y ↦ le_max_of_le_right (by simpa using (hB y).trans (le_abs_self B))
    | succ n ih =>
      intro y
      have h0 : 0 ≤ max c (|B| / 2 ^ n) := le_max_of_le_left hc
      rcases h_halve _ h0 ih y with h | h
      · refine h.trans ?_
        rw [← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2), pow_succ, ← div_div]
        exact max_le_max (by linarith) le_rfl
      · exact le_max_of_le_left h
  have hlim : Filter.Tendsto (fun n : ℕ ↦ max c (|B| / 2 ^ n)) .atTop (nhds (max c 0)) := by
    refine tendsto_const_nhds.max ?_
    exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have := ge_of_tendsto' hlim fun n ↦ key n x
  rwa [max_eq_left hc] at this

end CircleMean

/-! ## Taylor coefficient tables at `0` -/

section TaylorSeries

open PowerSeries Finset Nat AnalyticAt Complex

attribute [fun_prop] Differentiable.analyticAt

namespace New

@[simp]
lemma coeff_taylorAtZero {f : ℂ → ℂ} (n : ℕ) :
    coeff n (taylorAtZero f) = iteratedDeriv n f 0 / n ! :=
  coeff_mk n _

@[simp]
lemma constantCoeff_taylorAtZero {f : ℂ → ℂ} : constantCoeff (taylorAtZero f) = f 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorAtZero]
  simp

@[simp]
lemma taylorAtZero_const (c : ℂ) : (taylorAtZero fun _ : ℂ ↦ c) = C c := by
  ext n
  rw [coeff_taylorAtZero, iteratedDeriv_const, coeff_C]
  split_ifs with h <;> simp [h]

@[simp]
lemma taylorAtZero_comp_mul (a : ℂ) (f : ℂ → ℂ) :
    taylorAtZero (fun z : ℂ ↦ f (a * z)) = rescale a (taylorAtZero f) := by
  have h_deriv : ∀ n : ℕ, iteratedDeriv n (fun z : ℂ ↦ f (a * z)) =
      fun z : ℂ ↦ a ^ n * iteratedDeriv n f (a * z) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      funext z
      rw [iteratedDeriv_succ, ih, iteratedDeriv_succ, deriv_const_mul_field,
        deriv_comp_mul_left, smul_eq_mul, _root_.pow_succ, _root_.mul_assoc]
  ext n
  rw [coeff_taylorAtZero, coeff_rescale, coeff_taylorAtZero, h_deriv]
  simp only [mul_zero, mul_div_assoc]

lemma eq_of_taylorAtZero_eq {f g : ℂ → ℂ} (hf_diff : Differentiable ℂ f)
    (hg_diff : Differentiable ℂ g) (h_eq : taylorAtZero f = taylorAtZero g) : f = g := by
  funext z
  have h : ∀ n : ℕ, iteratedDeriv n f 0 / n ! = iteratedDeriv n g 0 / n ! := fun n ↦ by
    rw [← coeff_taylorAtZero, ← coeff_taylorAtZero, h_eq]
  rw [← taylorSeries_eq_of_entire' 0 z hf_diff, ← taylorSeries_eq_of_entire' 0 z hg_diff]
  refine tsum_congr fun n ↦ ?_
  rw [inv_mul_eq_div, inv_mul_eq_div, h]

@[simp]
lemma taylorAtZero_add {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z + g z) = taylorAtZero f + taylorAtZero g := by
  ext n
  rw [map_add, coeff_taylorAtZero, coeff_taylorAtZero, coeff_taylorAtZero,
    iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

/-- Leibniz's rule is the convolution of the coefficient tables. -/
@[simp]
lemma taylorAtZero_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorAtZero (fun z : ℂ ↦ f z * g z) = taylorAtZero f * taylorAtZero g := by
  ext n
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_taylorAtZero,
    iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [coeff_taylorAtZero, coeff_taylorAtZero, cast_choose ℂ (mem_range_succ_iff.1 hi)]
  have h1 : ∀ m : ℕ, (m ! : ℂ) ≠ 0 := fun m ↦ Nat.cast_ne_zero.2 (factorial_ne_zero m)
  field_simp [h1]

@[simp]
lemma taylorAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    taylorAtZero (fun z : ℂ ↦ f z ^ n) = taylorAtZero f ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [_root_.pow_succ]
    rw [taylorAtZero_mul (by fun_prop) hf, ih]

@[simp]
lemma taylorAtZero_eval {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (P : Polynomial ℂ) :
    taylorAtZero (fun z : ℂ ↦ P.eval (f z)) = Polynomial.aeval (taylorAtZero f) P := by
  have hP : ∀ Q : Polynomial ℂ, AnalyticAt ℂ (fun z ↦ Q.eval (f z)) 0 := by
    intro Q
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => simpa only [Polynomial.eval_add] using hp.fun_add hq
    | monomial n a =>
      simpa only [Polynomial.eval_monomial] using analyticAt_const.fun_mul (hf.fun_pow n)
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add, map_add]
    rw [taylorAtZero_add (hP p) (hP q), hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval_monomial, Polynomial.aeval_monomial]
    rw [taylorAtZero_mul analyticAt_const (hf.fun_pow n), taylorAtZero_const,
      taylorAtZero_pow hf]
    rfl

end New

end TaylorSeries

/-! ## A bound of `x^l` by a factorial and an exponential -/

section PowerExpBound

open Real

/-- One term of the exponential series at `x / e^v`. -/
lemma New.pow_le_exp_log_factorial_add (l : ℕ) (x : NNReal) (v : ℝ) :
    (x : ℝ) ^ l ≤ exp (log l.factorial + l * v + x / exp v) := by
  have hl : (0 : ℝ) < l.factorial := by exact_mod_cast l.factorial_pos
  have h := pow_div_factorial_le_exp ((x : ℝ) / exp v) (by positivity) l
  rw [div_le_iff₀ hl, div_pow, div_le_iff₀ (pow_pos (exp_pos v) l)] at h
  rw [exp_add, exp_add, exp_log hl, exp_nat_mul]
  exact h.trans_eq (by ring)

end PowerExpBound

/-! ## Smoothness of matrix operations and extension of germs -/

section SmoothMatrices

open Matrix ContDiff Norms.Elementwise NormedSpace

namespace New

variable {X l m o : Type*}
  {N : ℕ∞ω} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype l] [Fintype m]

/-- Multiply by a bump function. -/
lemma exists_contDiff_eventuallyEq {Y : Type*} [FiniteDimensional ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {f : X → Y} {x : X} (hf : ContDiffAt ℝ ω f x) :
    ∃ g : X → Y, ContDiff ℝ ∞ g ∧ g =ᶠ[nhds x] f := by
  have h_near : ∀ᶠ y in nhds x, ContDiffAt ℝ ω f y := hf.eventually (by simp)
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 h_near
  let b : ContDiffBump x := ⟨R / 3, R / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ b y • f y, contDiff_iff_contDiffAt.2 fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ Metric.ball x R
    · exact b.contDiffAt.smul ((hball y hy).of_le le_top)
    · have hout : y ∉ tsupport b := by
        rw [b.tsupport_eq, Metric.mem_closedBall]
        rw [Metric.mem_ball, not_lt] at hy
        change ¬ dist y x ≤ R / 2
        linarith
      have h0 : (fun y ↦ b y • f y) =ᶠ[nhds y] fun _ ↦ 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hout] with z hz
        rw [hz, Pi.zero_apply, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [hy, Pi.one_apply, one_smul]

@[fun_prop]
lemma contDiff_conj : ContDiff ℝ N (starRingEnd ℂ) := Complex.conjCLE.contDiff

@[fun_prop]
lemma contDiff_matrix_mul [Fintype o] :
    ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ ↦ p.1 * p.2 := by
  refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
  have h : ∀ k, ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ ↦ p.1 i k * p.2 k j := by
    intro k
    have h1 : ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ ↦ p.1 i k :=
      contDiff_pi.1 (contDiff_pi.1 contDiff_fst i) k
    have h2 : ContDiff ℝ N fun p : Matrix l m ℂ × Matrix m o ℂ ↦ p.2 k j :=
      contDiff_pi.1 (contDiff_pi.1 contDiff_snd k) j
    exact h1.mul h2
  exact ContDiff.sum fun k _ ↦ h k

@[fun_prop]
lemma contDiff_conjTranspose : ContDiff ℝ N (conjTranspose : Matrix l m ℂ → Matrix m l ℂ) := by
  refine contDiff_pi' fun i ↦ contDiff_pi' fun j ↦ ?_
  have h : ContDiff ℝ N fun A : Matrix l m ℂ ↦ A j i :=
    contDiff_pi.1 (contDiff_pi.1 contDiff_id j) i
  exact contDiff_conj.comp h

/-- The exponential series is analytic for the operator norm; all norms on matrices agree. -/
@[fun_prop]
lemma contDiff_matrix_exp [DecidableEq m] : ContDiff ℝ N (NormedSpace.exp (𝔸 := Matrix m m ℂ)) := by
  open Norms.Operator in
    let e : (m → m → ℂ) ≃L[ℝ] Matrix m m ℂ := .refl ..
    have h_exp : ContDiff ℝ N (exp (𝔸 := Matrix m m ℂ)) :=
      AnalyticOnNhd.contDiff fun A _ ↦ exp_analytic A
    have h_conj : ContDiff ℝ N (e.symm ∘ exp (𝔸 := Matrix m m ℂ) ∘ e) :=
      e.symm.contDiff.comp (h_exp.comp e.contDiff)
    exact h_conj

end New

end SmoothMatrices
