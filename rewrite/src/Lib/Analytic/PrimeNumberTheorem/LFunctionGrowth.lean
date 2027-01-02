import Lib.Analytic.EntireLFunction

/-!
# Growth of Dirichlet L-functions near `re s = 1`

Model: area between the step function `S(⌊t⌋) = ∑_{n ≤ t} χ(n)` and the line `κ t`, weighted by
`t ^ (-s - 1)` and cut into unit cells. The cells give
`𝖿_χ(s) = κ + (s - δ) Φ(s)` in `re s > 0`, where `Φ(s) = ∑_k cell_k(s)`, `κ` is the mean of `χ`
and `δ = 1` exactly for principal `χ`. Every bound is read off this formula: `|𝖿_χ| ≤ 1 + 4N|s|`
from all cells, and `|𝖿_χ| ≤ l²` near `re s = 1` by summing the first `≈ 4 e^{2l}` cells exactly
and estimating the rest.
-/

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric DirichletCharacter
open scoped Classical Interval

namespace New

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}

/-! ### Cells -/

/-- The area of one cell of `t ^ (-σ - 1)`. -/
lemma integral_cell_rpow {a σ : ℝ} (ha : 0 < a) (hσ : σ ≠ 0) :
    ∫ t in a..(a + 1), t ^ (-(σ + 1)) = (a ^ (-σ) - (a + 1) ^ (-σ)) / σ := by
  have h0 : (0 : ℝ) ∉ uIcc a (a + 1) := by
    rw [uIcc_of_le (by linarith)]; exact fun h ↦ absurd h.1 (not_le.2 ha)
  rw [integral_rpow (Or.inr ⟨fun h ↦ hσ (by linarith), h0⟩),
    show -(σ + 1) + 1 = -σ by ring, div_neg, ← neg_div, neg_sub]

/-- The cell areas telescope: `∑_k ((k+m+1)^(-σ) - (k+m+2)^(-σ)) = (m+1)^(-σ)`. -/
lemma hasSum_cell_differences {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    HasSum (fun k : ℕ ↦ ((k + m : ℕ) + 1 : ℝ) ^ (-σ) - (((k + m : ℕ) + 1 : ℝ) + 1) ^ (-σ))
      ((m + 1 : ℝ) ^ (-σ)) := by
  set f : ℕ → ℝ := fun k ↦ ((k + m : ℕ) + 1 : ℝ) ^ (-σ) with hf
  have hstep (k : ℕ) : (((k + m : ℕ) + 1 : ℝ) + 1) ^ (-σ) = f (k + 1) := by
    simp only [hf]; push_cast; ring_nf
  have hnonneg (k : ℕ) : 0 ≤ f k - f (k + 1) := by
    rw [← hstep, sub_nonneg]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have hzero : Tendsto f atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop hσ).comp ?_
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    push_cast
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hsum : HasSum (fun k ↦ f k - f (k + 1)) (f 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    simp only [Finset.sum_range_sub']
    simpa using hzero.const_sub (f 0)
  have h0 : f 0 = (m + 1 : ℝ) ^ (-σ) := by simp [hf]
  rw [h0] at hsum
  exact hsum.congr_fun fun k ↦ by rw [hstep]

/-! ### The mean and the partial sums of a character -/

/-- The mean value of a Dirichlet character over the classes modulo `N`. -/
def charMean : ℂ := (∑ a : ZMod N, χ a) / N

lemma norm_charMean_le_one : ‖charMean χ‖ ≤ 1 := by
  have hN : (0 : ℝ) < N := mod_cast NeZero.pos N
  rw [charMean, norm_div, Complex.norm_natCast, div_le_one hN]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun a _ ↦ χ.norm_le_one a).trans_eq ?_
  simp [ZMod.card]

lemma charMean_eq_zero (hχ : χ ≠ 1) : charMean χ = 0 := by
  simp [charMean, MulChar.sum_eq_zero_of_ne_one hχ]

/-- A window of `N` consecutive integers carries the whole period: slide the window one step at a
time, losing and gaining the same value. -/
lemma sum_range_char_add (M : ℕ) :
    ∑ n ∈ Finset.range N, χ (M + n : ℕ) = N * charMean χ := by
  rw [charMean, mul_div_cancel₀ _ (NeZero.natCast_ne N ℂ)]
  induction M with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ χ ((0 + n : ℕ) : ZMod (k + 1)))]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg χ ?_
    rw [zero_add]
    exact ZMod.natCast_zmod_val (n := k + 1) a
  | succ M ih =>
    rw [← ih]
    have h1 := Finset.sum_range_succ (fun n ↦ χ (M + n : ℕ)) N
    have h2 := Finset.sum_range_succ' (fun n ↦ χ (M + n : ℕ)) N
    have hper : χ (M + N : ℕ) = χ (M + 0 : ℕ) := by simp [ZMod.natCast_self]
    have hshift : ∑ n ∈ Finset.range N, χ (M + 1 + n : ℕ) =
        ∑ n ∈ Finset.range N, χ (M + (n + 1) : ℕ) :=
      Finset.sum_congr rfl fun n _ ↦ by rw [add_assoc, add_comm 1 n]
    rw [hshift]
    exact add_right_cancel (h2.symm.trans (h1.trans (by rw [hper])))

/-- `S(n) = χ(1) + ⋯ + χ(n)`. -/
def partialCharSum (n : ℕ) : ℂ := ∑ m ∈ Finset.Icc 1 n, χ m

omit [NeZero N] in
lemma partialCharSum_succ (n : ℕ) :
    partialCharSum χ (n + 1) = partialCharSum χ n + χ (n + 1 : ℕ) :=
  Finset.sum_Icc_succ_top (by omega) _

omit [NeZero N] in
lemma norm_partialCharSum_le (n : ℕ) : ‖partialCharSum χ n‖ ≤ n := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun m _ ↦ χ.norm_le_one _).trans_eq ?_)
  simp

/-- The step function minus the line stays in a strip of half-width `2N`. -/
lemma norm_partialCharSum_sub_le {n : ℕ} {t : ℝ} (h1 : (n : ℝ) ≤ t) (h2 : t ≤ n + 1) :
    ‖partialCharSum χ n - charMean χ * t‖ ≤ 2 * N := by
  set E : ℕ → ℂ := fun k ↦ partialCharSum χ k - charMean χ * k with hE
  have hstep (k : ℕ) : E (k + 1) = E k + (χ (k + 1 : ℕ) - charMean χ) := by
    simp only [hE, partialCharSum_succ]; push_cast; ring
  have hwindow (k j : ℕ) : E (k + j) = E k +
      ∑ i ∈ Finset.range j, (χ (k + 1 + i : ℕ) - charMean χ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← add_assoc, hstep, ih, Finset.sum_range_succ, add_right_comm k j 1, add_assoc]
  have hper : Function.Periodic E N := fun k ↦ by
    rw [hwindow, Finset.sum_sub_distrib, sum_range_char_add]
    simp
  have hsmall (k : ℕ) : ‖E k‖ ≤ 2 * k := by
    induction k with
    | zero => simp [hE, partialCharSum]
    | succ k ih =>
      rw [hstep]
      have := norm_sub_le (χ (k + 1 : ℕ)) (charMean χ)
      have := χ.norm_le_one (k + 1 : ℕ)
      have := norm_charMean_le_one χ
      refine (norm_add_le _ _).trans ?_
      push_cast at *
      linarith
  have hmod : ((n % N : ℕ) : ℝ) + 1 ≤ N := mod_cast Nat.mod_lt n (NeZero.pos N)
  have hEn : ‖E n‖ ≤ 2 * (n % N : ℕ) := by rw [← hper.map_mod_nat n]; exact hsmall _
  have hline : ‖charMean χ * ((n : ℂ) - t)‖ ≤ 1 := by
    rw [norm_mul, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have habs : |(n : ℝ) - t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    exact (mul_le_mul (norm_charMean_le_one χ) habs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hsplit : partialCharSum χ n - charMean χ * t = E n + charMean χ * ((n : ℂ) - t) := by
    simp only [hE]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  linarith

lemma norm_sum_char_sub_le {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x‖ ≤ 2 * N :=
  norm_partialCharSum_sub_le χ (Nat.floor_le hx) (Nat.lt_floor_add_one x).le

/-! ### The cell series `Φ` -/

/-- The signed area of the `k`-th cell `[k+1, k+2]`. -/
def stepCell (k : ℕ) (s : ℂ) : ℂ :=
  ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 1 + 1),
    (partialCharSum χ (k + 1) - charMean χ * t) * (t : ℂ) ^ (-(s + 1))

/-- The sum of all cells. -/
def stepTransform (s : ℂ) : ℂ := ∑' k : ℕ, stepCell χ k s

lemma continuousOn_cell_integrand (k : ℕ) (s : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (partialCharSum χ (k + 1) - charMean χ * t) * (t : ℂ) ^ (-(s + 1)))
      (uIcc ((k : ℝ) + 1) ((k : ℝ) + 1 + 1)) := by
  intro t ht
  rw [uIcc_of_le (by linarith)] at ht
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
  refine ContinuousAt.continuousWithinAt (ContinuousAt.mul (by fun_prop) ?_)
  exact Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
    (Complex.ofReal_mem_slitPlane.2 ht0)

lemma norm_stepCell_le (k : ℕ) {δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ s.re) :
    ‖stepCell χ k s‖ ≤
      2 * N / δ * (((k : ℝ) + 1) ^ (-δ) - ((k : ℝ) + 1 + 1) ^ (-δ)) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h0 : (0 : ℝ) ∉ uIcc ((k : ℝ) + 1) ((k : ℝ) + 1 + 1) := by
    rw [uIcc_of_le (by linarith)]; exact fun h ↦ absurd h.1 (not_le.2 hk)
  have hbound : ‖stepCell χ k s‖ ≤
      ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 1 + 1), 2 * N * t ^ (-(δ + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Eventually.of_forall fun t ht ↦ ?_)
      ((intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _)
    have ht1 : 1 ≤ t := by linarith [ht.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, add_re, one_re]
    have hstrip := norm_partialCharSum_sub_le χ (n := k + 1) (t := t)
      (by push_cast; exact ht.1.le) (by push_cast; exact ht.2)
    exact mul_le_mul hstrip (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (by positivity)
      (by positivity)
  rw [intervalIntegral.integral_const_mul, integral_cell_rpow hk hδ.ne'] at hbound
  exact hbound.trans_eq (by ring)

lemma hasSum_stepCell_bound {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    HasSum (fun k : ℕ ↦ 2 * N / δ *
        ((((k + m : ℕ) : ℝ) + 1) ^ (-δ) - (((k + m : ℕ) : ℝ) + 1 + 1) ^ (-δ)))
      (2 * N / δ * ((m : ℝ) + 1) ^ (-δ)) :=
  (hasSum_cell_differences hδ m).mul_left _

lemma summable_stepCell (hs : 0 < s.re) : Summable fun k ↦ stepCell χ k s :=
  Summable.of_norm_bounded (by simpa using (hasSum_stepCell_bound (N := N) hs 0).summable)
    fun k ↦ norm_stepCell_le χ k hs le_rfl

/-- The tail of the cell series after `m` cells. -/
lemma norm_tail_stepCell_le (hs : 0 < s.re) (m : ℕ) :
    ‖∑' k : ℕ, stepCell χ (k + m) s‖ ≤ 2 * N / s.re * ((m : ℝ) + 1) ^ (-s.re) :=
  tsum_of_norm_bounded (hasSum_stepCell_bound (N := N) hs m)
    fun k ↦ norm_stepCell_le χ (k + m) hs le_rfl

lemma differentiableAt_stepCell (k : ℕ) (hs : 0 < s.re) :
    DifferentiableAt ℂ (stepCell χ k) s := by
  set c : ℝ → ℂ := fun t ↦ partialCharSum χ (k + 1) - charMean χ * t with hc
  set F' : ℂ → ℝ → ℂ := fun z t ↦
    c t * ((t : ℂ) ^ (-(z + 1)) * Complex.log t * (-1)) with hF'
  have hab : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + 1 := by linarith
  have hmem {t : ℝ} (ht : t ∈ Ι ((k : ℝ) + 1) ((k : ℝ) + 1 + 1)) :
      (k : ℝ) + 1 < t ∧ t ≤ (k : ℝ) + 1 + 1 := by rwa [uIoc_of_le hab] at ht
  have h := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun z t ↦ c t * (t : ℂ) ^ (-(z + 1))) (F' := F') (x₀ := s)
    (a := (k : ℝ) + 1) (b := (k : ℝ) + 1 + 1) (s := {z : ℂ | 0 < z.re})
    (bound := fun _ ↦ 2 * N * Real.log ((k : ℝ) + 1 + 1))
    ((isOpen_re_gt 0).mem_nhds hs)
    (Eventually.of_forall fun z ↦
      ((continuousOn_cell_integrand χ k z).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
    (continuousOn_cell_integrand χ k s).intervalIntegrable
    (by
      have : Measurable (F' s) := by simp only [hF', hc]; fun_prop
      exact this.aestronglyMeasurable)
    (Eventually.of_forall fun t ht z (hz : 0 < z.re) ↦ by
      obtain ⟨h1, h2⟩ := hmem ht
      have ht1 : 1 ≤ t := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hstrip : ‖c t‖ ≤ 2 * N := norm_partialCharSum_sub_le χ (n := k + 1)
        (by push_cast; exact h1.le) (by push_cast; exact h2)
      have hpow : ‖(t : ℂ) ^ (-(z + 1))‖ ≤ 1 := by
        rw [norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re, add_re, one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
      have hlog : ‖Complex.log t‖ ≤ Real.log ((k : ℝ) + 1 + 1) := by
        rw [← Complex.ofReal_log (by linarith), norm_real,
          Real.norm_of_nonneg (Real.log_nonneg ht1)]
        exact Real.log_le_log (by linarith) h2
      simp only [hF', norm_mul, norm_neg, norm_one, mul_one]
      calc ‖c t‖ * (‖(t : ℂ) ^ (-(z + 1))‖ * ‖Complex.log t‖)
          ≤ 2 * N * (1 * Real.log ((k : ℝ) + 1 + 1)) := by gcongr
        _ = _ := by ring)
    intervalIntegrable_const
    (Eventually.of_forall fun t ht z _ ↦ by
      have ht0 : (t : ℂ) ≠ 0 := by
        refine ofReal_ne_zero.2 (ne_of_gt (lt_trans ?_ (hmem ht).1))
        positivity
      exact ((((hasDerivAt_id z).add_const 1).neg).const_cpow (Or.inl ht0)).const_mul (c t))).2
  exact h.differentiableAt

lemma differentiableAt_stepTransform (hs : 0 < s.re) : DifferentiableAt ℂ (stepTransform χ) s := by
  have hδ : 0 < s.re / 2 := by positivity
  have hopen := isOpen_re_gt (s.re / 2)
  have h : DifferentiableOn ℂ (fun z ↦ ∑' k : ℕ, stepCell χ k z) {z : ℂ | s.re / 2 < z.re} :=
    differentiableOn_tsum_of_summable_norm (hasSum_stepCell_bound (N := N) hδ 0).summable
      (fun k z hz ↦ (differentiableAt_stepCell χ k (hδ.trans hz)).differentiableWithinAt) hopen
      fun k z (hz : s.re / 2 < z.re) ↦ by simpa using norm_stepCell_le χ k hδ hz.le
  exact h.differentiableAt (hopen.mem_nhds (by simpa using half_lt_self hs))

/-- The first `m` cells in closed form (summation by parts). -/
lemma sum_range_stepCell {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (m : ℕ) :
    ∑ k ∈ Finset.range m, stepCell χ k z =
      (∑ n ∈ Finset.Icc 1 m, χ n * (n : ℂ) ^ (-z) -
          partialCharSum χ m * ((m + 1 : ℕ) : ℂ) ^ (-z)) / z -
        charMean χ * (1 - ((m + 1 : ℕ) : ℂ) ^ (1 - z)) / (z - 1) := by
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
  have h1z : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  have cell (k : ℕ) : stepCell χ k z =
      partialCharSum χ (k + 1) *
          (((k + 1 : ℕ) : ℂ) ^ (-z) - ((k + 1 + 1 : ℕ) : ℂ) ^ (-z)) / z -
        charMean χ * (((k + 1 : ℕ) : ℂ) ^ (1 - z) - ((k + 1 + 1 : ℕ) : ℂ) ^ (1 - z)) / (z - 1) := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have h0 : (0 : ℝ) ∉ uIcc ((k : ℝ) + 1) ((k : ℝ) + 1 + 1) := by
      rw [uIcc_of_le (by linarith)]; exact fun h ↦ absurd h.1 (not_le.2 hk)
    have hr1 : -(z + 1) ≠ -1 := fun h ↦ hz0 (by linear_combination -h)
    have hr2 : -z ≠ -1 := fun h ↦ hz1 (by linear_combination -h)
    have hsplit : EqOn
        (fun t : ℝ ↦ (partialCharSum χ (k + 1) - charMean χ * t) * (t : ℂ) ^ (-(z + 1)))
        (fun t : ℝ ↦ partialCharSum χ (k + 1) * (t : ℂ) ^ (-(z + 1)) -
          charMean χ * (t : ℂ) ^ (-z)) (uIcc ((k : ℝ) + 1) ((k : ℝ) + 1 + 1)) := by
      intro t ht
      have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 fun h ↦ h0 (h ▸ ht)
      have : (t : ℂ) ^ (-z) = (t : ℂ) ^ (-(z + 1)) * t := by
        rw [show -z = -(z + 1) + 1 by ring, cpow_add _ _ ht0, cpow_one]
      simp only [this]; ring
    have hint (r : ℂ) : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ r) volume
        ((k : ℝ) + 1) ((k : ℝ) + 1 + 1) := intervalIntegral.intervalIntegrable_cpow (Or.inr h0)
    rw [stepCell, intervalIntegral.integral_congr hsplit,
      intervalIntegral.integral_sub ((hint _).const_mul _) ((hint _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cpow (Or.inr ⟨hr1, h0⟩), integral_cpow (Or.inr ⟨hr2, h0⟩),
      show -(z + 1) + 1 = -z by ring, show -z + 1 = 1 - z by ring]
    push_cast
    field_simp
    ring
  induction m with
  | zero => simp [partialCharSum]
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, cell, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1),
      partialCharSum_succ]
    field_simp
    ring

/-! ### The Dirichlet series to the right of `re s = 1` -/

/-- The tail `∑_{n ≥ 2} n^(-σ)` is at most `1 / (σ - 1)`, so `L(s, χ)` is close to `1`. -/
lemma norm_LSeries_char_sub_one_le {M : ℕ} (ψ : DirichletCharacter ℂ M) (hs : 1 < s.re) :
    ‖LSeries (fun n : ℕ ↦ ψ n) s - 1‖ ≤ 1 / (s.re - 1) := by
  have hσ : 0 < s.re - 1 := sub_pos.2 hs
  have hsum : LSeriesSummable (fun n : ℕ ↦ ψ n) s := ψ.LSeriesSummable_of_one_lt_re hs
  have hhead : ∑ n ∈ Finset.range 2, LSeries.term (fun n : ℕ ↦ ψ n) s n = 1 := by
    simp [Finset.sum_range_succ, LSeries.term_def]
  have hsplit : LSeries (fun n : ℕ ↦ ψ n) s - 1 =
      ∑' k : ℕ, LSeries.term (fun n : ℕ ↦ ψ n) s (k + 2) := by
    rw [LSeries, ← hsum.sum_add_tsum_nat_add 2, hhead]
    ring
  have hmaj : HasSum (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (-(s.re - 1)) -
      ((k : ℝ) + 1 + 1) ^ (-(s.re - 1))) / (s.re - 1)) (1 / (s.re - 1)) := by
    have := (hasSum_cell_differences hσ 0).div_const (s.re - 1)
    simpa using this
  rw [hsplit]
  refine tsum_of_norm_bounded hmaj fun k ↦ ?_
  have hk : (0 : ℝ) < k + 1 := by positivity
  have h0 : (0 : ℝ) ∉ uIcc ((k : ℝ) + 1) ((k : ℝ) + 1 + 1) := by
    rw [uIcc_of_le (by linarith)]; exact fun h ↦ absurd h.1 (not_le.2 hk)
  have hterm : ‖LSeries.term (fun n : ℕ ↦ ψ n) s (k + 2)‖ ≤ ((k : ℝ) + 1 + 1) ^ (-s.re) := by
    rw [LSeries.norm_term_eq, ite_eq_right (by omega : k + 2 ≠ 0), Real.rpow_neg (by positivity),
      ← one_div]
    have e : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 1 + 1 := by push_cast; ring
    rw [e]
    exact div_le_div_of_nonneg_right (ψ.norm_le_one _) (by positivity)
  -- the last height of a decreasing cell is below its area
  have harea : ((k : ℝ) + 1 + 1) ^ (-s.re) ≤
      ∫ t in ((k : ℝ) + 1)..((k : ℝ) + 1 + 1), t ^ (-((s.re - 1) + 1)) := by
    have h := intervalIntegral.integral_mono_on (μ := volume)
      (by linarith : (k : ℝ) + 1 ≤ (k : ℝ) + 1 + 1) intervalIntegrable_const
      (intervalIntegral.intervalIntegrable_rpow (r := -((s.re - 1) + 1)) (Or.inr h0))
      (f := fun _ ↦ ((k : ℝ) + 1 + 1) ^ (-s.re)) fun t ht ↦ by
        rw [show -((s.re - 1) + 1) = -s.re by ring]
        exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hk ht.1) ht.2 (by linarith)
    simpa using h
  rw [integral_cell_rpow hk hσ.ne'] at harea
  exact hterm.trans harea

omit [NeZero N] in
lemma norm_LSeries_char_le {A : ℝ} (hA : 0 < A) (hs : 1 + 1 / A ≤ s.re) :
    ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ 1 + A := by
  have hs1 : 1 < s.re := by linarith [one_div_pos.2 hA]
  have hinv : 1 / (s.re - 1) ≤ A :=
    (one_div_le (sub_pos.2 hs1) hA).2 (by linarith)
  have h := norm_le_norm_sub_add (LSeries (fun n : ℕ ↦ χ n) s) 1
  rw [norm_one] at h
  linarith [norm_LSeries_char_sub_one_le χ hs1]

/-! ### The regularised L-function -/

/-- `𝖿_χ(s)` is `L(s, χ)`, times `(s - 1) / s` if `χ` is principal. -/
def regularL (s : ℂ) : ℂ := entireL χ s / if χ = 1 then s else 1

lemma differentiableAt_regularL (hs : 0 < s.re) : DifferentiableAt ℂ (regularL χ) s := by
  have he : DifferentiableAt ℂ (entireL χ) s := (analyticAt_entireL χ s).differentiableAt
  unfold regularL
  by_cases hχ : χ = 1
  · simp only [ite_eq_left hχ]
    exact he.div differentiableAt_id (ne_zero_of_re_pos hs)
  · simp only [ite_eq_right hχ, div_one]
    exact he

lemma regularL_eq (hs : 1 < s.re) :
    regularL χ s = LSeries (fun n : ℕ ↦ χ n) s / s * (s - if χ = 1 then 1 else 0) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; exact lt_irrefl _ hs
  rw [← χ.LFunction_eq_LSeries hs, regularL, entireL]
  by_cases hχ : χ = 1
  · simp only [ite_eq_left hχ]
    rw [hχ, LFunctionTrivChar₁, Function.update_of_ne hs1]
    simp only [LFunctionTrivChar]
    ring
  · simp only [ite_eq_right hχ]
    rw [div_one, sub_zero, div_mul_cancel₀ _ hs0]

lemma norm_sub_ite_le {p : Prop} [Decidable p] (hs : 1 / 2 ≤ s.re) :
    ‖s - if p then 1 else 0‖ ≤ ‖s‖ := by
  split_ifs
  · have h : normSq (s - 1) ≤ normSq s := by
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im]
      nlinarith
    rw [Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt h
  · simp

/-- `L(s, χ) = s (Φ(s) + κ / (s - 1))` for `re s > 1`: let the number of cells grow. -/
lemma LSeries_eq_stepTransform (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ χ n) s = s * (stepTransform χ s + charMean χ / (s - 1)) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; exact lt_irrefl _ hs
  have hΦ : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, stepCell χ k s) atTop
      (𝓝 (stepTransform χ s)) :=
    (summable_stepCell χ (zero_lt_one.trans hs)).hasSum.tendsto_sum_nat
  have hpartial (m : ℕ) : ∑ n ∈ Finset.Icc 1 m, χ n * (n : ℂ) ^ (-s) =
      ∑ n ∈ Finset.range (m + 1), LSeries.term (fun n : ℕ ↦ χ n) s n := by
    induction m with
    | zero => simp [LSeries.term_def]
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih,
        Finset.sum_range_succ _ (m + 1), LSeries.term_of_ne_zero (Nat.succ_ne_zero m), cpow_neg,
        ← div_eq_mul_inv]
  have hA : Tendsto (fun m : ℕ ↦ ∑ n ∈ Finset.Icc 1 m, χ n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n : ℕ ↦ χ n) s)) := by
    simp only [hpartial]
    exact (χ.LSeriesSummable_of_one_lt_re hs).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hdecay : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.2 hs)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1) :
        Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop)
    simpa only [neg_sub, Function.comp_def] using h
  have hpow (m : ℕ) : ‖((m + 1 : ℕ) : ℂ) ^ (1 - s)‖ = ((m + 1 : ℕ) : ℝ) ^ (1 - s.re) := by
    rw [norm_natCast_cpow_of_pos (Nat.succ_pos m), sub_re, one_re]
  have hB : Tendsto (fun m : ℕ ↦ partialCharSum χ m * ((m + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m ↦ ?_) hdecay
    have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos m), neg_re, sub_eq_add_neg,
      Real.rpow_add hm, Real.rpow_one]
    exact mul_le_mul_of_nonneg_right
      ((norm_partialCharSum_le χ m).trans (by exact_mod_cast Nat.le_succ m)) (by positivity)
  have hC : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) ^ (1 - s)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun m ↦ (hpow m).le) hdecay
  have hlim : Tendsto (fun m ↦ ∑ k ∈ Finset.range m, stepCell χ k s) atTop
      (𝓝 ((LSeries (fun n : ℕ ↦ χ n) s - 0) / s - charMean χ * (1 - 0) / (s - 1))) := by
    simp only [sum_range_stepCell χ hs0 hs1]
    exact ((hA.sub hB).div_const s).sub (((hC.const_sub 1).const_mul _).div_const _)
  rw [tendsto_nhds_unique hΦ hlim]
  field_simp
  ring

/-- **The area formula**: `𝖿_χ(s) = κ + (s - δ) Φ(s)` in `re s > 0`. -/
lemma regularL_eq_stepTransform (hs : 0 < s.re) :
    regularL χ s = charMean χ + (s - if χ = 1 then 1 else 0) * stepTransform χ s := by
  set g : ℂ → ℂ := fun z ↦ charMean χ + (z - if χ = 1 then 1 else 0) * stepTransform χ z with hg
  have far (z : ℂ) (hz : 1 < z.re) : regularL χ z = g z := by
    have hz0 : z ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hz)
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by rw [h, one_re] at hz; exact lt_irrefl _ hz
    rw [regularL_eq χ hz, LSeries_eq_stepTransform χ hz, mul_div_cancel_left₀ _ hz0]
    simp only [hg]
    by_cases hχ : χ = 1
    · simp only [ite_eq_left hχ]
      field_simp
      ring
    · simp only [ite_eq_right hχ, charMean_eq_zero χ hχ]
      ring
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_re_gt 0
  have h1 : AnalyticOnNhd ℂ (regularL χ) {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_regularL χ hz).differentiableWithinAt) hopen
  have h2 : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd (fun z hz ↦
      (((differentiableAt_id.sub_const _).mul (differentiableAt_stepTransform χ hz)).const_add
        _).differentiableWithinAt) hopen
  have hnear : regularL χ =ᶠ[𝓝 (2 : ℂ)] g :=
    eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far
  exact h1.eqOn_of_preconnected_of_eventuallyEq h2 (convex_halfSpace_re_gt 0).isPreconnected
    (by simp) hnear hs

/-- `|𝖿_χ(s)| ≤ 1 + 4 N |s|` in `re s ≥ 1 / 2`. -/
lemma norm_regularL_le_linear (hs : 1 / 2 ≤ s.re) : ‖regularL χ s‖ ≤ 1 + 4 * N * ‖s‖ := by
  have hσ : 0 < s.re := by linarith
  have hΦ : ‖stepTransform χ s‖ ≤ 4 * N := by
    have h := norm_tail_stepCell_le χ hσ 0
    simp only [add_zero, Nat.cast_zero, zero_add, Real.one_rpow, mul_one] at h
    refine h.trans ((div_le_iff₀ hσ).2 ?_)
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  rw [regularL_eq_stepTransform χ hσ]
  refine (norm_add_le _ _).trans (add_le_add (norm_charMean_le_one χ) ?_)
  rw [norm_mul, mul_comm (4 * (N : ℝ))]
  exact mul_le_mul (norm_sub_ite_le hs) hΦ (norm_nonneg _) (norm_nonneg _)

lemma norm_LSeries_le_mul_norm_regularL (hs : 1 < s.re) (hl : 1 ≤ l)
    (h_far : χ = 1 → 1 / l ≤ ‖s - 1‖) :
    ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ 2 * l * ‖regularL χ s‖ := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (zero_lt_one.trans hs)
  have hs_norm : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have key : ‖s‖ ≤ 2 * l * ‖s - if χ = 1 then 1 else 0‖ := by
    by_cases hχ : χ = 1
    · simp only [ite_eq_left hχ]
      have h1 : 1 ≤ l * ‖s - 1‖ := (div_le_iff₀' (by linarith)).1 (h_far hχ)
      have h2 := norm_le_norm_sub_add s 1
      rw [norm_one] at h2
      nlinarith [norm_nonneg (s - 1)]
    · simp only [ite_eq_right hχ, sub_zero]
      nlinarith
  have hf : ‖regularL χ s‖ * ‖s‖ =
      ‖LSeries (fun n : ℕ ↦ χ n) s‖ * ‖s - if χ = 1 then 1 else 0‖ := by
    rw [regularL_eq χ hs, norm_mul, norm_div]
    field_simp
  have hpos : 0 < ‖s - if χ = 1 then 1 else 0‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h ↦ ?_
    rw [← h, mul_zero] at key
    exact absurd key (not_le.2 hs_norm)
  refine le_of_mul_le_mul_right ?_ hpos
  rw [← hf]
  calc ‖regularL χ s‖ * ‖s‖
      ≤ ‖regularL χ s‖ * (2 * l * ‖s - if χ = 1 then 1 else 0‖) := by gcongr
    _ = _ := by ring

/-- Cut the cell series after `m ≥ N |z| - 1` cells. -/
lemma norm_regularL_le_truncated {z : ℂ} {m : ℕ} (hz : 1 / 2 ≤ z.re) (hz1 : z ≠ 1)
    (hm : N * ‖z‖ ≤ ((m + 1 : ℕ) : ℝ)) :
    ‖regularL χ z‖ ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-z.re) +
      6 * ((m + 1 : ℕ) : ℝ) ^ (1 - z.re) := by
  have hσ : 0 < z.re := by linarith
  have hz0 : z ≠ 0 := ne_zero_of_re_pos hσ
  have hM : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set A := ∑ n ∈ Finset.Icc 1 m, χ n * (n : ℂ) ^ (-z) with hA
  set B := partialCharSum χ m * ((m + 1 : ℕ) : ℂ) ^ (-z) with hB
  set T := ∑' k : ℕ, stepCell χ (k + m) z with hT
  set δ : ℂ := if χ = 1 then 1 else 0 with hδ
  have hsplit : stepTransform χ z = ∑ k ∈ Finset.range m, stepCell χ k z + T :=
    ((summable_stepCell χ hσ).sum_add_tsum_nat_add m).symm
  have hformula : regularL χ z = (z - δ) / z * (A - B) +
      charMean χ * ((m + 1 : ℕ) : ℂ) ^ (1 - z) + (z - δ) * T := by
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    rw [regularL_eq_stepTransform χ hσ, hsplit, sum_range_stepCell χ hz0 hz1, ← hA, ← hB, ← hδ]
    by_cases hχ : χ = 1
    · simp only [hδ, ite_eq_left hχ]
      field_simp
      ring
    · simp only [hδ, ite_eq_right hχ, charMean_eq_zero χ hχ]
      ring
  have hpow : ((m + 1 : ℕ) : ℝ) ^ (1 - z.re) =
      ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-z.re) := by
    rw [sub_eq_add_neg, Real.rpow_add hM, Real.rpow_one]
  have hδz : ‖z - δ‖ ≤ ‖z‖ := norm_sub_ite_le hz
  have h1 : ‖(z - δ) / z * (A - B)‖ ≤ ‖A‖ + ‖B‖ := by
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (norm_sub_le _ _)
    exact div_le_one_of_le₀ hδz (norm_nonneg _)
  have hAle : ‖A‖ ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-z.re) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
    rw [norm_mul, norm_natCast_cpow_of_pos (Finset.mem_Icc.1 hn).1, neg_re]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hBle : ‖B‖ ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - z.re) := by
    rw [hB, norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos m), neg_re, hpow]
    exact mul_le_mul_of_nonneg_right
      ((norm_partialCharSum_le χ m).trans (by exact_mod_cast Nat.le_succ m)) (by positivity)
  have h2 : ‖charMean χ * ((m + 1 : ℕ) : ℂ) ^ (1 - z)‖ ≤ ((m + 1 : ℕ) : ℝ) ^ (1 - z.re) := by
    rw [norm_mul, norm_natCast_cpow_of_pos (Nat.succ_pos m), sub_re, one_re]
    exact mul_le_of_le_one_left (by positivity) (norm_charMean_le_one χ)
  have h3 : ‖(z - δ) * T‖ ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ (1 - z.re) := by
    have hTle : ‖T‖ ≤ 4 * N * ((m + 1 : ℕ) : ℝ) ^ (-z.re) := by
      refine (norm_tail_stepCell_le χ hσ m).trans ?_
      have e : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hσ).2 ?_) (by positivity)
      nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    rw [norm_mul, hpow]
    calc ‖z - δ‖ * ‖T‖ ≤ ‖z‖ * (4 * N * ((m + 1 : ℕ) : ℝ) ^ (-z.re)) :=
          mul_le_mul hδz hTle (norm_nonneg _) (norm_nonneg _)
      _ = 4 * ((N * ‖z‖) * ((m + 1 : ℕ) : ℝ) ^ (-z.re)) := by ring
      _ ≤ _ := by gcongr
  rw [hformula]
  refine (norm_add₃_le).trans ?_
  linarith

/-- If `l ≥ 10¹⁰` and `N ≤ e^l`, then `|𝖿_χ(s)| ≤ l²` for `re s ≥ 1 - 1/l`, `|s| ≤ 3 e^l`. -/
lemma norm_regularL_le_sq (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 * rexp l) : ‖regularL χ s‖ ≤ l ^ 2 := by
  have hl0 : 0 < l := by linarith
  have hinv : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set E := rexp l with hE
  have hE1 : 1 ≤ E := Real.one_le_exp hl0.le
  set m : ℕ := ⌈4 * E ^ 2⌉₊ with hm
  set M : ℝ := ((m + 1 : ℕ) : ℝ) with hM
  have hM_ge : 4 * E ^ 2 ≤ M := by
    have := Nat.le_ceil (4 * E ^ 2)
    rw [hM, hm]; push_cast; linarith
  have hM_le : M ≤ 6 * E ^ 2 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * E ^ 2)
    rw [hM, hm]; push_cast
    nlinarith
  have hM1 : 1 ≤ M := by nlinarith
  -- the truncated bound, also at `s = 1` by continuity
  have trunc : ‖regularL χ s‖ ≤ ∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-s.re) +
      6 * M ^ (1 - s.re) := by
    by_cases hs1 : s = 1
    · subst hs1
      have hcont : ContinuousAt (fun z : ℂ ↦ ∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-z.re) +
          6 * M ^ (1 - z.re)) 1 := by
        refine (tendsto_finsetSum _ fun n hn ↦ ?_).add ?_
        · have hn0 : (n : ℝ) ≠ 0 := by
            exact_mod_cast (show n ≠ 0 by have := (Finset.mem_Icc.1 hn).1; omega)
          exact (Real.continuousAt_const_rpow hn0).comp
            Complex.continuous_re.continuousAt.neg
        · exact ((Real.continuousAt_const_rpow (by positivity)).comp
            (continuousAt_const.sub Complex.continuous_re.continuousAt)).const_mul 6
      refine le_of_tendsto_of_tendsto
        ((differentiableAt_regularL χ (by simp)).continuousAt.norm.tendsto.mono_left
          (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ)))
        (hcont.tendsto.mono_left nhdsWithin_le_nhds) ?_
      have hnear : ∀ᶠ z : ℂ in 𝓝 1, 1 / 2 < z.re ∧ ‖z‖ < 2 :=
        (Complex.continuous_re.continuousAt.eventually_const_lt (by norm_num)).and
          (continuous_norm.continuousAt.eventually_lt_const (by simp))
      filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with z hz hz1
      refine norm_regularL_le_truncated χ hz.1.le hz1 ?_
      calc (N : ℝ) * ‖z‖ ≤ E * 2 := mul_le_mul hN hz.2.le (norm_nonneg _) (by positivity)
        _ ≤ 4 * E ^ 2 := by nlinarith
        _ ≤ M := hM_ge
    · refine norm_regularL_le_truncated χ (by linarith) hs1 ?_
      calc (N : ℝ) * ‖s‖ ≤ E * (3 * E) := mul_le_mul hN h_norm (norm_nonneg _) (by positivity)
        _ ≤ 4 * E ^ 2 := by nlinarith
        _ ≤ M := hM_ge
  have hroot : M ^ (1 / l) ≤ 27 := by
    have h6 : (6 : ℝ) ^ (1 / l) ≤ 3 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 / l ≤ 1 / 2)).trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]
      norm_num
    have he : (E ^ 2) ^ (1 / l) ≤ 9 := by
      have : (E ^ 2) ^ (1 / l) = rexp 1 ^ 2 := by
        rw [hE, ← Real.exp_nat_mul, ← Real.exp_mul, ← Real.exp_nat_mul]
        congr 1
        field_simp
      rw [this]
      nlinarith [Real.exp_one_lt_three, Real.exp_pos 1]
    calc M ^ (1 / l) ≤ (6 * E ^ 2) ^ (1 / l) :=
          Real.rpow_le_rpow (by positivity) hM_le (by positivity)
      _ = 6 ^ (1 / l) * (E ^ 2) ^ (1 / l) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 3 * 9 := mul_le_mul h6 he (by positivity) (by norm_num)
      _ = 27 := by norm_num
  have hpowM : M ^ (1 - s.re) ≤ 27 :=
    (Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)).trans hroot
  have hharm : ∑ n ∈ Finset.Icc 1 m, (n : ℝ)⁻¹ ≤ 1 + Real.log m := by
    have h := harmonic_le_one_add_log m
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  have hlog : Real.log m ≤ 2 * l + 2 := by
    have hm0 : (0 : ℝ) < m := by
      exact_mod_cast Nat.ceil_pos.2 (by positivity : (0 : ℝ) < 4 * E ^ 2)
    have h6 : (6 : ℝ) ≤ rexp 2 := by
      have h1 := Real.exp_one_gt_d9
      have : rexp 2 = rexp 1 * rexp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.log_le_iff_le_exp hm0, Real.exp_add, two_mul, Real.exp_add, ← hE]
    have hmM : (m : ℝ) ≤ M := by rw [hM]; exact_mod_cast Nat.le_succ m
    nlinarith [mul_le_mul_of_nonneg_left h6 (sq_nonneg E)]
  have hhead : ∑ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-s.re) ≤ 27 * (2 * l + 3) := by
    have hterm : ∀ n ∈ Finset.Icc 1 m, (n : ℝ) ^ (-s.re) ≤ 27 * (n : ℝ)⁻¹ := by
      intro n hn
      obtain ⟨hn1, hnm⟩ := Finset.mem_Icc.1 hn
      have hn1' : (1 : ℝ) ≤ n := mod_cast hn1
      have hnM : (n : ℝ) ≤ M := by rw [hM]; exact_mod_cast hnm.trans (Nat.le_succ m)
      have e : (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (1 - s.re) * (n : ℝ)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_one]
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact ((Real.rpow_le_rpow_of_exponent_le hn1' (by linarith)).trans
        (Real.rpow_le_rpow (by positivity) hnM (by positivity))).trans hroot
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  nlinarith

/-- Cauchy's estimate on the circle of radius `1 / (2l)`. -/
lemma norm_deriv_regularL_le (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) (h_re : 1 - 1 / l / 2 ≤ s.re)
    (h_norm : ‖s‖ ≤ 2 * rexp l) : ‖deriv (regularL χ) s‖ ≤ 2 * l ^ 3 := by
  have hl0 : 0 < l := by linarith
  have hinv : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set r : ℝ := 1 / l / 2 with hr
  have hr0 : 0 < r := by positivity
  have hexp := Real.add_one_le_exp l
  have inside (z : ℂ) (hz : z ∈ closedBall s r) :
      0 < z.re ∧ 1 - 1 / l ≤ z.re ∧ ‖z‖ ≤ 3 * rexp l := by
    rw [mem_closedBall_iff_norm] at hz
    have h1 := (abs_le.1 ((abs_re_le_norm (z - s)).trans hz)).1
    rw [sub_re] at h1
    have h2 := norm_le_norm_sub_add z s
    exact ⟨by linarith, by linarith, by linarith⟩
  have hdiff : DiffContOnCl ℂ (regularL χ) (ball s r) :=
    DifferentiableOn.diffContOnCl_ball (U := closedBall s r) (fun z hz ↦
      (differentiableAt_regularL χ (inside z hz).1).differentiableWithinAt) subset_rfl
  refine (norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdiff (C := l ^ 2) fun z hz ↦ ?_).trans_eq
    (by rw [hr]; field_simp)
  obtain ⟨-, hre, hnorm⟩ := inside z (sphere_subset_closedBall hz)
  exact norm_regularL_le_sq χ hl hN hre hnorm

end New

end
