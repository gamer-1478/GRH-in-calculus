import Lib.Analytic.EntireLFunction

/-!
# The weighted prime error term and its poles at zeros of L-functions

Model: the weighted prime sum is a step function on `ℝ`; its Dirichlet series is the
Laplace–Stieltjes integral of that step function (one indicator `v > log n` per jump, sum and
integral exchanged); a residue class is picked out by a rotation average over characters; residues
are limits `(z - ρ) f'/f → ord_ρ f` read off from the factorisation `f = (z - ρ)^m g`.
-/

noncomputable section

open ArithmeticFunction DirichletCharacter Complex Finset Filter MeasureTheory Nat Real Topology

namespace New

variable (d : ℕ) [Fact d.Prime] (q : ℕ)

/-! ### Weights, step functions, remainder -/

/-- `λ(n) = Λ(n) (1 - (n/d))` if `n ≡ 1 (mod q)`, and `0` otherwise. -/
def lambdaKResidueClass (n : ℕ) : ℝ :=
  if (n : ZMod q) = 1 then Λ n * (1 - (legendreSym d n : ℝ)) else 0

/-- `y ^ (-r) ∑_{1 ≤ n ≤ y} λ(n) n ^ (r - 1)`. -/
def lambdaKSum (r : ℕ) (y : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊y⌋₊, lambdaKResidueClass d q n / n * n ^ r) / y ^ r

/-- `G_q(s) = (∑_ψ (L_{ψχ}'/L_{ψχ} - L_ψ'/L_ψ)(s) - 1) / φ(q)`. -/
def logDerivMean [NeZero q] (s : ℂ) : ℂ :=
  (∑ ψ : DirichletCharacter ℂ q,
    (deriv (entireL (quadTwist ψ d)) s / entireL (quadTwist ψ d) s -
      deriv (entireL ψ) s / entireL ψ s) - 1) / φ q

/-- `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - re G_q(1)`. -/
def primeRemainder [NeZero q] (x : ℝ) : ℝ :=
  lambdaKSum d q 0 x - lambdaKSum d q 1 x - x.log / φ q - re (logDerivMean d q 1)

lemma one_sub_legendreSym_mem_Icc (n : ℕ) : 1 - (legendreSym d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  by_cases h0 : ((n : ℤ) : ZMod d) = 0
  · rw [(legendreSym.eq_zero_iff d n).2 h0]
    norm_num
  · rcases legendreSym.eq_one_or_neg_one d h0 with h | h <;> rw [h] <;> norm_num

lemma one_sub_chiK_mem_Icc (n : ℕ) : 1 - (chiK d n : ℝ) ∈ Set.Icc (0 : ℝ) 2 := by
  simpa [chiK_eq_legendreSym] using one_sub_legendreSym_mem_Icc d n

lemma lambdaKResidueClass_nonneg (n : ℕ) : 0 ≤ lambdaKResidueClass d q n := by
  rw [lambdaKResidueClass]
  refine ite_nonneg ?_ ?_
  exacts [mul_nonneg vonMangoldt_nonneg (one_sub_legendreSym_mem_Icc d n).1, le_rfl]

variable {d q} in
lemma lambdaKResidueClass_le_two_mul_vonMangoldt (n : ℕ) :
    lambdaKResidueClass d q n ≤ 2 * vonMangoldt n := by
  have h0 : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
  have h2 := (one_sub_legendreSym_mem_Icc d n).2
  unfold lambdaKResidueClass
  split_ifs
  · nlinarith
  · linarith

lemma lambdaKResidueClass_le_two_mul (n : ℕ) : lambdaKResidueClass d q n ≤ 2 * n := by
  have h1 := lambdaKResidueClass_le_two_mul_vonMangoldt (d := d) (q := q) n
  have h2 : (Λ n : ℝ) ≤ n := vonMangoldt_le_log.trans (Real.log_le_self n.cast_nonneg)
  linarith

/-- Lattice points under the hyperbola `d k ≤ N`, weighted by `Λ(d)`:
`log N! = ∑_{d ≤ N} Λ(d) ⌊N/d⌋`. -/
lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ m ∈ Ioc 0 N, Real.log m = ∑ k ∈ Ioc 0 N, Λ k * ((N / k : ℕ) : ℝ) := by
  induction N with
  | zero => simp [Finset.Ioc_self]
  | succ N ih =>
    have hstep (k : ℕ) : Λ k * (((N + 1) / k : ℕ) : ℝ) =
        Λ k * ((N / k : ℕ) : ℝ) + if k ∣ N + 1 then Λ k else 0 := by
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    have hdiv : (Ioc 0 (N + 1)).filter (· ∣ N + 1) = (N + 1).divisors := by
      ext k
      simp only [mem_filter, mem_Ioc, Nat.mem_divisors]
      exact ⟨fun h ↦ ⟨h.2, N.succ_ne_zero⟩,
        fun h ↦ ⟨⟨Nat.pos_of_dvd_of_pos h.1 N.succ_pos, Nat.le_of_dvd N.succ_pos h.1⟩, h.1⟩⟩
    rw [sum_congr rfl fun k (_ : k ∈ Ioc 0 (N + 1)) ↦ hstep k, sum_add_distrib, ← sum_filter,
      hdiv, vonMangoldt_sum, sum_Ioc_succ_top (Nat.zero_le N),
      sum_Ioc_succ_top (Nat.zero_le N), ih, Nat.div_eq_of_lt N.lt_succ_self]
    simp

/-- Mertens: `∑_{n ≤ N} Λ(n)/n ≤ 2 log N`. -/
lemma sum_vonMangoldt_div_le (N : ℕ) : ∑ n ∈ Ioc 0 N, vonMangoldt n / n ≤ 2 * Real.log N := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp [Finset.Ioc_self]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hterm : ∀ k ∈ Ioc 0 N, (N : ℝ) * (Λ k / k) ≤ 2 * (Λ k * ((N / k : ℕ) : ℝ)) := by
    intro k hk
    obtain ⟨hk0, hkN⟩ := mem_Ioc.1 hk
    have hnat : N ≤ 2 * (N / k) * k := by
      have h1 := Nat.lt_div_mul_add (a := N) hk0
      have h2 : k ≤ N / k * k := by
        simpa using Nat.mul_le_mul_right k (Nat.div_pos hkN hk0)
      nlinarith
    have hreal : (N : ℝ) / k ≤ 2 * ((N / k : ℕ) : ℝ) := by
      rw [div_le_iff₀ (Nat.cast_pos.2 hk0)]
      exact_mod_cast hnat
    have := mul_le_mul_of_nonneg_left hreal (vonMangoldt_nonneg (n := k))
    calc (N : ℝ) * (Λ k / k) = Λ k * (N / k) := by ring
      _ ≤ Λ k * (2 * ((N / k : ℕ) : ℝ)) := this
      _ = _ := by ring
  have hlog : ∑ m ∈ Ioc 0 N, Real.log m ≤ N * Real.log N := by
    have := sum_le_card_nsmul (Ioc 0 N) (fun m : ℕ ↦ Real.log m) (Real.log N) fun m hm ↦
      Real.log_le_log (Nat.cast_pos.2 (mem_Ioc.1 hm).1) (Nat.cast_le.2 (mem_Ioc.1 hm).2)
    simpa using this
  refine le_of_mul_le_mul_left ?_ hN'
  rw [mul_sum]
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum, ← sum_log_eq_sum_vonMangoldt_mul_div]
  linarith

lemma lambdaKResidueClass_nonneg_and_abs_le (n : ℕ) :
    0 ≤ lambdaKResidueClass d q n ∧ |lambdaKResidueClass d q n| ≤ 2 * n := by
  have h := lambdaKResidueClass_nonneg d q n
  rw [abs_of_nonneg h]
  exact ⟨h, lambdaKResidueClass_le_two_mul d q n⟩

/-- `λ(n)/n ∈ [0, 2]`: the height of one unit of the step function. -/
lemma lambdaKResidueClass_div_mem_Icc (n : ℕ) :
    lambdaKResidueClass d q n / n ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨div_nonneg (lambdaKResidueClass_nonneg d q n) n.cast_nonneg,
    div_le_of_le_mul₀ n.cast_nonneg zero_le_two (lambdaKResidueClass_le_two_mul d q n)⟩

/-- Each term is `λ(n)/n · (n/y)^r` with `n ≤ y`. -/
lemma abs_lambdaKSum_exp_le (r : ℕ) (v : ℝ) : |lambdaKSum d q r (rexp v)| ≤ 2 * rexp v := by
  have hterm : ∀ n ∈ Icc 1 ⌊rexp v⌋₊,
      |lambdaKResidueClass d q n / n * ((n : ℝ) / rexp v) ^ r| ≤ 2 := by
    intro n hn
    obtain ⟨h0, h2⟩ := lambdaKResidueClass_div_mem_Icc d q n
    have hle : (n : ℝ) / rexp v ≤ 1 := (div_le_one (Real.exp_pos v)).2
      ((Nat.le_floor_iff (Real.exp_nonneg v)).1 (mem_Icc.1 hn).2)
    have hnn : (0 : ℝ) ≤ (n : ℝ) / rexp v := by positivity
    rw [abs_of_nonneg (mul_nonneg h0 (pow_nonneg hnn r))]
    exact (mul_le_of_le_one_right h0 (pow_le_one₀ hnn hle)).trans h2
  have hrw : lambdaKSum d q r (rexp v) =
      ∑ n ∈ Icc 1 ⌊rexp v⌋₊, lambdaKResidueClass d q n / n * ((n : ℝ) / rexp v) ^ r := by
    rw [lambdaKSum, sum_div]
    exact sum_congr rfl fun n _ ↦ by rw [div_pow, mul_div_assoc]
  rw [hrw]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_nonneg v)) zero_le_two

/-- The smoothed count: `S₀(y) - S₁(y) = ∑_{n ≤ y} λ(n) (1/n - 1/y)`. -/
lemma lambdaKSum_zero_sub_one (y : ℝ) :
    lambdaKSum d q 0 y - lambdaKSum d q 1 y =
      ∑ n ∈ Icc 1 ⌊y⌋₊, lambdaKResidueClass d q n * (1 / n - 1 / y) := by
  simp only [lambdaKSum, pow_zero, mul_one, div_one, pow_one]
  rw [sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun n hn ↦ ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (mem_Icc.1 hn).1)
  rw [div_mul_cancel₀ _ hn0]
  ring

lemma measurable_lambdaKSum (r : ℕ) : Measurable (lambdaKSum d q r) :=
  ((measurable_from_nat (f := fun N ↦
    ∑ n ∈ Icc 1 N, lambdaKResidueClass d q n / n * n ^ r)).comp Nat.measurable_floor).div
      (measurable_id.pow_const r)

variable [NeZero q]

lemma re_logDerivMean_one_eq_add_re_logDeriv : (logDerivMean d 1 1).re =
    -1 - eulerMascheroniConstant + (logDeriv (entireL (quadTwist (N := 1) 1 d)) 1).re := by
  -- both sides are entire and agree away from `1`
  have h_zeta : entireL (1 : DirichletCharacter ℂ 1) = riemannZeta₁ := by
    refine Continuous.ext_on (dense_compl_singleton (1 : ℂ))
      (Differentiable.continuous fun s ↦ (analyticAt_entireL _ s).differentiableAt)
      differentiable_riemannZeta₁.continuous fun s (hs : s ≠ 1) ↦ ?_
    simp [entireL, LFunctionTrivChar₁, Function.update_of_ne hs, LFunctionTrivChar,
      riemannZeta_eq_inv_sub_mul hs, mul_inv_cancel_left₀ (sub_ne_zero.2 hs)]
  have h_gamma : logDeriv riemannZeta₁ 1 = (eulerMascheroniConstant : ℂ) := by
    simp [logDeriv_apply]
  have h_sum : logDerivMean d 1 1 =
      logDeriv (entireL (quadTwist (N := 1) 1 d)) 1 - (eulerMascheroniConstant : ℂ) - 1 := by
    rw [logDerivMean, Fintype.sum_subsingleton _ (1 : DirichletCharacter ℂ 1), h_zeta, ← h_gamma]
    simp [logDeriv_apply]
  rw [h_sum]
  simp only [sub_re, ofReal_re, one_re]
  ring

lemma re_logDerivMean_one : (logDerivMean d 1 1).re = -1 - chowlaSelbergConst d := by
  rw [re_logDerivMean_one_eq_add_re_logDeriv, chowlaSelbergConst]
  ring

/-- `G_q` is analytic wherever none of the `L`-functions vanishes. -/
lemma analyticAt_logDerivMean_of_forall_ne {s : ℂ}
    (h_char : ∀ ψ : DirichletCharacter ℂ q, entireL ψ s ≠ 0)
    (h_twist : ∀ ψ : DirichletCharacter ℂ q, entireL (quadTwist ψ d) s ≠ 0) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  have hφ : (φ q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (totient_pos.2 (NeZero.pos q)).ne'
  refine AnalyticAt.div (AnalyticAt.sub (Finset.analyticAt_fun_sum _ fun ψ _ ↦ ?_)
    analyticAt_const) analyticAt_const hφ
  exact (((analyticAt_entireL (quadTwist ψ d) s).deriv.div (analyticAt_entireL _ s)
    (h_twist ψ))).sub ((analyticAt_entireL ψ s).deriv.div (analyticAt_entireL _ s) (h_char ψ))

lemma analyticAt_logDerivMean_of_one_le_re {s : ℂ} (hs : 1 ≤ s.re) :
    AnalyticAt ℂ (logDerivMean d q) s :=
  analyticAt_logDerivMean_of_forall_ne d q (fun _ ↦ entireL_ne_zero _ hs)
    fun _ ↦ entireL_ne_zero _ hs

lemma abs_primeRemainder_exp_le {v : ℝ} (hv : 0 ≤ v) :
    |primeRemainder d q (rexp v)| ≤ (|re (logDerivMean d q 1)| + 5) * rexp v := by
  set c : ℝ := re (logDerivMean d q 1) with hc
  have hy1 : 1 ≤ rexp v := Real.one_le_exp hv
  set D : ℝ := lambdaKSum d q 0 (rexp v) - lambdaKSum d q 1 (rexp v) with hD
  have hD_abs : |D| ≤ 2 * rexp v := by
    have hbox : ∀ n ∈ Icc 1 ⌊rexp v⌋₊,
        lambdaKResidueClass d q n * (1 / n - 1 / rexp v) ∈ Set.Icc (0 : ℝ) 2 := by
      intro n hn
      have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (mem_Icc.1 hn).1
      have hny : (n : ℝ) ≤ rexp v :=
        (Nat.le_floor_iff (Real.exp_nonneg v)).1 (mem_Icc.1 hn).2
      have hgap : 0 ≤ 1 / (n : ℝ) - 1 / rexp v := sub_nonneg.2 (one_div_le_one_div_of_le hn0 hny)
      refine ⟨mul_nonneg (lambdaKResidueClass_nonneg d q n) hgap, ?_⟩
      refine le_trans ?_ (lambdaKResidueClass_div_mem_Icc d q n).2
      rw [div_eq_mul_one_div (lambdaKResidueClass d q n)]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
        (lambdaKResidueClass_nonneg d q n)
    rw [hD, lambdaKSum_zero_sub_one, abs_of_nonneg (sum_nonneg fun n hn ↦ (hbox n hn).1)]
    refine (sum_le_card_nsmul _ _ _ fun n hn ↦ (hbox n hn).2).trans ?_
    rw [Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel, mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le (Real.exp_nonneg v)) zero_le_two
  have hlog : |v / φ q| ≤ rexp v := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_self hv (mod_cast totient_pos.2 (NeZero.pos q))).trans
      (by linarith [Real.add_one_le_exp v])
  have htri : |primeRemainder d q (rexp v)| ≤ |D| + |v / φ q| + |c| := by
    rw [primeRemainder, Real.log_exp, ← hD, ← hc]
    exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  nlinarith [abs_nonneg c, Real.exp_nonneg v]

variable {d q}

/-- `R_q(z) = ∑_{n ≤ A} λ(n) (1/n - 1/z)⁺ - log z / φ(q) - c_q` for `A ≥ ⌊z⌋`. -/
lemma primeRemainder_eq_sum_posPart {A : ℕ} {z : ℝ} (hz_pos : 0 < z) (hz_le : ⌊z⌋₊ ≤ A) :
    primeRemainder d q z = ∑ n ∈ Icc 1 A,
      lambdaKResidueClass d q n * (1 / n - 1 / z)⁺ - z.log / φ q -
      re (logDerivMean d q 1) := by
  have hset : Icc 1 ⌊z⌋₊ = (Icc 1 A).filter (fun n : ℕ ↦ (n : ℝ) ≤ z) := by
    ext n
    simp only [mem_filter, mem_Icc, ← Nat.le_floor_iff hz_pos.le]
    omega
  rw [primeRemainder, lambdaKSum_zero_sub_one, hset, sum_filter]
  congr 2
  refine sum_congr rfl fun n hn ↦ ?_
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (mem_Icc.1 hn).1
  split_ifs with h
  · rw [posPart_of_nonneg (sub_nonneg.2 (one_div_le_one_div_of_le hn0 h))]
  · rw [posPart_of_nonpos (sub_nonpos.2 (one_div_le_one_div_of_le hz_pos (le_of_not_ge h))),
      mul_zero]

lemma primeRemainder_eq_sum (A : ℕ) {z : ℝ} (hz_pos : 0 < z) (hz_le : z ≤ A) :
    primeRemainder d q z = ∑ n ∈ Icc 1 A,
      lambdaKResidueClass d q n * (A / n - A / z)⁺ / A - z.log / φ q -
      re (logDerivMean d q 1) := by
  have hA : (0 : ℝ) < A := hz_pos.trans_le hz_le
  rw [primeRemainder_eq_sum_posPart hz_pos (Nat.floor_le_of_le hz_le)]
  congr 2
  refine sum_congr rfl fun n _ ↦ ?_
  have h : ((A : ℝ) / n - A / z)⁺ = A * (1 / n - 1 / z)⁺ := by
    rw [posPart_def, posPart_def]
    change max _ 0 = _ * max _ 0
    rw [mul_max_of_nonneg _ _ hA.le, mul_zero, mul_sub, mul_one_div, mul_one_div]
  rw [h, mul_left_comm, mul_div_cancel_left₀ _ hA.ne']

/-! ### The Dirichlet series as a Laplace–Stieltjes integral -/

omit [NeZero q] in
/-- `∑ λ(n) n^{-s} = (s + r - 1) ∫₀^∞ S_r(e^v) e^{(1-s)v} dv`: the step function has a jump at each
`v = log n`, and `∫_{log n}^∞ e^{-(s+r-1)v} dv = n^{-(s+r-1)}/(s+r-1)`. -/
lemma LSeries_lambdaKResidueClass {s : ℂ} (hs : 2 < s.re) (r : ℕ) :
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s =
      (s + r - 1) *
        ∫ v : ℝ in Set.Ioi 0, lambdaKSum d q r (rexp v) * Complex.exp ((1 - s) * v) := by
  set a : ℂ := -(s + r - 1) with ha_def
  have ha_re : a.re = 1 - s.re - r := by simp [ha_def]; ring
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have ha : a.re < 0 := by rw [ha_re]; linarith
  have ha0 : s + r - 1 ≠ 0 := fun h ↦ by simp [ha_def, h] at ha
  set c : ℕ → ℂ := fun n ↦ ((lambdaKResidueClass d q n / n * n ^ r : ℝ) : ℂ) with hc
  set g : ℕ → ℝ → ℂ := fun n ↦
    (Set.Ioi (Real.log n)).indicator fun v ↦ c n * cexp (a * v) with hg
  have hset (n : ℕ) : Set.Ioi (0 : ℝ) ∩ Set.Ioi (Real.log n) = Set.Ioi (Real.log n) :=
    Set.inter_eq_right.2 (Set.Ioi_subset_Ioi (Real.log_natCast_nonneg n))
  have hint (n : ℕ) : IntegrableOn (g n) (Set.Ioi 0) :=
    ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul (c n)).indicator measurableSet_Ioi
  -- one jump
  have hval (n : ℕ) : ∫ v in Set.Ioi (0 : ℝ), g n v =
      LSeries.term (fun n : ℕ ↦ (lambdaKResidueClass d q n : ℂ)) s n / (s + r - 1) := by
    simp only [hg]
    rw [setIntegral_indicator measurableSet_Ioi, hset, integral_const_mul,
      integral_exp_mul_complex_Ioi ha]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hc]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
    have hexp : cexp (a * (Real.log n : ℂ)) = (n : ℂ) ^ a := by
      rw [Complex.cpow_def_of_ne_zero hnC, Complex.natCast_log, mul_comm]
    have hpow : (n : ℂ) ^ a = (n : ℂ) / ((n : ℂ) ^ s * (n : ℂ) ^ r) := by
      rw [ha_def, show -(s + r - 1) = 1 - (s + r) by ring, Complex.cpow_sub _ _ hnC,
        Complex.cpow_one, Complex.cpow_add _ _ hnC, Complex.cpow_natCast]
    have hns : (n : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hnC]
    rw [hexp, hpow, LSeries.term_of_ne_zero hn, ha_def, neg_div_neg_eq]
    simp only [hc]
    push_cast
    field_simp
  -- absolute convergence of the sum of the jumps
  have hnorm (n : ℕ) : ∫ v in Set.Ioi (0 : ℝ), ‖g n v‖ ≤ 2 * (n : ℝ) ^ (1 - s.re) := by
    have hpt : (fun v ↦ ‖g n v‖) =
        (Set.Ioi (Real.log n)).indicator fun v ↦ ‖c n‖ * Real.exp (a.re * v) := by
      funext v
      simp only [hg]
      rw [norm_indicator_eq_indicator_norm]
      simp [Complex.norm_exp]
    rw [hpt, setIntegral_indicator measurableSet_Ioi, hset, integral_const_mul,
      integral_exp_mul_Ioi ha]
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hc]
      positivity
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    obtain ⟨h0, h2⟩ := lambdaKResidueClass_div_mem_Icc d q n
    have hcn : ‖c n‖ = lambdaKResidueClass d q n / n * (n : ℝ) ^ r := by
      simp only [hc, Complex.norm_real]
      exact Real.norm_of_nonneg (mul_nonneg h0 (by positivity))
    have hexp : Real.exp (a.re * Real.log n) = (n : ℝ) ^ (1 - s.re - r) := by
      rw [Real.rpow_def_of_pos hn', ha_re, mul_comm]
    have hmerge : (n : ℝ) ^ r * (n : ℝ) ^ (1 - s.re - r) = (n : ℝ) ^ (1 - s.re) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn']
      congr 1
      ring
    have hden : 1 ≤ -a.re := by rw [ha_re]; linarith
    have hP : (0 : ℝ) ≤ (n : ℝ) ^ (1 - s.re) := Real.rpow_nonneg hn'.le _
    calc ‖c n‖ * (-Real.exp (a.re * Real.log n) / a.re)
        = lambdaKResidueClass d q n / n * (n : ℝ) ^ (1 - s.re) / (-a.re) := by
          rw [hcn, hexp, ← hmerge, neg_div, div_neg]
          ring
      _ ≤ lambdaKResidueClass d q n / n * (n : ℝ) ^ (1 - s.re) :=
          div_le_self (mul_nonneg h0 hP) hden
      _ ≤ 2 * (n : ℝ) ^ (1 - s.re) := mul_le_mul_of_nonneg_right h2 hP
  have hsum : Summable fun n ↦ ∫ v in Set.Ioi (0 : ℝ), ‖g n v‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm
      ((Real.summable_nat_rpow.2 (by linarith)).mul_left 2)
  have hswap := integral_tsum_of_summable_integral_norm
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (F := g) hint hsum
  -- the jumps add up to the step function
  have hae : ∀ᵐ v ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∑' n, g n v = lambdaKSum d q r (rexp v) * cexp ((1 - s) * v) := by
    have hne : ∀ᵐ v : ℝ, ∀ n : ℕ, v ≠ Real.log n := ae_all_iff.2 fun n ↦ volume.ae_ne _
    filter_upwards [ae_restrict_of_ae hne] with v hv
    have hin : ∀ n ∈ Icc 1 ⌊rexp v⌋₊, g n v = c n * cexp (a * v) := by
      intro n hn
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (mem_Icc.1 hn).1
      have hle : Real.log n ≤ v := (Real.log_le_iff_le_exp hn').2
        ((Nat.le_floor_iff (Real.exp_nonneg v)).1 (mem_Icc.1 hn).2)
      exact Set.indicator_of_mem (lt_of_le_of_ne hle (hv n).symm) _
    have hout : ∀ n ∉ Icc 1 ⌊rexp v⌋₊, g n v = 0 := by
      intro n hn
      rcases n.eq_zero_or_pos with rfl | hn0
      · simp [hg, hc]
      have hlt : rexp v < n := Nat.lt_of_floor_lt (by simp only [mem_Icc] at hn; omega)
      have : v ≤ Real.log n := (Real.le_log_iff_exp_le (Nat.cast_pos.2 hn0)).2 hlt.le
      exact Set.indicator_of_notMem (not_lt.2 this) _
    have hexp : cexp (a * v) = cexp ((1 - s) * v) / cexp v ^ r := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_sub, ha_def]
      congr 1
      ring
    rw [tsum_eq_sum hout, sum_congr rfl hin, ← sum_mul, hexp]
    simp only [lambdaKSum, hc]
    push_cast [Complex.ofReal_exp]
    ring
  rw [← integral_congr_ae hae, ← hswap, tsum_congr hval, tsum_div_const,
    mul_div_cancel₀ _ ha0, LSeries]

/-! ### The residue class as a rotation average -/

/-- `λ(n) = φ(q)⁻¹ ∑_ψ (ψ(n) Λ(n) - ψ(n) (n/d) Λ(n))`: for `n ≢ 1` multiplying all characters by
one with `χ(n) ≠ 1` rotates the sum onto itself, so it vanishes. -/
lemma lambdaKResidueClass_eq_charMean (n : ℕ) :
    (lambdaKResidueClass d q n : ℂ) = (φ q : ℂ)⁻¹ *
      ∑ ψ : DirichletCharacter ℂ q,
        (ψ n * vonMangoldt n - quadTwist ψ d n * vonMangoldt n) := by
  have h_factor : ∑ ψ : DirichletCharacter ℂ q,
      (ψ n * vonMangoldt n - quadTwist ψ d n * vonMangoldt n) =
      (∑ ψ : DirichletCharacter ℂ q, ψ n) * (vonMangoldt n * (1 - legendreSym d n)) := by
    rw [sum_mul]
    refine sum_congr rfl fun ψ _ ↦ ?_
    have h_twist : quadTwist ψ d n = ψ n * legendreSym d n := mod_cast quadTwist_apply ψ d n
    rw [h_twist]
    ring
  have h_phi : (φ q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (totient_pos.2 (NeZero.pos q)).ne'
  rw [h_factor, lambdaKResidueClass]
  split_ifs with h
  · have hsum : ∑ ψ : DirichletCharacter ℂ q, ψ n = (φ q : ℂ) := by
      rw [h]
      simp only [map_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
    rw [hsum, inv_mul_cancel_left₀ h_phi]
    push_cast
    ring
  · obtain ⟨χ, hχ⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ h
    have hrot : χ n * ∑ ψ : DirichletCharacter ℂ q, ψ n = ∑ ψ : DirichletCharacter ℂ q, ψ n := by
      rw [mul_sum]
      exact Equiv.sum_comp (Equiv.mulLeft χ) fun ψ : DirichletCharacter ℂ q ↦ ψ n
    have hzero : ∑ ψ : DirichletCharacter ℂ q, ψ n = 0 := by
      have : (χ n - 1) * ∑ ψ : DirichletCharacter ℂ q, ψ n = 0 := by
        rw [sub_mul, one_mul, hrot, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hχ)
    simp [hzero]

/-- For odd `d` prime to `q` and `re s > 1`: `∑ λ(n) n^{-s} = s/(φ(q)(s-1)) + G_q(s)`. -/
lemma LSeries_lambdaKResidueClass_eq_add_logDerivMean (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s =
      s / (φ q * (s - 1)) + logDerivMean d q s := by
  have h_term (n : ℕ) : LSeries.term (fun n : ℕ ↦ (lambdaKResidueClass d q n : ℂ)) s n =
      (φ q : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        (LSeries.term (fun n : ℕ ↦ ψ n * vonMangoldt n) s n -
          LSeries.term (fun n : ℕ ↦ quadTwist ψ d n * vonMangoldt n) s n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [LSeries.term_of_ne_zero hn, ← sub_div, ← Finset.sum_div,
      lambdaKResidueClass_eq_charMean n]
    rw [mul_div_assoc]
  have h_all := (hasSum_sum (s := (univ : Finset (DirichletCharacter ℂ q))) fun ψ _ ↦
    HasSum.sub (LSeriesHasSum_mul_vonMangoldt ψ hs)
      (LSeriesHasSum_mul_vonMangoldt (quadTwist ψ d) hs)).mul_left (φ q : ℂ)⁻¹
  have h_value : LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s =
      (φ q : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ q,
        ((if ψ = 1 then 1 / (s - 1) else 0) +
          (deriv (entireL (quadTwist ψ d)) s / entireL (quadTwist ψ d) s -
            deriv (entireL ψ) s / entireL ψ s)) := by
    rw [LSeries, tsum_congr h_term, h_all.tsum_eq]
    congr 1
    refine sum_congr rfl fun ψ _ ↦ ?_
    rw [ite_eq_right (quadTwist_ne_one ψ d hd h_cop), logDeriv_apply, logDeriv_apply]
    split_ifs <;> ring
  have h_phi : (φ q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (totient_pos.2 (NeZero.pos q)).ne'
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hs
  rw [h_value, sum_add_distrib, sum_ite_eq' univ (1 : DirichletCharacter ℂ q),
    ite_eq_left (mem_univ _), logDerivMean]
  field_simp
  ring

/-- `∫₀^∞ R_q(e^v) e^{(1-s)v} dv = (G_q(s)/s - re G_q(1)) / (s - 1)` for `re s > 2`. -/
lemma integral_primeRemainder (hd : d ≠ 2) (h_cop : q.Coprime d) {s : ℂ} (hs : 2 < s.re) :
    ∫ v : ℝ in Set.Ioi 0, primeRemainder d q (Real.exp v) * Complex.exp ((1 - s) * v) =
      (logDerivMean d q s / s - re (logDerivMean d q 1)) / (s - 1) := by
  have hs1 : 1 < s.re := by linarith
  set c : ℝ := re (logDerivMean d q 1) with hc
  set L : ℂ := LSeries (fun n : ℕ ↦ lambdaKResidueClass d q n) s with hL
  have hsm : s - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hs1
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
  have h_phi : (φ q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (totient_pos.2 (NeZero.pos q)).ne'
  have hstep_int (r : ℕ) : IntegrableOn
      (fun v : ℝ ↦ (lambdaKSum d q r (rexp v) : ℂ) * cexp ((1 - s) * v)) (Set.Ioi 0) :=
    integrableOn_laplace_of_abs_le ((measurable_lambdaKSum d q r).comp Real.measurable_exp)
      (fun v _ ↦ abs_lambdaKSum_exp_le d q r v) hs
  have h_one : IntegrableOn (fun v : ℝ ↦ ((1 : ℝ) : ℂ) * cexp ((1 - s) * v)) (Set.Ioi 0) :=
    integrableOn_laplace_of_abs_le (E := fun _ ↦ 1) (C := 1) measurable_const
      (fun v hv ↦ by simpa using Real.one_le_exp hv) hs
  have h_id : IntegrableOn (fun v : ℝ ↦ (v : ℂ) * cexp ((1 - s) * v)) (Set.Ioi 0) :=
    integrableOn_laplace_of_abs_le (E := fun v ↦ v) (C := 1) measurable_id
      (fun v hv ↦ by rw [abs_of_nonneg hv, one_mul]; linarith [Real.add_one_le_exp v]) hs
  have hlap (k : ℕ) : ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) ^ k * cexp ((1 - s) * v) =
      k ! / (s - 1) ^ (k + 1) := by
    simpa only [neg_sub] using laplace_pow (s := s - 1) (by simpa using hs1) k
  have hmom0 : ∫ v in Set.Ioi (0 : ℝ), ((1 : ℝ) : ℂ) * cexp ((1 - s) * v) = 1 / (s - 1) := by
    simpa using hlap 0
  have hmom1 : ∫ v in Set.Ioi (0 : ℝ), (v : ℂ) * cexp ((1 - s) * v) = 1 / (s - 1) ^ 2 := by
    simpa using hlap 1
  -- the two step functions
  have hI0 : ∫ v in Set.Ioi (0 : ℝ), (lambdaKSum d q 0 (rexp v) : ℂ) * cexp ((1 - s) * v) =
      L / (s - 1) := by
    rw [hL, LSeries_lambdaKResidueClass hs 0, Nat.cast_zero, add_zero, mul_div_cancel_left₀ _ hsm]
  have hI1 : ∫ v in Set.Ioi (0 : ℝ), (lambdaKSum d q 1 (rexp v) : ℂ) * cexp ((1 - s) * v) =
      L / s := by
    rw [hL, LSeries_lambdaKResidueClass hs 1, Nat.cast_one, add_sub_cancel_right,
      mul_div_cancel_left₀ _ hs0]
  have h_split (v : ℝ) : (primeRemainder d q (rexp v) : ℂ) * cexp ((1 - s) * v) =
      ((lambdaKSum d q 0 (rexp v) : ℂ) * cexp ((1 - s) * v) -
        (lambdaKSum d q 1 (rexp v) : ℂ) * cexp ((1 - s) * v)) -
      ((φ q : ℂ)⁻¹ * ((v : ℂ) * cexp ((1 - s) * v)) +
        (c : ℂ) * (((1 : ℝ) : ℂ) * cexp ((1 - s) * v))) := by
    rw [primeRemainder, Real.log_exp, ← hc]
    push_cast
    ring
  have h01 := Integrable.sub (hstep_int 0) (hstep_int 1)
  have h23 := Integrable.add (Integrable.const_mul h_id (φ q : ℂ)⁻¹)
    (Integrable.const_mul h_one (c : ℂ))
  simp only [Pi.sub_def, Pi.add_def] at h01 h23
  simp_rw [h_split]
  rw [integral_sub h01 h23, integral_sub (hstep_int 0) (hstep_int 1),
    integral_add (Integrable.const_mul h_id _) (Integrable.const_mul h_one _),
    integral_const_mul, integral_const_mul, hI0, hI1, hmom0, hmom1, hL,
    LSeries_lambdaKResidueClass_eq_add_logDerivMean hd h_cop hs1]
  field_simp
  ring

/-- `G_q(1)` is real: for real `x > 1` it is a real Dirichlet series minus `x/(φ(q)(x-1))`; let
`x → 1⁺`. -/
lemma ofReal_re_logDerivMean_one (hd : d ≠ 2) (h_cop : q.Coprime d) :
    ((logDerivMean d q 1).re : ℂ) = logDerivMean d q 1 := by
  have h_real (x : ℝ) (hx : 1 < x) : (logDerivMean d q x).im = 0 := by
    have h_term (n : ℕ) :
        LSeries.term (fun n : ℕ ↦ (lambdaKResidueClass d q n : ℂ)) (x : ℂ) n =
          ((if n = 0 then 0 else lambdaKResidueClass d q n / (n : ℝ) ^ x : ℝ) : ℂ) := by
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      rw [LSeries.term_of_ne_zero hn, ite_eq_right hn, Complex.ofReal_div,
        Complex.ofReal_cpow n.cast_nonneg, Complex.ofReal_natCast]
    have h_eq := LSeries_lambdaKResidueClass_eq_add_logDerivMean (d := d) (q := q) hd h_cop
      (s := (x : ℂ)) (by simpa)
    rw [LSeries, tsum_congr h_term, ← Complex.ofReal_tsum] at h_eq
    have h_G := eq_sub_of_add_eq' h_eq.symm
    have h_cast : (x : ℂ) / ((φ q : ℂ) * ((x : ℂ) - 1)) =
        ((x / ((φ q : ℝ) * (x - 1)) : ℝ) : ℂ) := by push_cast; rfl
    rw [h_G, h_cast, ← Complex.ofReal_sub, Complex.ofReal_im]
  have h_cont : ContinuousAt (logDerivMean d q) ((1 : ℝ) : ℂ) :=
    (analyticAt_logDerivMean_of_one_le_re d q (by simp)).continuousAt
  have h_lim := (Complex.continuous_im.continuousAt.comp
    (ContinuousAt.comp (g := logDerivMean d q) (f := fun x : ℝ ↦ (x : ℂ)) h_cont
      Complex.continuous_ofReal.continuousAt)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
  have h_zero : Tendsto (Complex.im ∘ logDerivMean d q ∘ fun x : ℝ ↦ (x : ℂ)) (𝓝[>] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ (h_real x hx).symm)
  have h_im := tendsto_nhds_unique h_lim h_zero
  exact Complex.ext (ofReal_re _) (by simpa using h_im.symm)

/-! ### Poles -/

/-- If `f = (z - ρ)^m g` with `g ρ ≠ 0` then `(z - ρ) f'/f = m + (z - ρ) g'/g → m`. -/
lemma tendsto_sub_mul_deriv_div_order {f : ℂ → ℂ} {ρ : ℂ} (hf : AnalyticAt ℂ f ρ)
    (hne : analyticOrderAt f ρ ≠ ⊤) :
    Tendsto (fun z ↦ (z - ρ) * (deriv f z / f z)) (𝓝[≠] ρ) (𝓝 (analyticOrderNatAt f ρ : ℂ)) := by
  set m := analyticOrderNatAt f ρ with hm
  obtain ⟨g, hg, hg0, heq⟩ := hf.analyticOrderAt_ne_top.1 hne
  have hcont : ContinuousAt (fun z ↦ ((m : ℂ) * g z + (z - ρ) * deriv g z) / g z) ρ :=
    ((continuousAt_const.mul hg.continuousAt).add
      ((continuousAt_id.sub continuousAt_const).mul hg.deriv.continuousAt)).div hg.continuousAt hg0
  have hlim : Tendsto (fun z ↦ ((m : ℂ) * g z + (z - ρ) * deriv g z) / g z) (𝓝[≠] ρ)
      (𝓝 (m : ℂ)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ}ᶜ))
    simpa [hg0] using this
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 heq),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin] with z hz hgz (hzρ : z ≠ ρ)
  have hfz : f z = (z - ρ) ^ m * g z := by simpa [← hm, smul_eq_mul] using hz.self_of_nhds
  have hd : HasDerivAt f ((m : ℂ) * (z - ρ) ^ (m - 1) * g z + (z - ρ) ^ m * deriv g z) z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (w - ρ) ^ m) ((m : ℂ) * (z - ρ) ^ (m - 1)) z := by
      exact ((hasDerivAt_pow m (z - ρ)).comp z ((hasDerivAt_id z).sub_const ρ)).congr_deriv
        (by simp)
    refine (h1.mul hgz.differentiableAt.hasDerivAt).congr_of_eventuallyEq ?_
    filter_upwards [hz] with x hx
    simpa [← hm, smul_eq_mul] using hx
  have hpow : (z - ρ) * ((m : ℂ) * (z - ρ) ^ (m - 1)) = (m : ℂ) * (z - ρ) ^ m := by
    cases m with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, pow_succ]; ring
  have hnum : (z - ρ) * deriv f z =
      (z - ρ) ^ m * ((m : ℂ) * g z + (z - ρ) * deriv g z) := by
    rw [hd.deriv]
    linear_combination (g z) * hpow
  rw [← mul_div_assoc, hnum, hfz, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.2 hzρ))]

/-- `lim_{z → ρ} (z - ρ) G_q(z) = φ(q)⁻¹ ∑_ψ (ord_ρ L_{ψχ} - ord_ρ L_ψ)`. -/
lemma tendsto_sub_mul_logDerivMean (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * logDerivMean d q z) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q)) := by
  have hord {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) :=
    tendsto_sub_mul_deriv_div_order (analyticAt_entireL χ ρ) (analyticOrderAt_entireL_ne_top χ ρ)
  have hz : Tendsto (fun z : ℂ ↦ z - ρ) (𝓝[≠] ρ) (𝓝 0) :=
    tendsto_sub_nhds_zero_iff.2 nhdsWithin_le_nhds
  have h := ((tendsto_finsetSum (univ : Finset (DirichletCharacter ℂ q)) fun ψ _ ↦
    (hord (quadTwist ψ d)).sub (hord ψ)).sub hz).div_const (φ q : ℂ)
  rw [sub_zero] at h
  refine h.congr fun z ↦ ?_
  simp only [logDerivMean, ← mul_sub, ← mul_sum]
  ring

/-- Residue of `(G_q(z)/z - κ)/(z - 1)` at `ρ ≠ 0, 1`. -/
lemma tendsto_logDerivMean_residue (κ : ℂ) {ρ : ℂ} (hρ₀ : ρ ≠ 0) (hρ₁ : ρ ≠ 1) :
    Tendsto (fun z : ℂ ↦ (z - ρ) * ((logDerivMean d q z / z - κ) / (z - 1))) (𝓝[≠] ρ)
      (𝓝 ((∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) ρ - analyticOrderNatAt (entireL (quadTwist ψ d)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)))) := by
  have h1 : ρ - 1 ≠ 0 := sub_ne_zero.2 hρ₁
  have h2 : (1 : ℂ) - ρ ≠ 0 := sub_ne_zero.2 hρ₁.symm
  have h_id : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] ρ) (𝓝 ρ) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have h_inv : Tendsto (fun z : ℂ ↦ (z * (z - 1))⁻¹) (𝓝[≠] ρ) (𝓝 (ρ * (ρ - 1))⁻¹) :=
    (h_id.mul (h_id.sub_const 1)).inv₀ (mul_ne_zero hρ₀ h1)
  have h_reg : Tendsto (fun z : ℂ ↦ κ / (z - 1)) (𝓝[≠] ρ) (𝓝 (κ / (ρ - 1))) :=
    tendsto_const_nhds.div (h_id.sub_const 1) h1
  have h := ((tendsto_sub_mul_logDerivMean (d := d) (q := q) ρ).mul h_inv).sub
    ((h_id.sub_const ρ).mul h_reg)
  have h_val : (∑ ψ : DirichletCharacter ℂ q, (analyticOrderNatAt (entireL (quadTwist ψ d)) ρ -
        analyticOrderNatAt (entireL ψ) ρ : ℂ)) / φ q * (ρ * (ρ - 1))⁻¹ -
        (ρ - ρ) * (κ / (ρ - 1)) =
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) ρ - analyticOrderNatAt (entireL (quadTwist ψ d)) ρ : ℂ)) /
        φ q / (ρ * (1 - ρ)) := by
    rw [sub_self, zero_mul, sub_zero, sum_sub_distrib, sum_sub_distrib,
      show ρ * (ρ - 1) = -(ρ * (1 - ρ)) by ring, inv_neg, div_eq_mul_inv _ (ρ * (1 - ρ))]
    ring
  rw [h_val] at h
  refine h.congr fun z ↦ ?_
  rw [div_eq_mul_inv (logDerivMean d q z / z - κ), div_eq_mul_inv κ, mul_inv,
    div_eq_mul_inv (logDerivMean d q z)]
  ring

/-- For `d ≡ 7 (mod 8)` prime to `q`: the Laplace transform of `v ↦ R_q(e^v)` has at most simple
poles in `re s > 0`, none at `1`, with residue
`∑_ψ (ord_s L_ψ - ord_s L_{ψχ}) / (φ(q) s (1 - s))`. -/
lemma isPolar_primeRemainder (hd : d % 8 = 7) (h_cop : q.Coprime d) :
    IsPolar (fun v : ℝ ↦ primeRemainder d q (Real.exp v)) fun s : ℂ ↦
      (∑ ψ : DirichletCharacter ℂ q,
        (analyticOrderNatAt (entireL ψ) s - analyticOrderNatAt (entireL (quadTwist ψ d)) s : ℂ)) /
        φ q / (s * (1 - s)) := by
  have hd2 : d ≠ 2 := by omega
  set c : ℝ := re (logDerivMean d q 1) with hc
  set F : ℂ → ℂ := fun s ↦ logDerivMean d q s / s - c with hF
  have h_meas : Measurable fun v : ℝ ↦ primeRemainder d q (rexp v) := by
    have h (r : ℕ) := (measurable_lambdaKSum d q r).comp Real.measurable_exp
    exact (((h 0).sub (h 1)).sub
      ((Real.measurable_log.comp Real.measurable_exp).div_const _)).sub_const _
  have h_mero : Meromorphic fun s : ℂ ↦ F s / (s - 1) := fun z ↦ by
    simp only [hF, logDerivMean]
    fun_prop
  refine ⟨h_meas, |c| + 5, fun s ↦ F s / (s - 1), h_mero,
    fun v hv ↦ abs_primeRemainder_exp_le d q hv,
    fun s hs ↦ (integral_primeRemainder hd2 h_cop hs).symm, fun ρ hρ ↦ ?_⟩
  rcases eq_or_ne ρ 1 with rfl | hρ1
  · -- `F 1 = 0`, so `F z / (z - 1)` is the difference quotient of `F`, bounded near `1`
    have hFd : DifferentiableAt ℂ F 1 :=
      (((analyticAt_logDerivMean_of_one_le_re d q one_re.ge).differentiableAt).div
        differentiableAt_id one_ne_zero).sub_const _
    have hF1 : F 1 = 0 := by simp [hF, hc, ofReal_re_logDerivMean_one hd2 h_cop]
    have h_slope : Tendsto (fun z ↦ (z - 1) * dslope F 1 z) (𝓝[≠] 1) (𝓝 0) := by
      have := tendsto_sub_mul_of_continuousAt (s := (1 : ℂ)) (continuousAt_dslope_same.2 hFd)
      exact this
    simp only [sub_self, mul_zero, div_zero]
    refine h_slope.congr' (eventually_nhdsWithin_of_forall fun z (hz : z ≠ 1) ↦ ?_)
    rw [dslope_of_ne _ hz, slope_def_field, hF1, sub_zero]
  · exact tendsto_logDerivMean_residue (c : ℂ) (fun h ↦ by simp [h] at hρ) hρ1

end New

end
