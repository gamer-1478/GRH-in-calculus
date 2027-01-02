import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# Quadratic twists, polar functions and logarithmic derivatives of Dirichlet L-functions

Model.
* A *polar* error term is a function `E` whose Laplace transform `Φ(s) = ∫₀^∞ E(v) e^{(1-s)v} dv`
  (converging for `Re s > 2` by the growth bound) continues meromorphically with at most simple poles
  right of `0`; the residue map `r` records the poles (`IsPolar`).
* The Laplace transform of `t^k` is `k!/s^{k+1}`: the `k`-th derivative of `∫ e^{-st} dt = 1/s`.
* `∑ χ(n)Λ(n) n^{-s} = -L'/L(s,χ)` for `Re s > 1`, written through the entire function `entireL χ`
  (`(s-1)L(s,χ)` for principal `χ`).
* **Order of vanishing from the local power series:** near `s` an analytic `f` is `(z-s)^n g(z)` with
  `g(s) ≠ 0`; then `(z-s) f'(z)/f(z) = n + (z-s) g'(z)/g(z) → n`. This identifies residues of the
  logarithmic derivative of `entireL χ` with zero orders.
* The twist `χ·(·/d)` by the Legendre symbol is never principal: pick `n ≡ 1 (N)`, `n ≡ non-residue (d)`
  by the Chinese remainder theorem; the value is `-1`, but values of the trivial character are idempotent.

Sources: Davenport, *Multiplicative Number Theory*, ch. 11–12 (log-derivative as a Dirichlet series);
Montgomery–Vaughan, *MNT I*, §1.1, Thm 11.? (cited from memory; not re-opened).
-/

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

variable {N : ℕ} (χ : DirichletCharacter ℂ N) (d : ℕ) [Fact d.Prime]

/-! ### The quadratic twist -/

lemma quadTwist_apply (n : ℤ) : quadTwist χ d n = χ n * legendreSym d n := by
  -- Unfold the product of the two level-changed characters; on a residue prime to `N d` the level
  -- change is a restriction of values, elsewhere all three sides are `0`.
  have hL : (legendreSym d n : ℂ) = ((chiK d).ringHomComp (algebraMap ℤ ℂ)) n := rfl
  rw [hL]
  by_cases h : IsCoprime n ((N * d : ℕ) : ℤ)
  · obtain ⟨hN, hd⟩ : IsCoprime n N ∧ IsCoprime n d := by
      simpa [Nat.cast_mul, IsCoprime.mul_right_iff] using h
    simp only [quadTwist, MulChar.mul_apply]
    rw [changeLevel_eq_cast_of_dvd' _ _ h, changeLevel_eq_cast_of_dvd' _ _ h]
  · have h0 : quadTwist χ d n = 0 := (apply_eq_zero_iff (quadTwist χ d) n).2 h
    rw [h0]
    rcases not_and_or.1 (by simpa [Nat.cast_mul, IsCoprime.mul_right_iff] using h) with hN | hd
    · rw [(apply_eq_zero_iff χ n).2 hN, zero_mul]
    · rw [(apply_eq_zero_iff ((chiK d).ringHomComp (algebraMap ℤ ℂ)) n).2 hd, mul_zero]

/-- The twist by `(·/d)` is not principal (`d` odd, prime to `N`): at `n ≡ 1 (N)`, `n ≡ a (d)` with
`a` a non-residue the twist takes the value `-1`, while the trivial character only takes `0, 1`. -/
lemma quadTwist_ne_one (hd : d ≠ 2) (hN : N.Coprime d) : quadTwist χ d ≠ 1 := by
  intro h_one
  obtain ⟨a, ha⟩ := quadraticChar_exists_neg_one (F := ZMod d) (by rwa [ZMod.ringChar_zmod_n])
  obtain ⟨n, hnN, hnd⟩ := chineseRemainder hN 1 a.val
  have h1 : (n : ZMod N) = 1 := by simpa [← ZMod.natCast_eq_natCast_iff] using hnN
  have h2 : (n : ZMod d) = a := by simpa [← ZMod.natCast_eq_natCast_iff] using hnd
  have h_val : quadTwist χ d n = -1 := by
    simpa [h1, legendreSym, h2, ha] using quadTwist_apply χ d n
  have h_idem : quadTwist χ d n * quadTwist χ d n = quadTwist χ d n := by
    simp [← MulChar.mul_apply, h_one]
  rw [h_val] at h_idem
  norm_num at h_idem

/-! ### Polar functions and Laplace integrals -/

/-- `E` is measurable, `|E v| ≤ C e^v` (`v ≥ 0`), and its transform `∫₀^∞ E(v) e^{(1-s)v} dv`
(`Re s > 2`) continues to a meromorphic `Φ` on `ℂ` with at most simple poles in `Re ρ > 0`, of residue
`r ρ` (`0` where there is no pole). For `E(v) = R(e^v)` this is `∫₁^∞ R(y) y^{-s} dy`. -/
def IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop :=
  Measurable E ∧
  ∃ (C : ℝ) (Φ : ℂ → ℂ),
    Meromorphic Φ ∧
    (∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) ∧
    (∀ s : ℂ, 2 < re s → Φ s = ∫ v : ℝ in Ioi 0, E v * Complex.exp ((1 - s) * v)) ∧
    ∀ ρ : ℂ, 0 < re ρ → Tendsto (fun z ↦ (z - ρ) * Φ z) (𝓝[≠] ρ) (𝓝 (r ρ))

variable {E : ℝ → ℝ} [NeZero N] {s : ℂ}

/-- Domination by `C e^{(2-σ)v}`: the transform converges absolutely for `Re s > 2`. -/
lemma integrableOn_laplace_of_abs_le {C : ℝ} (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hs : 2 < s.re) :
    IntegrableOn (fun v : ℝ ↦ E v * Complex.exp ((1 - s) * v)) (Ioi 0) := by
  have h_exp : IntegrableOn (fun v : ℝ ↦ C * Real.exp ((2 - s.re) * v)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : 2 - s.re < 0) 0).const_mul C
  refine h_exp.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv ↦ ?_)
  have h1 : ‖Complex.exp ((1 - s) * v)‖ = Real.exp ((1 - s.re) * v) := by
    simp [Complex.norm_exp]
  calc ‖E v * Complex.exp ((1 - s) * v)‖ = |E v| * Real.exp ((1 - s.re) * v) := by
        rw [norm_mul, h1, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ C * Real.exp v * Real.exp ((1 - s.re) * v) := by
        gcongr; exact hE_growth v hv.le
    _ = C * Real.exp ((2 - s.re) * v) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- `t ^ k e^{-st}` is integrable on `(0, ∞)` for `Re s > 0`: its norm is `t ^ k e^{-(Re s) t}`. -/
lemma integrableOn_pow_mul_exp_neg {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ k * Complex.exp (-s * t)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k : ℝ)) (b := s.re)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) one_pos hs
  refine h.mono' (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have ht0 : 0 ≤ t := le_of_lt ht
  simp [norm_exp, Real.rpow_natCast, abs_of_nonneg ht0, neg_mul]

/-- `∫₀^∞ t^k e^{-st} dt = k!/s^{k+1}` for `Re s > 0`, by induction on `k`: integrate by parts with
`u = t^{k+1}` and `v = e^{-st}/(-s)`; the boundary terms vanish at `0` (because `u(0) = 0`) and at
`∞` (exponential decay beats the power). -/
lemma laplace_pow {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ∫ t : ℝ in Ioi 0, t ^ k * Complex.exp (-s * t) = k ! / s ^ (k + 1) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos hs
  induction k with
  | zero =>
    -- `∫₀^∞ e^{-st} dt = -1/(-s) = 1/s`
    have h := integral_exp_mul_complex_Ioi (a := -s) (by simpa using hs) 0
    simpa [neg_div_neg_eq] using h
  | succ k ih =>
    have hderiv_u : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) t := fun t _ ↦ by
      simpa using (hasDerivAt_pow (k + 1) t).ofReal_comp
    have hderiv_v : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (fun x : ℝ ↦ Complex.exp (-s * x) / (-s))
        (Complex.exp (-s * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ -s * (x : ℂ)) (-s) t := by
        simpa using ((hasDerivAt_id t).ofReal_comp).const_mul (-s)
      simpa [hs0] using (h1.cexp.div_const (-s))
    have h_int_u'v : IntegrableOn (fun t : ℝ ↦ (((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k) *
        (Complex.exp (-s * t) / (-s))) (Ioi 0) := by
      have h := ((integrableOn_pow_mul_exp_neg hs k).div_const (-s)).const_mul ((k + 1 : ℕ) : ℂ)
      exact IntegrableOn.congr_fun h (fun t _ ↦ by ring) measurableSet_Ioi
    have h_int_uv' : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (k + 1) * Complex.exp (-s * t)) (Ioi 0) :=
      integrableOn_pow_mul_exp_neg hs (k + 1)
    have h0 : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (k + 1) * (Complex.exp (-s * t) / (-s)))
        (𝓝[>] 0) (𝓝 0) := by
      -- continuity at `0`, where the factor `t ^ (k+1)` vanishes
      have hc : Continuous fun t : ℝ ↦ (t : ℂ) ^ (k + 1) * (Complex.exp (-s * t) / (-s)) := by
        fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hInf : Tendsto (fun t : ℝ ↦ (t : ℂ) ^ (k + 1) * (Complex.exp (-s * t) / (-s)))
        atTop (𝓝 0) := by
      -- the norm is `t^(k+1) e^{-(Re s) t} / |s|`, and the power loses to the exponential
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_real : Tendsto (fun t : ℝ ↦ t ^ ((k + 1 : ℕ) : ℝ) * Real.exp (-s.re * t) / ‖s‖)
          atTop (𝓝 0) := by
        simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 1 : ℕ) : ℝ) s.re hs).div_const
          ‖s‖
      refine h_real.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h_re : (-s * (t : ℂ)).re = -s.re * t := by simp
      rw [Real.rpow_natCast, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
        norm_neg, Complex.norm_exp, h_re]
      ring
    have key := integral_Ioi_mul_deriv_eq_deriv_mul hderiv_u hderiv_v h_int_uv' h_int_u'v h0 hInf
    have e1 : ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (k + 1) * Complex.exp (-s * t) =
        -∫ t : ℝ in Ioi 0, ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * (Complex.exp (-s * t) / (-s)) := by
      simpa using key
    have e2 : ∫ t : ℝ in Ioi 0, ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k * (Complex.exp (-s * t) / (-s)) =
        ((k + 1 : ℕ) : ℂ) / (-s) * ∫ t : ℝ in Ioi 0, (t : ℂ) ^ k * Complex.exp (-s * t) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      ring
    rw [e1, e2, ih]
    push_cast
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-! ### `entireL` and the logarithmic derivative -/

@[fun_prop]
lemma analyticAt_entireL (s : ℂ) : AnalyticAt ℂ (entireL χ) s := by
  refine Differentiable.analyticAt ?_ s
  unfold entireL
  split_ifs with hχ
  exacts [differentiable_LFunctionTrivChar₁ N, differentiable_LFunction hχ]

/-- `entireL χ` has no zero on `Re s ≥ 1`. -/
lemma entireL_ne_zero (hs : 1 ≤ s.re) : entireL χ s ≠ 0 := by
  unfold entireL
  split_ifs with hχ
  · by_cases h1 : s = 1
    · subst h1; exact LFunctionTrivChar₁_apply_one_ne_zero N
    · rw [LFunctionTrivChar₁, Function.update_of_ne h1]
      exact mul_ne_zero (sub_ne_zero.2 h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)
  · exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- `∑ χ(n)Λ(n) n^{-s} = [χ = 1]/(s-1) - (entireL χ)'/(entireL χ)` for `Re s > 1`. -/
lemma LSeriesHasSum_mul_vonMangoldt (hs : 1 < s.re) :
    LSeriesHasSum (fun n : ℕ ↦ χ n * Λ n) s
      ((if χ = 1 then 1 else 0) / (s - 1) - logDeriv (entireL χ) s) := by
  refine LSeriesHasSum_iff.2 ⟨χ.LSeriesSummable_twist_vonMangoldt hs, ?_⟩
  have hs1 : s ≠ 1 := ne_of_apply_ne re hs.ne'
  have h_log : LSeries (fun n : ℕ ↦ χ n * Λ n) s = -deriv χ.LFunction s / χ.LFunction s := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    exact χ.LSeries_twist_vonMangoldt_eq hs
  have hL : χ.LFunction s ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (.inr hs1) hs.le
  rw [h_log, entireL, logDeriv_apply]
  by_cases hχ : χ = 1
  · subst hχ
    simp only [if_true]
    rw [deriv_LFunctionTrivChar₁_apply_of_ne_one N hs1, LFunctionTrivChar₁,
      Function.update_of_ne hs1, LFunctionTrivChar]
    field_simp [sub_ne_zero.2 hs1]
    ring
  · simp [hχ, neg_div]

/-- A function continuous at `s` has residue `0` there. -/
lemma tendsto_sub_mul_of_continuousAt {f : ℂ → ℂ} (hf : ContinuousAt f s) :
    Tendsto (fun z : ℂ ↦ (z - s) * f z) (𝓝[≠] s) (𝓝 0) := by
  simpa using ((tendsto_id.sub_const s).mul hf).mono_left nhdsWithin_le_nhds

lemma analyticOrderAt_entireL_ne_top (s : ℂ) : analyticOrderAt (entireL χ) s ≠ ⊤ := by
  intro h_top
  have h_zero := (analyticOrderAt_eq_top_iff_eq_zero s (by fun_prop)).1 h_top
  exact entireL_ne_zero χ le_rfl (congrFun h_zero 1)

lemma analyticOrderNatAt_entireL_eq_zero_iff (s : ℂ) :
    analyticOrderNatAt (entireL χ) s = 0 ↔ entireL χ s ≠ 0 := by
  rw [← (analyticAt_entireL χ s).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_entireL_ne_top χ s), Nat.cast_eq_zero]

/-- **Order of vanishing from the local power series.** If `f` is analytic at `s` with
`f = (z-s)^n g`, `g(s) ≠ 0`, then `(z-s) f'(z)/f(z) → n` as `z → s`. -/
lemma tendsto_sub_mul_deriv_div_analyticOrderNatAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f s)
    (hne : analyticOrderAt f s ≠ ⊤) :
    Tendsto (fun z : ℂ ↦ (z - s) * (deriv f z / f z)) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt f s : ℂ)) := by
  set n : ℕ := analyticOrderNatAt f s
  obtain ⟨g, hg, hg0, h_eq⟩ := hf.analyticOrderAt_ne_top.1 hne
  -- `g'/g` is continuous at `s`
  have h_cont : ContinuousAt (fun z ↦ deriv g z / g z) s := (hg.deriv.div hg hg0).continuousAt
  have h_lim : Tendsto (fun z : ℂ ↦ (n : ℂ) + (z - s) * (deriv g z / g z)) (𝓝[≠] s) (𝓝 n) := by
    simpa using (tendsto_sub_mul_of_continuousAt h_cont).const_add (n : ℂ)
  refine h_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds h_eq.deriv, nhdsWithin_le_nhds h_eq,
    nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0),
    nhdsWithin_le_nhds hg.eventually_analyticAt, self_mem_nhdsWithin]
    with z hz_d hz hgz hg_an (hzs : z ≠ s)
  have hzs' : z - s ≠ 0 := sub_ne_zero.2 hzs
  -- product rule for `(z-s)^n g(z)`
  have h_prod : deriv (fun w : ℂ ↦ (w - s) ^ n • g w) z =
      n * (z - s) ^ (n - 1) * g z + (z - s) ^ n * deriv g z := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (w - s) ^ n) (n * (z - s) ^ (n - 1)) z := by
      exact ((hasDerivAt_pow n (z - s)).comp z ((hasDerivAt_id z).sub_const s)).congr_deriv (by simp)
    have h2 := h1.smul hg_an.differentiableAt.hasDerivAt
    rw [show (fun w : ℂ ↦ (w - s) ^ n • g w) = (fun w ↦ (w - s) ^ n) • g from rfl, h2.deriv]
    simp [smul_eq_mul]; ring
  symm
  rw [hz_d, hz, h_prod]
  simp only [smul_eq_mul]
  rcases n.eq_zero_or_pos with h0 | hpos
  · have h0' : analyticOrderNatAt f s = 0 := h0
    simp [h0, h0']
  · have hpow : (z - s) ^ n = (z - s) ^ (n - 1) * (z - s) := by
      rw [← pow_succ]; congr 1; omega
    rw [hpow]
    field_simp

/-- The logarithmic derivative of `entireL χ` has at most a simple pole at `s`, with residue the
order of vanishing of `entireL χ` there. -/
lemma tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - s) * logDeriv (entireL χ) z) (𝓝[≠] s)
      (𝓝 (analyticOrderNatAt (entireL χ) s : ℂ)) := by
  simpa [logDeriv_apply] using tendsto_sub_mul_deriv_div_analyticOrderNatAt
    (analyticAt_entireL χ s) (analyticOrderAt_entireL_ne_top χ s)

end New
