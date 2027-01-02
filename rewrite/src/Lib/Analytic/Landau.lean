import Lib.Analytic.EntireLFunction

/-!
# Landau's lemma for Laplace transforms of positive measures

Model. A positive measure `μ` on `[0, ∞)` and its transform `F(x) = ∫ e^{-xv} dμ(v)`. Landau's
lemma: `F` cannot be analytic at the abscissa of convergence. The proof is a Taylor expansion with
nonnegative coefficients.

1. Expand `e^{-σ v} = ∑ₖ ((c-σ)v)^k/k! · e^{-cv}` for `σ ≤ c`: every term is `≥ 0` on `v ≥ 0`, so
   `∫ e^{-σ v} dμ = ∑ₖ m_k (c-σ)^k/k!` in `[0, ∞]` by Tonelli (`lintegral_exp_neg_eq_tsum`).
2. The moments `m_k = ∫ v^k e^{-cv} dμ` are `(-1)^k F^{(k)}(c)`, so an analytic `G = F` near `c`
   whose Taylor series at `c` converges at `σ` gives finite `∫ e^{-σ v} dμ`.
3. A function `Ψ` with at most a simple pole of residue `L`, `Re L ≤ 0`, at the abscissa `a` equal to
   `F` on the right is analytic at `a`: the residue is `lim (x-a)F(x) ≥ 0`, hence `0`.
4. `IsPolar.landau`: from `E(v) ≤ e^{(β-1)v}` build the positive density
   `K e^{βv} - E(v) e^v` on `v > 0`, whose transform is `K/(s-β) - Φ(s)`.

Sources: Widder, *The Laplace Transform* (1941), II Thm 5b; Montgomery–Vaughan, *Multiplicative
Number Theory I* (2007), Lemma 15.1 (cited from memory; not re-opened).
-/

open ArithmeticFunction DirichletCharacter Complex Set Filter MeasureTheory Metric ProbabilityTheory
  Nat Topology ComplexOrder AnalyticOnNhd Real

namespace New

/-! ### Step 1: Tonelli for the exponential series -/

section Moments

variable {μ : Measure ℝ} {c σ : ℝ}

/-- The `k`-th term of the expansion of `e^{-σ v}` around `c`. -/
noncomputable def expTerm (c σ : ℝ) (k : ℕ) (v : ℝ) : ℝ :=
  ((c - σ) * v) ^ k / k ! * Real.exp (-c * v)

lemma hasSum_expTerm (v : ℝ) : HasSum (fun k ↦ expTerm c σ k v) (Real.exp (-σ * v)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp ((c - σ) * v)).mul_right (Real.exp (-c * v))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, show (c - σ) * v + -c * v = -σ * v by ring] at h
  simpa [expTerm] using h

lemma expTerm_nonneg (hσ : σ ≤ c) {v : ℝ} (hv : 0 ≤ v) (k : ℕ) : 0 ≤ expTerm c σ k v := by
  have : 0 ≤ (c - σ) * v := mul_nonneg (sub_nonneg.2 hσ) hv
  unfold expTerm
  positivity

lemma measurable_expTerm (k : ℕ) : Measurable (expTerm c σ k) := by
  unfold expTerm; fun_prop

/-- **Tonelli.** For `μ` carried by `[0, ∞)` and `σ ≤ c`, the integral of `e^{-σ v}` in `[0, ∞]` is
the sum of the integrals of the terms of its expansion around `c`. -/
lemma lintegral_exp_neg_eq_tsum (hμ : ∀ᵐ v ∂μ, 0 ≤ v) (hσ : σ ≤ c) :
    ∫⁻ v, ENNReal.ofReal (Real.exp (-σ * v)) ∂μ =
      ∑' k : ℕ, ∫⁻ v, ENNReal.ofReal (expTerm c σ k v) ∂μ := by
  rw [← lintegral_tsum fun k ↦ (measurable_expTerm k).ennreal_ofReal.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [hμ] with v hv
  rw [← (hasSum_expTerm (c := c) (σ := σ) v).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (expTerm_nonneg hσ hv) (hasSum_expTerm v).summable]

/-- Convergence of the series of moments gives convergence of the transform at `σ`. -/
lemma mem_integrableExpSet_of_summable_moments (hμ : ∀ᵐ v ∂μ, 0 ≤ v) (hσ : σ ≤ c)
    (hc : c ∈ interior (integrableExpSet (fun v : ℝ ↦ -v) μ))
    (hsum : Summable fun k ↦ ∫ v, expTerm c σ k v ∂μ) :
    σ ∈ integrableExpSet (fun v : ℝ ↦ -v) μ := by
  have hint (k : ℕ) : Integrable (expTerm c σ k) μ := by
    have h := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet
      (X := fun v : ℝ ↦ -v) hc k).const_mul ((c - σ) ^ k / k ! * (-1) ^ k)
    refine h.congr (.of_forall fun v ↦ ?_)
    have e1 : Real.exp (c * -v) = Real.exp (-c * v) := by ring_nf
    have e3 : ((-1 : ℝ) ^ k * (-1) ^ k) = 1 := by rw [← mul_pow]; simp
    simp only [expTerm]
    rw [e1, neg_pow v k, mul_pow]
    linear_combination ((c - σ) ^ k / k ! * v ^ k * Real.exp (-c * v)) * e3
  change Integrable (fun v : ℝ ↦ Real.exp (σ * -v)) μ
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun v ↦ (Real.exp_pos _).le)]
  have : ∫⁻ v, ENNReal.ofReal (Real.exp (σ * -v)) ∂μ =
      ∑' k, ENNReal.ofReal (∫ v, expTerm c σ k v ∂μ) := by
    simp_rw [show ∀ v : ℝ, σ * -v = -σ * v from fun v ↦ by ring]
    rw [lintegral_exp_neg_eq_tsum hμ hσ]
    refine tsum_congr fun k ↦ ?_
    exact (ofReal_integral_eq_lintegral_ofReal (hint k)
      (by filter_upwards [hμ] with v hv using expTerm_nonneg hσ hv k)).symm
  rw [this]
  exact hsum.tsum_ofReal_lt_top

/-- The `k`-th Taylor term at `c` of a function `G` equal to the transform near `c` is the integral
of the `k`-th expansion term. -/
lemma taylor_term_eq {G : ℂ → ℂ} (hc : c ∈ interior (integrableExpSet (fun v : ℝ ↦ -v) μ))
    (hG : G =ᶠ[𝓝 (c : ℂ)] complexMGF (fun v : ℝ ↦ -v) μ) (k : ℕ) :
    (k ! : ℂ)⁻¹ • ((σ : ℂ) - c) ^ k • iteratedDeriv k G c = ((∫ v, expTerm c σ k v ∂μ : ℝ) : ℂ) := by
  have hre : (c : ℂ).re ∈ interior (integrableExpSet (fun v : ℝ ↦ -v) μ) := by simpa using hc
  rw [hG.iteratedDeriv_eq, iteratedDeriv_complexMGF hre, smul_eq_mul, smul_eq_mul,
    ← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v ↦ ?_)
  simp only [expTerm]
  push_cast
  have e1 : ((σ : ℂ) - c) ^ k * (-(v : ℂ)) ^ k = (((c : ℂ) - σ) * v) ^ k := by
    rw [← mul_pow]; congr 1; ring
  have e2 : cexp ((c : ℂ) * (-(v : ℂ))) = cexp (-(c : ℂ) * v) := by congr 1; ring
  rw [e2, ← e1]
  -- both sides are `(σ - c)^k (-v)^k e^{-cv} / k!`, grouped differently
  ring

/-- **Analytic continuation past `c` gives convergence to the left of `c`.** If the transform agrees
near `c` with `G`, holomorphic on the disc of radius `R` about `c`, then it converges at every real
`σ ∈ (c - R, c]`. -/
lemma mem_integrableExpSet_of_holomorphic_disc (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {R : ℝ}
    (hc : c ∈ interior (integrableExpSet (fun v : ℝ ↦ -v) μ)) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (c : ℂ) R))
    (hGF : G =ᶠ[𝓝 (c : ℂ)] complexMGF (fun v : ℝ ↦ -v) μ) (hσc : σ ≤ c) (hσR : c - R < σ) :
    σ ∈ integrableExpSet (fun v : ℝ ↦ -v) μ := by
  have hmem : (σ : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 hσc)]
    linarith
  have htay := Complex.hasSum_taylorSeries_on_ball hG hmem
  refine mem_integrableExpSet_of_summable_moments hμ hσc hc ?_
  refine Complex.summable_ofReal.1 (htay.summable.congr fun k ↦ ?_)
  exact taylor_term_eq hc hGF k

end Moments

/-! ### Step 2: no pole at the abscissa -/

/-- Two functions meromorphic on `re z > a` that agree far to the right agree near every other
point of the half-plane (the identity theorem for meromorphic functions on a connected set). -/
lemma eventuallyEq_of_eq_on_far_right {f g : ℂ → ℂ} {a b : ℝ}
    (hf : MeromorphicOn f {z : ℂ | a < z.re}) (hg : MeromorphicOn g {z : ℂ | a < z.re})
    (hfg : ∀ z : ℂ, b < z.re → f z = g z) {ρ : ℂ} (hρ : a < ρ.re) :
    f =ᶠ[𝓝[≠] ρ] g := by
  set x : ℝ := max a b + 1
  have hxa : a < x := by simp [x]; linarith [le_max_left a b]
  have hxb : b < x := by simp [x]; linarith [le_max_right a b]
  have hx : meromorphicOrderAt (f - g) (x : ℂ) = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show b < ((x : ℂ)).re by simpa using hxb)] with w hw
    exact sub_eq_zero.2 (hfg w hw)
  have hρtop : meromorphicOrderAt (f - g) ρ = ⊤ := by
    by_contra h
    exact (hf.sub hg).meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_re_gt a).isPreconnected hρ (by simpa using hxa) h hx
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 hρtop] with w hw
  exact sub_eq_zero.1 hw

section NoPole

variable {μ : Measure ℝ} {a : ℝ}

/-- The residue of `F` at the abscissa is a limit of `(x - a) F(x) ≥ 0`, hence nonnegative; with
`Re L ≤ 0` it vanishes. -/
lemma residue_eq_zero_of_nonneg {Ψ : ℂ → ℂ} {L : ℂ}
    (hnn : ∀ᶠ x : ℝ in 𝓝[>] a, 0 ≤ ((x : ℂ) - a) * Ψ x)
    (hres : Tendsto (fun z : ℂ ↦ (z - a) * Ψ z) (𝓝[≠] (a : ℂ)) (𝓝 L)) (hL : L.re ≤ 0) : L = 0 := by
  have hreal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have hlim := hres.comp hreal
  have h_ge : 0 ≤ L := ge_of_tendsto hlim hnn
  exact Complex.ext (le_antisymm hL h_ge.1) h_ge.2.symm

/-- **Removable singularity.** `(z - a) Ψ(z) → 0` and `Ψ` meromorphic at `a` give a function
holomorphic on a disc about `a` that agrees with `Ψ` off `a`. -/
lemma exists_holomorphic_extension {Ψ : ℂ → ℂ} (hΨ : MeromorphicAt Ψ a)
    (hres : Tendsto (fun z : ℂ ↦ (z - a) * Ψ z) (𝓝[≠] (a : ℂ)) (𝓝 0)) :
    ∃ (δ : ℝ) (G : ℂ → ℂ), 0 < δ ∧ DifferentiableOn ℂ G (ball (a : ℂ) δ) ∧
      ∀ z ∈ ball (a : ℂ) δ, z ≠ a → G z = Ψ z := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hΨ.eventually_analyticAt
  have hdiff : DifferentiableOn ℂ Ψ (ball (a : ℂ) ε \ {(a : ℂ)}) := fun z hz ↦
    (hball ⟨hz.1, hz.2⟩).differentiableAt.differentiableWithinAt
  have hsmall : (fun z ↦ Ψ z - Ψ a) =o[𝓝[≠] (a : ℂ)] fun z ↦ (z - a)⁻¹ := by
    refine (Asymptotics.isLittleO_iff_tendsto' (eventually_nhdsWithin_of_forall
      fun z (hz : z ≠ (a : ℂ)) h ↦ absurd (inv_eq_zero.1 h) (sub_ne_zero.2 hz))).2 ?_
    have h1 : Tendsto (fun z : ℂ ↦ (z - a) * Ψ a) (𝓝[≠] (a : ℂ)) (𝓝 0) := by
      have h0 : Tendsto (fun z : ℂ ↦ (z - a) * Ψ a) (𝓝 (a : ℂ)) (𝓝 (((a : ℂ) - a) * Ψ a)) :=
        (tendsto_id.sub_const (a : ℂ)).mul_const (Ψ a)
      simpa using h0.mono_left nhdsWithin_le_nhds
    have h2 := hres.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun z ↦ ?_
    simp only [div_inv_eq_mul]
    ring
  refine ⟨ε, Function.update Ψ (a : ℂ) (limUnder (𝓝[≠] (a : ℂ)) Ψ), hε,
    Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds _ hε) hdiff hsmall,
    fun z _ hz ↦ Function.update_of_ne hz _ _⟩

/-- **Landau's lemma, meromorphic form.** Let `μ` be carried by `[0, ∞)` and let its transform
converge to the right of `a`. If `Ψ` is meromorphic at `a`, equals the transform near every real
`x > a`, and has at most a simple pole at `a` with residue of nonpositive real part, then the
transform converges on a half-line `(b, ∞)` with `b < a`. -/
lemma exists_Ioi_subset_integrableExpSet (hμ : ∀ᵐ v ∂μ, 0 ≤ v)
    (ha : Ioi a ⊆ interior (integrableExpSet (fun v : ℝ ↦ -v) μ)) {Ψ : ℂ → ℂ}
    (hΨ : MeromorphicAt Ψ a)
    (hΨ_eq : ∀ x : ℝ, a < x → Ψ =ᶠ[𝓝[≠] (x : ℂ)] complexMGF (fun v : ℝ ↦ -v) μ) {c : ℂ}
    (hc : c.re ≤ 0) (hres : Tendsto (fun z : ℂ ↦ (z - a) * Ψ z) (𝓝[≠] (a : ℂ)) (𝓝 c)) :
    ∃ b : ℝ, b < a ∧ Ioi b ⊆ integrableExpSet (fun v : ℝ ↦ -v) μ := by
  -- values of `Ψ` on the real axis are those of the transform
  have hreal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) :=
    ((hasDerivAt_id' a).ofReal_comp.tendsto_nhdsNE one_ne_zero).mono_left (nhdsGT_le_nhdsNE a)
  have hval : ∀ᶠ x : ℝ in 𝓝[>] a, Ψ x = complexMGF (fun v : ℝ ↦ -v) μ x := by
    filter_upwards [hreal.eventually hΨ.eventually_analyticAt, self_mem_nhdsWithin] with x hx hxa
    have hFx := analyticAt_complexMGF (z := (x : ℂ)) (by simpa using ha hxa)
    exact ((hx.frequently_eq_iff_eventually_eq hFx).1 (hΨ_eq x hxa).frequently).self_of_nhds
  have hnn : ∀ᶠ x : ℝ in 𝓝[>] a, 0 ≤ ((x : ℂ) - a) * Ψ x := by
    filter_upwards [hval, self_mem_nhdsWithin] with x hx (hxa : a < x)
    rw [hx, complexMGF_ofReal]
    exact_mod_cast mul_nonneg (sub_nonneg.2 hxa.le) mgf_nonneg
  obtain rfl : c = 0 := residue_eq_zero_of_nonneg hnn hres hc
  obtain ⟨δ, G, hδ, hGd, hGΨ⟩ := exists_holomorphic_extension hΨ hres
  -- expand at `x₀ = a + δ/4` in the disc of radius `δ/2`, which reaches `a - δ/8`
  set x₀ : ℝ := a + δ / 4
  have hx₀a : a < x₀ := by simp [x₀]; linarith
  have hsub : ball (x₀ : ℂ) (δ / 2) ⊆ ball (a : ℂ) δ := by
    refine ball_subset_ball' ?_
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by simp [x₀]; linarith : 0 ≤ x₀ - a)]
    simp [x₀]; linarith
  have hGF : G =ᶠ[𝓝 (x₀ : ℂ)] complexMGF (fun v : ℝ ↦ -v) μ := by
    have hne : (x₀ : ℂ) ≠ a := Complex.ofReal_injective.ne hx₀a.ne'
    have hx₀ball : (x₀ : ℂ) ∈ ball (a : ℂ) δ := hsub (mem_ball_self (by linarith))
    have hFan := analyticAt_complexMGF (z := (x₀ : ℂ)) (by simpa using ha hx₀a)
    have hGan : AnalyticAt ℂ G x₀ := hGd.analyticAt (isOpen_ball.mem_nhds hx₀ball)
    -- `G = Ψ` near `x₀`, and `Ψ = F` on the punctured neighbourhood: compare by analyticity
    have hGΨ' : G =ᶠ[𝓝 (x₀ : ℂ)] Ψ := by
      filter_upwards [isOpen_ball.mem_nhds hx₀ball, isOpen_ne.mem_nhds hne] with z hz hza
      exact hGΨ z hz hza
    exact (hGan.frequently_eq_iff_eventually_eq hFan).1
      ((hGΨ'.filter_mono nhdsWithin_le_nhds).trans (hΨ_eq x₀ hx₀a)).frequently
  have hx₀S : x₀ ∈ interior (integrableExpSet (fun v : ℝ ↦ -v) μ) := ha hx₀a
  refine ⟨a - δ / 8, by linarith, fun σ hσ ↦ ?_⟩
  rcases le_or_gt σ x₀ with h | h
  · exact mem_integrableExpSet_of_holomorphic_disc hμ hx₀S (hGd.mono hsub) hGF h
      (by linarith [show σ > a - δ / 8 from hσ, show x₀ = a + δ / 4 from rfl])
  · exact interior_subset (ha (hx₀a.trans h))

end NoPole

/-! ### Step 3: the density attached to a one-sided bound -/

section Density

variable {E : ℝ → ℝ} {C β : ℝ}

/-- Past a threshold `V`, `E ≤ e^{(β-1)v}`; below it, `|E| ≤ C e^v`. So `E(v) e^v ≤ K e^{βv}` with
`K = 1 + |C| e^{2V}`. -/
lemma exists_mul_exp_le {V : ℝ} (hV : 0 ≤ V) (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v)
    (hβ : 0 < β) (hV_le : ∀ v ≥ V, E v ≤ Real.exp ((β - 1) * v)) :
    ∀ v : ℝ, 0 < v → E v * Real.exp v ≤ (1 + |C| * Real.exp (2 * V)) * Real.exp (β * v) := by
  intro v hv
  have hK0 : 0 ≤ |C| * Real.exp (2 * V) := by positivity
  rcases le_total V v with hVv | hvV
  · calc E v * Real.exp v ≤ Real.exp ((β - 1) * v) * Real.exp v :=
          mul_le_mul_of_nonneg_right (hV_le v hVv) (Real.exp_pos _).le
      _ = Real.exp (β * v) := by rw [← Real.exp_add]; ring_nf
      _ ≤ (1 + |C| * Real.exp (2 * V)) * Real.exp (β * v) :=
          le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  · have h1 : E v ≤ |C| * Real.exp v :=
      (le_abs_self _).trans ((hE_growth v hv.le).trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
    have h2 : Real.exp v * Real.exp v ≤ Real.exp (2 * V) * Real.exp (β * v) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      nlinarith [mul_nonneg hβ.le hv.le]
    calc E v * Real.exp v ≤ |C| * Real.exp v * Real.exp v :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = |C| * (Real.exp v * Real.exp v) := by ring
      _ ≤ |C| * (Real.exp (2 * V) * Real.exp (β * v)) := mul_le_mul_of_nonneg_left h2 (abs_nonneg C)
      _ ≤ (1 + |C| * Real.exp (2 * V)) * Real.exp (β * v) := by
          nlinarith [Real.exp_pos (β * v)]

/-- The positive measure `(K e^{βv} - E(v) e^v) dv` on `v > 0` has transform
`K/(s - β) - ∫₀^∞ E(v) e^{(1-s)v} dv` for `Re s > β + 2`. -/
lemma exists_measure_with_transform (hE : Measurable E)
    (hE_growth : ∀ v ≥ (0 : ℝ), |E v| ≤ C * Real.exp v) (hβ : 0 < β) {V : ℝ} (hV : 0 ≤ V)
    (hV_le : ∀ v ≥ V, E v ≤ Real.exp ((β - 1) * v)) :
    ∃ (μ : Measure ℝ) (K : ℝ), (∀ᵐ v ∂μ, 0 ≤ v) ∧ ∀ s : ℂ, β + 2 < s.re →
      s.re ∈ integrableExpSet (fun v : ℝ ↦ -v) μ ∧
      complexMGF (fun v : ℝ ↦ -v) μ s =
        K / (s - β) - ∫ v : ℝ in Ioi 0, E v * cexp ((1 - s) * v) := by
  set K : ℝ := 1 + |C| * Real.exp (2 * V)
  have hK := exists_mul_exp_le hV hE_growth hβ hV_le
  let w (v : ℝ) : NNReal := (K * Real.exp (β * v) - E v * Real.exp v).toNNReal
  have hw : Measurable w := by
    refine Measurable.real_toNNReal ?_
    exact ((Real.measurable_exp.comp (measurable_const_mul β)).const_mul K).sub
      (hE.mul Real.measurable_exp)
  let μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (w v : ENNReal)
  refine ⟨μ, K, ?_, fun s hs ↦ ?_⟩
  · refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v) using hv.le
  have hsβ : ((β : ℂ) - s).re < 0 := by simp; linarith
  have int_exp : IntegrableOn (fun v : ℝ ↦ (K : ℂ) * cexp ((β - s) * v)) (Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi hsβ 0).const_mul K
  have int_E := integrableOn_laplace_of_abs_le hE hE_growth (s := s) (by linarith)
  have heq : (fun v : ℝ ↦ w v • cexp (s * ((-v : ℝ) : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun v : ℝ ↦ (K : ℂ) * cexp ((β - s) * v) - E v * cexp ((1 - s) * v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have h1 : cexp ((β - s) * v) = cexp ((β : ℂ) * v) * cexp (s * ((-v : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    have h2 : cexp ((1 - s) * v) = cexp (v : ℂ) * cexp (s * ((-v : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; push_cast; ring_nf
    rw [NNReal.smul_def, show (w v : ℝ) = K * Real.exp (β * v) - E v * Real.exp v from
      Real.coe_toNNReal _ (sub_nonneg.2 (hK v hv)), Complex.real_smul, h1, h2]
    push_cast
    ring
  have int_μ : Integrable (fun v : ℝ ↦ cexp (s * ((-v : ℝ) : ℂ))) μ :=
    (integrable_withDensity_iff_integrable_smul hw).2 ((int_exp.sub int_E).congr heq.symm)
  refine ⟨int_μ.norm.congr (.of_forall fun v ↦ by simp [Complex.norm_exp]), ?_⟩
  calc complexMGF (fun v : ℝ ↦ -v) μ s
      = ∫ v : ℝ in Ioi 0, w v • cexp (s * ((-v : ℝ) : ℂ)) :=
        integral_withDensity_eq_integral_smul hw _
    _ = ∫ v : ℝ in Ioi 0, ((K : ℂ) * cexp ((β - s) * v) - E v * cexp ((1 - s) * v)) :=
        integral_congr_ae heq
    _ = _ := by
        rw [integral_sub int_exp int_E, integral_const_mul, integral_exp_mul_complex_Ioi hsβ,
          show (β : ℂ) - s = -(s - β) by ring]
        simp [div_eq_mul_inv]
        rw [show (β : ℂ) - s = -(s - β) by ring, inv_neg, mul_neg, neg_neg]

end Density

/-! ### Step 4: `IsPolar.landau` -/

/-- **No pole to the right of `β`.** Suppose `IsPolar E r`. Let `β > 0`; if `E(v) ≤ e^{(β-1)v}` for
all large `v` and the residues `r x` at real `x > β` have `0 ≤ Re (r x)`, then `r ρ = 0` for every
`ρ` with `Re ρ > β`. -/
lemma IsPolar.landau {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0 < β)
    (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re) (hE_le : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v))
    {ρ : ℂ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨hE, C, Φ, hΦ, hE_growth, Φ_eq, Φ_res⟩ := h
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.1 hE_le
  obtain ⟨μ, K, hμ, hμT⟩ := exists_measure_with_transform hE hE_growth hβ (le_max_right V₀ 0)
    (fun v hv ↦ hV₀ v ((le_max_left V₀ 0).trans hv))
  -- `Ψ` continues the transform `F` of `μ` to a meromorphic function with residues `-r`
  set S : Set ℝ := integrableExpSet (fun v : ℝ ↦ -v) μ
  set F : ℂ → ℂ := complexMGF (fun v : ℝ ↦ -v) μ
  let Ψ (s : ℂ) : ℂ := K / (s - β) - Φ s
  have far (s : ℂ) (hs : β + 2 < s.re) : Ψ s = F s := by
    simp [Ψ, F, (hμT s hs).2, Φ_eq s (by linarith)]
  have Ψ_mero : Meromorphic Ψ := fun z ↦ by have := hΦ z; fun_prop
  have Ψ_res (z₀ : ℂ) (hz₀ : β < z₀.re) :
      Tendsto (fun z ↦ (z - z₀) * Ψ z) (𝓝[≠] z₀) (𝓝 (-r z₀)) := by
    have hK : ContinuousAt (fun s : ℂ ↦ (K : ℂ) / (s - β)) z₀ := by
      fun_prop (disch := exact sub_ne_zero.2 fun h_eq ↦ by simp [h_eq] at hz₀)
    simpa [Ψ, mul_sub] using (tendsto_sub_mul_of_continuousAt hK).sub (Φ_res z₀ (hβ.trans hz₀))
  -- the abscissa of convergence, never below `β`
  have bdd : BddAbove Sᶜ := ⟨β + 2, fun x hx ↦ le_of_not_gt fun hlt ↦ hx (hμT x hlt).1⟩
  obtain ⟨a, ha⟩ : ∃ a : ℝ, IsLUB (insert β Sᶜ) a := Real.exists_isLUB (by simp) (bdd.insert β)
  have hIoi : Ioi a ⊆ interior S := interior_maximal
    (fun x hx ↦ of_not_not fun hxS ↦ hx.not_ge (ha.1 (mem_insert_of_mem β hxS))) isOpen_Ioi
  have F_an {z : ℂ} (hz : a < z.re) : AnalyticAt ℂ F z := analyticAt_complexMGF (hIoi hz)
  have Ψ_eq {z : ℂ} (hz : a < z.re) : Ψ =ᶠ[𝓝[≠] z] F :=
    eventuallyEq_of_eq_on_far_right (fun w _ ↦ Ψ_mero w) (fun w hw ↦ (F_an hw).meromorphicAt)
      far hz
  obtain rfl | hβa : β = a ∨ β < a := (ha.1 (mem_insert β Sᶜ)).eq_or_lt
  · -- the residue of `Ψ` at `ρ` equals that of the analytic `F`, namely `0`
    have := tendsto_nhds_unique ((Ψ_res ρ hρ).congr' (Ψ_eq hρ).mul_left)
      (tendsto_sub_mul_of_continuousAt (F_an hρ).continuousAt)
    simpa using this
  · -- `a > β`: the residue at `a` has nonpositive real part, so the transform converges left of `a`
    have res_nonpos : (-r a).re ≤ 0 := by simpa using hr a hβa
    obtain ⟨b, hba, hb⟩ := exists_Ioi_subset_integrableExpSet hμ hIoi (Ψ_mero a)
      (fun x hx ↦ Ψ_eq (by simpa using hx)) res_nonpos (Ψ_res a (by simpa using hβa))
    obtain ⟨σ, hσ, hσ_gt, -⟩ : ∃ σ ∈ insert β Sᶜ, max β b < σ ∧ σ ≤ a :=
      ha.exists_between (max_lt hβa hba)
    obtain ⟨hβσ, hbσ⟩ := max_lt_iff.mp hσ_gt
    exact absurd (hb hbσ) (hσ.resolve_left hβσ.ne')

end New
