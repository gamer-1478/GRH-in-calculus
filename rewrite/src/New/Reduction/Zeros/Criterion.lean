import Lib.Analytic.QuadraticTwist
import New.Reduction.Zeros.PrimeError

/-!
# The one-sided criterion for a zero-free half-plane

An eventual upper bound `R_q(x) ≤ x^(β-1)`, for all primes `d` of a suitable class, excludes zeros
`ρ ≠ 1` of `L(s, ψ)` in `re s > β`.

The Landau argument is carried out here on explicit integrals. A density `f ≥ 0` is built from the
one-sided bound. If its Laplace transform continues analytically to a disc about a real `c`
reaching past a point `σ < c`, then `∫ f(v) e^{-σv} dv` converges: the Taylor coefficients at `c`
are the moments `∫ vᵏ f(v) e^{-cv}`, all of one sign, and monotone convergence sums them. Then
`|F(σ + it)| ≤ F(σ)` shows that the transform has no pole right of `β`.
-/

open Complex Filter Nat Real Set MeasureTheory Topology Metric ProbabilityTheory

namespace New

/-! ### Laplace transforms of positive measures on `[0, ∞)` -/

/-- **Monotone convergence on Taylor coefficients.** Let `μ` be carried by `[0, ∞)`, with
`F(s) = ∫ e^{-sv} dμ` convergent near `c`. If `G` agrees with `F` near `c` and is holomorphic on the
disc of radius `R` about `c`, then `F` converges at every real `σ ∈ (c - R, c]`. -/
lemma integrable_exp_neg_of_holomorphic_disc {μ : Measure ℝ} (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {c R σ : ℝ}
    (hc : c ∈ interior (integrableExpSet (fun v : ℝ ↦ -v) μ)) {G : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (ball (c : ℂ) R))
    (hGF : G =ᶠ[𝓝 (c : ℂ)] complexMGF (fun v : ℝ ↦ -v) μ) (hσc : σ ≤ c) (hσR : c - R < σ) :
    σ ∈ integrableExpSet (fun v : ℝ ↦ -v) μ := by
  have hmem : (σ : ℂ) ∈ ball (c : ℂ) R := by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.2 hσc)]
    linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball hG hmem
  -- the `k`-th Taylor term is the integral of a non-negative function
  set term : ℕ → ℝ → ℝ := fun k v ↦ ((c - σ) * v) ^ k / k ! * Real.exp (c * -v) with hterm
  have hint (k : ℕ) : Integrable (term k) μ := by
    have h := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := fun v : ℝ ↦ -v)
      hc k).const_mul ((σ - c) ^ k / k !)
    refine h.congr (.of_forall fun v ↦ ?_)
    simp only [hterm]
    rw [show (c - σ) * v = (σ - c) * -v by ring, mul_pow]
    ring
  have hpos (k : ℕ) : 0 ≤ᵐ[μ] term k := by
    filter_upwards [hμ] with v hv
    have : 0 ≤ (c - σ) * v := mul_nonneg (sub_nonneg.2 hσc) hv
    simp only [hterm, Pi.zero_apply]
    positivity
  have hcoef (k : ℕ) : (k ! : ℂ)⁻¹ • ((σ : ℂ) - c) ^ k • iteratedDeriv k G c =
      ((∫ v, term k v ∂μ : ℝ) : ℂ) := by
    have hre : (c : ℂ).re ∈ interior (integrableExpSet (fun v : ℝ ↦ -v) μ) := by simpa using hc
    rw [hGF.iteratedDeriv_eq, iteratedDeriv_complexMGF hre, smul_eq_mul, smul_eq_mul,
      ← integral_complex_ofReal, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [hterm]
    push_cast
    rw [show ((c : ℂ) - σ) * v = ((σ : ℂ) - c) * -v by ring, mul_pow]
    ring
  have hsum : Summable fun k ↦ ∫ v, term k v ∂μ :=
    Complex.summable_ofReal.1 (htaylor.summable.congr hcoef)
  have hexp (v : ℝ) : HasSum (fun k ↦ term k v) (Real.exp (σ * -v)) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((c - σ) * v)).mul_right (Real.exp (c * -v))
    rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add] at h
    rwa [show (c - σ) * v + c * -v = σ * -v by ring] at h
  change Integrable (fun v : ℝ ↦ Real.exp (σ * -v)) μ
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun v ↦ (Real.exp_pos _).le)]
  have hswap : ∫⁻ v, ENNReal.ofReal (Real.exp (σ * -v)) ∂μ =
      ∑' k, ENNReal.ofReal (∫ v, term k v ∂μ) := by
    have hpt : ∀ᵐ v ∂μ, ENNReal.ofReal (Real.exp (σ * -v)) = ∑' k, ENNReal.ofReal (term k v) := by
      filter_upwards [ae_all_iff.2 hpos] with v hv
      rw [← (hexp v).tsum_eq, ENNReal.ofReal_tsum_of_nonneg hv (hexp v).summable]
    rw [lintegral_congr_ae hpt, lintegral_tsum fun k ↦
      ((hint k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)]
    exact tsum_congr fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hint k) (hpos k)).symm
  rw [hswap]
  exact hsum.tsum_ofReal_lt_top

/-- A meromorphic function equal to an analytic one far to the right of `a` equals it near every
point of the half-plane `re z > a`. -/
lemma eventuallyEq_right_half_plane {Ψ F : ℂ → ℂ} {a b : ℝ} (hΨ : Meromorphic Ψ)
    (hF : ∀ z : ℂ, a < z.re → AnalyticAt ℂ F z) (hfar : ∀ z : ℂ, b < z.re → Ψ z = F z) {z : ℂ}
    (hz : a < z.re) : Ψ =ᶠ[𝓝[≠] z] F := by
  set H : Set ℂ := {w : ℂ | a < w.re}
  have hmer : MeromorphicOn (Ψ - F) H := fun w hw ↦ (hΨ w).sub (hF w hw).meromorphicAt
  obtain ⟨x, hxa, hxb⟩ : ∃ x : ℝ, a < x ∧ b < x :=
    ⟨max a b + 1, by linarith [le_max_left a b], by linarith [le_max_right a b]⟩
  have hx : meromorphicOrderAt (Ψ - F) x = ⊤ := by
    refine meromorphicOrderAt_eq_top_iff.2 (eventually_nhdsWithin_of_eventually_nhds ?_)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show b < (x : ℂ).re by simpa)] with w hw
    exact sub_eq_zero.2 (hfar w hw)
  have hz_top : meromorphicOrderAt (Ψ - F) z = ⊤ := by
    by_contra h
    exact hmer.meromorphicOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt a).isPreconnected
      (x := z) (y := x) hz (by simpa [H] using hxa) h hx
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 hz_top] with w hw
  exact sub_eq_zero.1 hw

/-- **Landau.** Let `μ` be carried by `[0, ∞)` with transform `F` convergent far to the right and
equal there to a meromorphic `Ψ`. Suppose that at each real `x > β` the function `Ψ` has at most a
simple pole, with residue of non-positive real part. Then `F` converges at every `σ > β`. -/
lemma integrable_exp_neg_of_residue_nonpos {μ : Measure ℝ} (hμ : ∀ᵐ v ∂μ, 0 ≤ v) {β b : ℝ}
    {Ψ : ℂ → ℂ} (hΨ : Meromorphic Ψ)
    (hconv : ∀ σ : ℝ, b < σ → σ ∈ integrableExpSet (fun v : ℝ ↦ -v) μ)
    (hfar : ∀ z : ℂ, b < z.re → Ψ z = complexMGF (fun v : ℝ ↦ -v) μ z)
    (hres : ∀ x : ℝ, β < x → ∃ L : ℂ, L.re ≤ 0 ∧
      Tendsto (fun z ↦ (z - x) * Ψ z) (𝓝[≠] (x : ℂ)) (𝓝 L)) :
    ∀ σ : ℝ, β < σ → σ ∈ integrableExpSet (fun v : ℝ ↦ -v) μ := by
  set S := integrableExpSet (fun v : ℝ ↦ -v) μ with hS
  set F := complexMGF (fun v : ℝ ↦ -v) μ with hF
  set A : Set ℝ := {x | β ≤ x ∧ ∀ τ, x < τ → τ ∈ S} with hA
  have hAne : A.Nonempty := ⟨max β b, le_max_left _ _, fun τ hτ ↦
    hconv τ (lt_of_le_of_lt (le_max_right _ _) hτ)⟩
  have hAbdd : BddBelow A := ⟨β, fun x hx ↦ hx.1⟩
  set a := sInf A with ha
  have haβ : β ≤ a := le_csInf hAne fun x hx ↦ hx.1
  have haS : ∀ τ, a < τ → τ ∈ S := by
    intro τ hτ
    obtain ⟨x, hx, hxτ⟩ := exists_lt_of_csInf_lt hAne hτ
    exact hx.2 τ hxτ
  suffices h : a ≤ β by
    intro σ hσ
    exact haS σ (lt_of_le_of_lt h hσ)
  by_contra hcon
  have hβa : β < a := not_le.1 hcon
  have hint : Ioi a ⊆ interior S := interior_maximal (fun τ hτ ↦ haS τ hτ) isOpen_Ioi
  have hFan (z : ℂ) (hz : a < z.re) : AnalyticAt ℂ F z := analyticAt_complexMGF (hint hz)
  have hΨF (z : ℂ) (hz : a < z.re) : Ψ =ᶠ[𝓝[≠] z] F :=
    eventuallyEq_right_half_plane hΨ hFan hfar hz
  -- the residue at `a` vanishes: it is a limit of `(x - a) F(x) ≥ 0`
  obtain ⟨L, hLre, hL⟩ := hres a hβa
  have hreal : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] a) (𝓝[≠] (a : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x (hx : a < x) ↦ ?_⟩
    exact Complex.ofReal_injective.ne hx.ne'
  have hval : ∀ᶠ x : ℝ in 𝓝[>] a, ((x : ℂ) - a) * Ψ x = (((x - a) * mgf (fun v ↦ -v) μ x : ℝ) : ℂ) := by
    filter_upwards [hreal.eventually (hΨ a).eventually_analyticAt, self_mem_nhdsWithin]
      with x hx (hxa : a < x)
    have hFx := hFan x (by simpa using hxa)
    have h := (hx.frequently_eq_iff_eventually_eq hFx).1 (hΨF x (by simpa using hxa)).frequently
    rw [h.self_of_nhds, hF, complexMGF_ofReal]
    push_cast
    rfl
  have hLlim := (hL.comp hreal).congr' hval
  have hL0 : L = 0 := by
    have hre : 0 ≤ L.re := by
      have := (Complex.continuous_re.tendsto L).comp hLlim
      refine ge_of_tendsto this (eventually_nhdsWithin_of_forall fun x (hx : a < x) ↦ ?_)
      simpa using mul_nonneg (sub_nonneg.2 hx.le) mgf_nonneg
    have him : L.im = 0 := by
      have := (Complex.continuous_im.tendsto L).comp hLlim
      refine tendsto_nhds_unique this ?_
      simp [Function.comp_def]
    exact Complex.ext (le_antisymm hLre hre) him
  rw [hL0] at hL
  -- so `Ψ` has a removable singularity at `a`
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 (hΨ a).eventually_analyticAt
  set δ := min ε (a - β) with hδ
  have hδ0 : 0 < δ := lt_min hε (sub_pos.2 hβa)
  have hdiff : DifferentiableOn ℂ Ψ (ball (a : ℂ) δ \ {(a : ℂ)}) := fun z hz ↦
    (hball ⟨ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩).differentiableAt.differentiableWithinAt
  have hsmall : (fun z ↦ Ψ z - Ψ a) =o[𝓝[≠] (a : ℂ)] fun z ↦ (z - a)⁻¹ := by
    refine (Asymptotics.isLittleO_iff_tendsto' (eventually_nhdsWithin_of_forall
      fun z (hz : z ≠ (a : ℂ)) h ↦ absurd (inv_eq_zero.1 h) (sub_ne_zero.2 hz))).2 ?_
    have h1 : Tendsto (fun z : ℂ ↦ (z - a) * Ψ a) (𝓝[≠] (a : ℂ)) (𝓝 0) :=
      tendsto_sub_mul_of_continuousAt continuousAt_const
    have h2 := hL.sub h1
    rw [sub_zero] at h2
    refine h2.congr fun z ↦ ?_
    rw [div_inv_eq_mul]
    ring
  set G := Function.update Ψ (a : ℂ) (limUnder (𝓝[≠] (a : ℂ)) Ψ) with hG
  have hGd : DifferentiableOn ℂ G (ball (a : ℂ) δ) :=
    Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds _ hδ0) hdiff hsmall
  -- expand at `c = a + δ/4` in a disc of radius `δ/2`, which reaches `a - δ/8`
  set c : ℝ := a + δ / 4 with hc
  have hac : a < c := by linarith
  have hsub : ball (c : ℂ) (δ / 2) ⊆ ball (a : ℂ) δ := by
    refine ball_subset_ball' ?_
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ c - a)]
    linarith
  have hcS : c ∈ interior S := hint hac
  have hGF : G =ᶠ[𝓝 (c : ℂ)] F := by
    have hcne : (c : ℂ) ≠ a := Complex.ofReal_injective.ne hac.ne'
    have hcball : (c : ℂ) ∈ ball (a : ℂ) δ := hsub (mem_ball_self (by linarith))
    have hΨc : AnalyticAt ℂ Ψ c := hball ⟨ball_subset_ball (min_le_left _ _) hcball, hcne⟩
    have h := (hΨc.frequently_eq_iff_eventually_eq (hFan c (by simpa using hac))).1
      (hΨF c (by simpa using hac)).frequently
    filter_upwards [h, isOpen_ne.mem_nhds hcne] with z hz hza
    rw [hG, Function.update_of_ne hza, hz]
  have hσ : a - δ / 8 ∈ S :=
    integrable_exp_neg_of_holomorphic_disc hμ hcS (hGd.mono hsub) hGF (by linarith) (by linarith)
  have hmemA : max β (a - δ / 8) ∈ A := by
    refine ⟨le_max_left _ _, fun τ hτ ↦ ?_⟩
    have hτ' : a - δ / 8 < τ := lt_of_le_of_lt (le_max_right _ _) hτ
    rcases le_or_gt τ a with h | h
    · exact integrable_exp_neg_of_holomorphic_disc hμ hcS (hGd.mono hsub) hGF (by linarith)
        (by linarith)
    · exact haS τ h
  exact absurd (csInf_le hAbdd hmemA) (not_le.2 (max_lt hβa (by linarith)))

/-- **No residue right of `β`.** Under `IsPolar E r`, an eventual bound `E(v) ≤ e^{(β-1)v}` and
non-negative residues at real points right of `β` force `r ρ = 0` for `re ρ > β`. -/
lemma IsPolar.residue_eq_zero_of_le {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ}
    (hβ : 1 / 2 < β) (hr : ∀ x : ℝ, β < x → 0 ≤ (r x).re)
    (hE : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β - 1) * v)) {ρ : ℂ} (hρ : β < ρ.re) : r ρ = 0 := by
  obtain ⟨hEm, C, Φ, hΦ, hgrowth, htrans, hres⟩ := h
  have hβ0 : 0 < β := by linarith
  -- the density `f(v) = K e^{βv} - E(v) e^v ≥ 0`
  obtain ⟨V, hV⟩ := eventually_atTop.1 hE
  set K : ℝ := 1 + |C| * Real.exp (2 * |V|) with hK
  have hK1 : 1 ≤ K := le_add_of_nonneg_right (by positivity)
  set f : ℝ → ℝ := fun v ↦ K * Real.exp (β * v) - E v * Real.exp v with hf
  have hf0 (v : ℝ) (hv : 0 ≤ v) : 0 ≤ f v := by
    refine sub_nonneg.2 ?_
    rcases le_total V v with hVv | hvV
    · calc E v * Real.exp v ≤ Real.exp ((β - 1) * v) * Real.exp v :=
            mul_le_mul_of_nonneg_right (hV v hVv) (Real.exp_pos _).le
        _ = Real.exp (β * v) := by rw [← Real.exp_add]; ring_nf
        _ ≤ K * Real.exp (β * v) := le_mul_of_one_le_left (Real.exp_pos _).le hK1
    · have h1 : E v ≤ |C| * Real.exp v := (le_abs_self _).trans
        ((hgrowth v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le))
      have h2 : Real.exp v * Real.exp v ≤ Real.exp (2 * |V|) * Real.exp (β * v) := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
        nlinarith [le_abs_self V, mul_nonneg hβ0.le hv]
      calc E v * Real.exp v ≤ |C| * Real.exp v * Real.exp v :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = |C| * (Real.exp v * Real.exp v) := by ring
        _ ≤ |C| * (Real.exp (2 * |V|) * Real.exp (β * v)) :=
            mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
        _ ≤ K * Real.exp (β * v) := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le
  set w : ℝ → NNReal := fun v ↦ (f v).toNNReal with hw
  have hwm : Measurable w := by
    refine Measurable.real_toNNReal ?_
    exact ((Real.measurable_exp.comp (measurable_const_mul β)).const_mul K).sub
      (hEm.mul Real.measurable_exp)
  set μ : Measure ℝ := (volume.restrict (Ioi 0)).withDensity fun v ↦ (w v : ENNReal) with hμdef
  have hμ : ∀ᵐ v ∂μ, 0 ≤ v := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact le_of_lt hv
  -- its transform is `K/(s - β) - Φ(s)`
  set Ψ : ℂ → ℂ := fun s ↦ K / (s - β) - Φ s with hΨdef
  have hfar (s : ℂ) (hs : β + 2 < s.re) : s.re ∈ integrableExpSet (fun v : ℝ ↦ -v) μ ∧
      Ψ s = complexMGF (fun v : ℝ ↦ -v) μ s := by
    have hsβ : ((β : ℂ) - s).re < 0 := by
      rw [sub_re, ofReal_re]
      linarith
    have hs2 : 2 < s.re := by linarith
    have int_exp : IntegrableOn (fun v : ℝ ↦ (K : ℂ) * cexp ((β - s) * v)) (Ioi 0) :=
      Integrable.const_mul (integrableOn_exp_mul_complex_Ioi hsβ 0) _
    have int_E := integrableOn_laplace_of_abs_le hEm hgrowth (s := s) hs2
    have heq : (fun v : ℝ ↦ w v • cexp (s * ((-v : ℝ) : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
        fun v : ℝ ↦ (K : ℂ) * cexp ((β - s) * v) - E v * cexp ((1 - s) * v) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have h1 : cexp ((β - s) * v) = cexp ((β : ℂ) * v) * cexp (s * ((-v : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      have h2 : cexp ((1 - s) * v) = cexp (v : ℂ) * cexp (s * ((-v : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        push_cast
        ring_nf
      rw [NNReal.smul_def, hw, Real.coe_toNNReal _ (hf0 v hv.le), Complex.real_smul, h1, h2]
      simp only [hf]
      push_cast
      ring
    have int_μ : Integrable (fun v : ℝ ↦ cexp (s * ((-v : ℝ) : ℂ))) μ :=
      (integrable_withDensity_iff_integrable_smul hwm).2
        ((int_exp.sub int_E).congr heq.symm)
    refine ⟨int_μ.norm.congr (.of_forall fun v ↦ by simp [Complex.norm_exp]), ?_⟩
    have hF : complexMGF (fun v : ℝ ↦ -v) μ s =
        ∫ v in Ioi (0 : ℝ), w v • cexp (s * ((-v : ℝ) : ℂ)) :=
      integral_withDensity_eq_integral_smul hwm _
    rw [hF, integral_congr_ae heq, integral_sub int_exp int_E, integral_const_mul,
      integral_exp_mul_complex_Ioi hsβ, hΨdef]
    simp only [htrans s hs2]
    rw [ofReal_zero, mul_zero, Complex.exp_zero, show (β : ℂ) - s = -(s - β) by ring,
      neg_div_neg_eq, mul_one_div]
  have hΨm : Meromorphic Ψ := fun z ↦ by
    have := hΦ z
    simp only [hΨdef]
    fun_prop
  have hΨres (z₀ : ℂ) (hz₀ : β < z₀.re) :
      Tendsto (fun z ↦ (z - z₀) * Ψ z) (𝓝[≠] z₀) (𝓝 (-r z₀)) := by
    have hne : z₀ - β ≠ 0 := sub_ne_zero.2 fun h ↦ by simp [h] at hz₀
    have hcont : ContinuousAt (fun s : ℂ ↦ (K : ℂ) / (s - β)) z₀ :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne
    have h := (tendsto_sub_mul_of_continuousAt hcont).sub (hres z₀ (hβ0.trans hz₀))
    rw [zero_sub] at h
    exact h.congr fun z ↦ by simp only [hΨdef]; ring
  have hconv : ∀ σ : ℝ, β < σ → σ ∈ integrableExpSet (fun v : ℝ ↦ -v) μ := by
    refine integrable_exp_neg_of_residue_nonpos hμ (b := β + 2) hΨm (fun σ hσ ↦ ?_)
      (fun z hz ↦ (hfar z hz).2) fun x hx ↦
        ⟨-r x, by simpa using hr x hx, hΨres x (by simpa using hx)⟩
    simpa using (hfar (σ : ℂ) (by simpa using hσ)).1
  -- approach `ρ` horizontally: `|F(σ + i t)| ≤ F(σ)`, which stays bounded
  set F := complexMGF (fun v : ℝ ↦ -v) μ with hF
  have hint : Ioi β ⊆ interior (integrableExpSet (fun v : ℝ ↦ -v) μ) :=
    interior_maximal (fun σ hσ ↦ hconv σ hσ) isOpen_Ioi
  have hFan (z : ℂ) (hz : β < z.re) : AnalyticAt ℂ F z := analyticAt_complexMGF (hint hz)
  have hΨF : Ψ =ᶠ[𝓝[≠] ρ] F :=
    eventuallyEq_right_half_plane hΨm hFan (fun z hz ↦ (hfar z hz).2) hρ
  set path : ℝ → ℂ := fun σ ↦ ρ + ((σ - ρ.re : ℝ) : ℂ) with hpath
  have hpath_lim : Tendsto path (𝓝[>] ρ.re) (𝓝[≠] ρ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun σ (hσ : ρ.re < σ) ↦ ?_⟩
    · have hc : Continuous path := by
        simp only [hpath]
        fun_prop
      have h := (hc.tendsto ρ.re).mono_left (nhdsWithin_le_nhds (s := Ioi ρ.re))
      simpa [hpath] using h
    · show path σ ≠ ρ
      simp [hpath, sub_eq_zero, hσ.ne']
  have hzero : Tendsto (fun σ ↦ (path σ - ρ) * Ψ (path σ)) (𝓝[>] ρ.re) (𝓝 0) := by
    have hmgf : Tendsto (fun σ : ℝ ↦ (σ - ρ.re) * ‖F σ‖) (𝓝[>] ρ.re) (𝓝 0) := by
      have hc : ContinuousAt (fun σ : ℝ ↦ (σ - ρ.re) * ‖F σ‖) ρ.re := by
        refine (continuousAt_id.sub continuousAt_const).mul (ContinuousAt.norm ?_)
        exact ContinuousAt.comp (g := F) (f := fun σ : ℝ ↦ (σ : ℂ))
          (hFan _ (by simpa using hρ)).continuousAt Complex.continuous_ofReal.continuousAt
      have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi ρ.re))
      simpa using h
    refine squeeze_zero_norm' ?_ hmgf
    filter_upwards [hpath_lim.eventually hΨF, self_mem_nhdsWithin] with σ hσF (hσ : ρ.re < σ)
    have hre : (path σ).re = σ := by simp [hpath]
    have hle : ‖F (path σ)‖ ≤ ‖F σ‖ := by
      have h1 : ‖F (path σ)‖ ≤ mgf (fun v : ℝ ↦ -v) μ σ := by
        have := norm_complexMGF_le_mgf (X := fun v : ℝ ↦ -v) (μ := μ) (z := path σ)
        rwa [hre] at this
      have h2 : F σ = (mgf (fun v : ℝ ↦ -v) μ σ : ℂ) := complexMGF_ofReal σ
      rw [h2, Complex.norm_real]
      exact h1.trans (le_abs_self _)
    have hdist : ‖path σ - ρ‖ = σ - ρ.re := by
      simp only [hpath, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (sub_pos.2 hσ)
    rw [norm_mul, hσF, hdist]
    exact mul_le_mul_of_nonneg_left hle (sub_pos.2 hσ).le
  have huniq := tendsto_nhds_unique ((hΨres ρ hρ).comp hpath_lim) hzero
  exact neg_eq_zero.1 huniq

end New

/-- **One-sided criterion.** If for every prime `d ≡ d₀ (mod q₀)` the remainder is eventually at
most `x^(β-1)`, then `L(ρ, ψ) ≠ 0` for `ρ ≠ 1` with `re ρ > β`. -/
theorem New.LFunction_ne_zero_of_primeRemainder_le {q₀ : ℕ} [NeZero q₀] (hq₀ : 8 ∣ q₀) {d₀ : ℕ}
    (hd₀_mod : d₀ % 8 = 7) (hd₀_cop : d₀.Coprime q₀) {β : ℝ} (hβ : 1 / 2 < β)
    (h_bound : ∀ d : Primes, (d : ℕ) ≡ d₀ [MOD q₀] →
      ∀ᶠ x : ℝ in atTop, primeRemainder d q₀ x ≤ x ^ (β - 1))
    (ψ : DirichletCharacter ℂ q₀) {ρ : ℂ} (hρ_ne : ρ ≠ 1) (hρ_re : β < ρ.re) :
    ψ.LFunction ρ ≠ 0 := by
  intro hL
  have h_class (d : Primes) (hd : ((d : ℕ) : ZMod q₀) = d₀) :
      (d : ℕ) ≡ d₀ [MOD q₀] ∧ (d : ℕ) % 8 = 7 ∧ q₀.Coprime d := by
    have hmod := (ZMod.natCast_eq_natCast_iff (d : ℕ) d₀ q₀).1 hd
    refine ⟨hmod, (show (d : ℕ) % 8 = d₀ % 8 from hmod.of_dvd hq₀).trans hd₀_mod, ?_⟩
    exact Nat.Coprime.symm ((show (d : ℕ).gcd q₀ = d₀.gcd q₀ from hmod.gcd_eq).trans hd₀_cop)
  obtain ⟨d, hd, h_twist⟩ := exists_entireL_quadTwist_ne_zero (N := q₀) (a := (d₀ : ZMod q₀))
    |ρ.im| hβ ((ZMod.isUnit_iff_coprime d₀ q₀).2 hd₀_cop) fun d hd ↦ (h_class d hd).2
  obtain ⟨hmod, h8, hcop⟩ := h_class d hd
  set n : ℂ → ℕ := fun s ↦ ∑ χ : DirichletCharacter ℂ q₀, analyticOrderNatAt (entireL χ) s with hn
  have h_polar := isPolar_primeRemainder (d := d) (q := q₀) h8 hcop
  -- in the box the twisted orders vanish, so the residue counts zeros
  have h_res (s : ℂ) (hre : β < s.re) (him : |s.im| ≤ |ρ.im|) :
      (∑ χ : DirichletCharacter ℂ q₀, (analyticOrderNatAt (entireL χ) s -
          analyticOrderNatAt (entireL (quadTwist χ d)) s : ℂ)) / Nat.totient q₀ / (s * (1 - s)) =
        (n s : ℂ) / Nat.totient q₀ / (s * (1 - s)) := by
    have h0 (χ : DirichletCharacter ℂ q₀) : analyticOrderNatAt (entireL (quadTwist χ d)) s = 0 :=
      (analyticOrderNatAt_entireL_eq_zero_iff _ s).2 (h_twist χ s hre.le him)
    simp [hn, h0]
  have h_sign (x : ℝ) (hx : β < x) :
      0 ≤ ((n x : ℂ) / Nat.totient q₀ / ((x : ℂ) * (1 - x))).re := by
    have hcast : (n x : ℂ) / Nat.totient q₀ / ((x : ℂ) * (1 - x)) =
        (((n x : ℝ) / Nat.totient q₀ / (x * (1 - x)) : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ofReal_re]
    rcases le_or_gt x 1 with h1 | h1
    · have : 0 ≤ x * (1 - x) := mul_nonneg (by linarith) (by linarith)
      positivity
    · have : n x = 0 := Finset.sum_eq_zero fun χ _ ↦
        (analyticOrderNatAt_entireL_eq_zero_iff χ x).2 (entireL_ne_zero χ (by simpa using h1.le))
      simp [this]
  have h_exp : ∀ᶠ v : ℝ in atTop, primeRemainder d q₀ (Real.exp v) ≤ Real.exp ((β - 1) * v) := by
    filter_upwards [Real.tendsto_exp_atTop.eventually (h_bound d hmod)] with v hv
    rwa [← Real.exp_mul, mul_comm] at hv
  have h_zero := h_polar.residue_eq_zero_of_le hβ (fun x hx ↦ by
    rw [h_res x (by simpa using hx) (by simp)]
    exact h_sign x hx) h_exp hρ_re
  rw [h_res ρ hρ_re le_rfl] at h_zero
  -- but `ψ` contributes a positive order
  have h_entire : entireL ψ ρ = 0 := by
    rw [entireL]
    split_ifs with hψ
    · rw [hψ] at hL
      rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hρ_ne]
      exact mul_eq_zero_of_right _ hL
    · exact hL
  have h_ord : analyticOrderNatAt (entireL ψ) ρ ≠ 0 := fun h ↦
    (analyticOrderNatAt_entireL_eq_zero_iff ψ ρ).1 h h_entire
  have h_n : n ρ ≠ 0 := fun h ↦ h_ord (Finset.sum_eq_zero_iff.1 h ψ (Finset.mem_univ ψ))
  have hρ0 : ρ ≠ 0 := fun h ↦ by
    rw [h] at hρ_re
    simp at hρ_re
    linarith
  refine div_ne_zero (div_ne_zero (Nat.cast_ne_zero.2 h_n) ?_)
    (mul_ne_zero hρ0 (sub_ne_zero.2 hρ_ne.symm)) h_zero
  exact Nat.cast_ne_zero.2 (Nat.totient_pos.2 (NeZero.pos q₀)).ne'
