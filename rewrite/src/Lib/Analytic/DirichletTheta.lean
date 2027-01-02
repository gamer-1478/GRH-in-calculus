import Lib.Analytic.PolyaVinogradov
import Lib.General.Analysis.GaussianSummation

/-!
# Theta series of Dirichlet characters, Poisson summation, and `L(s, χ)` as a Mellin transform

Model. For a parity `j ∈ {0, 1}` the weight is the Gaussian monomial `w(z) = z^j e^{-π z²}` and
`θ(u) = u^{1/2} ∑_{n ≥ 1} c(n) w(n u)`.
* `Γ_j(s) = ∫₀^∞ w(z) z^{s-1} dz = Γℝ(s + j)/2` by the substitution `u = z²`;
* term-by-term integration (dominated by `∑ n^{-Re s}`) gives `∫ ∑ c(n) w(nu) u^{s-1} du = Γ_j(s) L(s,c)`
  for `Re s > 1`; analytic continuation to `Re s > 0` when `c = χ ≠ 1` follows from the bound
  `|∑ χ(n) w(nu)| ≤ C e^{-u}` valid for *all* `u > 0`, itself a consequence of Poisson summation
  `u ↦ 1/(qu)` in the residue classes mod `q`;
* for primitive `χ` the Fourier coefficients of `χ` are `χ̄(n) τ(χ)/q`, so `|θ_χ(1/(qt))| = |θ_χ(t)|`
  (Gauss sum `|τ| = √q`, `PolyaVinogradov`); folding `∫ du/u` at the fixed point `q^{-1/2}`.

Sources: Davenport, *Multiplicative Number Theory*, ch. 9; Montgomery–Vaughan, *MNT I*, §10.1 (cited
from memory). Poisson summation for `w` is the one-dimensional case of the Gaussian summation theorem
in `Lib/General/Analysis/GaussianSummation`; the odd weight comes from differentiating in the shift.
-/

noncomputable section

open Complex MeasureTheory Set Real ZMod HurwitzZeta Filter ArithmeticFunction Moebius

namespace New

/-- The weight `w(z) = z ^ j e^(-π z²)` of parity `j ∈ {0, 1}`. -/
def gaussianMonomial (j : Fin 2) (z : ℝ) : ℝ := z ^ j.val * rexp (-π * z ^ 2)

/-- The series `∑_{n ≥ 1} c(n) w(n u)`. -/
def gaussianTheta (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ :=
  ∑' n : ℕ+, c n * gaussianMonomial j (n * u)

/-- The theta series `θ(u) = u ^ (1/2) ∑_{n ≥ 1} c(n) w(n u)`. -/
def thetaSeries (j : Fin 2) (c : ℕ → ℂ) (u : ℝ) : ℂ := √u * gaussianTheta j c u

/-- The Mellin transform `Γ_j(s) = ∫_0^∞ w(z) z ^ s dz / z` of the weight `w`. -/
def gaussianMellin (j : Fin 2) : ℂ → ℂ := mellin (gaussianMonomial j ·)

variable {j : Fin 2} {c : ℕ → ℂ} {q : ℕ} {t : ℝ} {s : ℂ} [NeZero q] {χ : DirichletCharacter ℂ q}

lemma measurable_gaussianTheta : Measurable (gaussianTheta j c) := by
  fun_prop [gaussianTheta, gaussianMonomial]

lemma measurable_thetaSeries : Measurable (thetaSeries j c) :=
  (measurable_ofReal.comp continuous_sqrt.measurable).mul measurable_gaussianTheta

/-! ### Mellin transforms of functions with exponential decay -/

/-- `‖f(t)‖ ≤ D e^{-t}` on `t > 0` ⇒ `∫ t^{s-1} f(t) dt` converges for `Re s > 0` and is
differentiable there (the integrand is dominated by `D t^{σ-1} e^{-t}`, a Gamma integrand). -/
lemma mellinConvergent_and_differentiableAt {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) (hs : 0 < s.re) :
    MellinConvergent f s ∧ DifferentiableAt ℂ (mellin f) s := by
  have hD : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ |D| := fun t ht ↦
    (h_bound t ht).trans (by
      calc D * rexp (-t) ≤ |D| * rexp (-t) := by gcongr; exact le_abs_self D
        _ ≤ |D| * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
        _ = |D| := mul_one _)
  have h_loc : LocallyIntegrableOn f (Ioi 0) := fun x _ ↦
    (volume.finiteAt_nhdsWithin x _).integrableAtFilter
      h_meas.stronglyMeasurable.stronglyMeasurableAtFilter
      ⟨|D|, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ hD t ht⟩
  have h_top : f =O[atTop] fun t ↦ rexp (-1 * t) :=
    .of_bound D ((eventually_gt_atTop 0).mono fun t ht ↦ by simpa using h_bound t ht)
  have h_zero : f =O[nhdsWithin 0 (Ioi 0)] fun t ↦ t ^ (-0 : ℝ) :=
    .of_bound |D| (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using hD t ht)
  exact ⟨mellinConvergent_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs,
    mellin_differentiableAt_of_isBigO_rpow_exp one_pos h_loc h_top h_zero hs⟩

/-- The transform is holomorphic on `Re z > 0` and bounded on the strip `1/2 ≤ Re z ≤ 2`:
`t^{x-1} ≤ t^{-1/2} + t` for `x ∈ [1/2, 2]`, so the integrand is dominated by those at `z = 1/2`, `2`. -/
lemma mellin_differentiableOn_and_bounded {D : ℝ} {f : ℝ → ℂ}
    (h_bound : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ D * rexp (-t)) (h_meas : Measurable f) :
    DifferentiableOn ℂ (mellin f) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖mellin f z‖ ≤ G := by
  obtain ⟨h_half, -⟩ := mellinConvergent_and_differentiableAt (s := 2⁻¹) h_bound h_meas (by simp)
  obtain ⟨h_two, -⟩ := mellinConvergent_and_differentiableAt (s := 2) h_bound h_meas (by simp)
  refine ⟨fun z hz ↦
      (mellinConvergent_and_differentiableAt h_bound h_meas hz).2.differentiableWithinAt, ?_⟩
  refine ⟨∫ t : ℝ in Ioi 0, (‖(t : ℂ) ^ ((2⁻¹ : ℂ) - 1) • f t‖ + ‖(t : ℂ) ^ ((2 : ℂ) - 1) • f t‖),
    fun z hz ↦ norm_integral_le_of_norm_le (h_half.norm.add h_two.norm)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)⟩
  have h_pow : t ^ (z.re - 1) ≤ t ^ ((2⁻¹ : ℝ) - 1) + t ^ ((2 : ℝ) - 1) := by
    obtain h | h := le_total t 1
    · exact le_add_of_le_of_nonneg (rpow_le_rpow_of_exponent_ge ht h (by linarith [hz.1]))
        (Real.rpow_nonneg (le_of_lt ht) _)
    · exact le_add_of_nonneg_of_le (Real.rpow_nonneg (le_of_lt ht) _)
        (rpow_le_rpow_of_exponent_le h (by linarith [hz.2]))
  simpa [norm_cpow_eq_rpow_re_of_pos ht, ← add_mul] using
    mul_le_mul_of_nonneg_right h_pow (norm_nonneg (f t))

/-! ### The weight and the trivial bound for the theta series -/

/-- For `t ≥ 0`: `t^j e^{-π t²} ≤ 3 e^{-2t}` (use `t^j ≤ e^t`, then `π t² - 3t + 1 ≥ 0`). -/
lemma norm_gaussianMonomial_le (ht : 0 ≤ t) : ‖gaussianMonomial j t‖ ≤ 3 * rexp (-t) ^ 2 := by
  have h_pow : t ^ j.val ≤ rexp t := by
    fin_cases j
    · simpa using Real.one_le_exp ht
    · simpa using (Real.add_one_le_exp t).trans' (by linarith)
  have h_quad : t - π * t ^ 2 ≤ 1 - 2 * t := by
    nlinarith [pi_gt_three, sq_nonneg (t - 2⁻¹), sq_nonneg t]
  calc ‖gaussianMonomial j t‖ = t ^ j.val * rexp (-π * t ^ 2) := by
        simp [gaussianMonomial, abs_of_nonneg ht, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ t ^ j.val * rexp (-π * t ^ 2))]
    _ ≤ rexp t * rexp (-π * t ^ 2) := by gcongr
    _ = rexp (t - π * t ^ 2) := by rw [← Real.exp_add]; ring_nf
    _ ≤ rexp (1 - 2 * t) := Real.exp_le_exp.2 h_quad
    _ = rexp 1 * rexp (-t) ^ 2 := by rw [← Real.exp_nat_mul]; rw [← Real.exp_add]; ring_nf
    _ ≤ 3 * rexp (-t) ^ 2 := by gcongr; exact Real.exp_one_lt_three.le

/-- Decay: `|c(n)| ≤ 1`, `t > 0` ⇒ `∑_{n≥1} c(n) w(n t)` converges and is `≤ 3 e^{-t} / t`.
With `E = e^{-t}` the majorant is `∑ 3 E^{2n} = 3E²/(1-E²)`, and `t ≤ sinh t` gives
`t E ≤ 1 - E²`, i.e. `E²/(1-E²) ≤ E/t`. -/
lemma summable_and_norm_gaussianTheta_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (ht : 0 < t) :
    (Summable fun n : ℕ+ ↦ c n * gaussianMonomial j (n * t)) ∧
      ‖gaussianTheta j c t‖ ≤ 3 * rexp (-t) / t := by
  set E : ℝ := rexp (-t) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : E < 1 := by rw [hE]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hr : |E ^ 2| < 1 := by rw [abs_of_nonneg (by positivity)]; nlinarith
  have h0 : HasSum (fun n : ℕ ↦ 3 * (E ^ 2) ^ (n + 1)) (3 * E ^ 2 * (1 - E ^ 2)⁻¹) := by
    convert (hasSum_geometric_of_abs_lt_one hr).mul_left (3 * E ^ 2) using 1
    ext n; ring
  have h_geom : HasSum (fun n : ℕ+ ↦ 3 * (E ^ 2) ^ (n : ℕ)) (3 * E ^ 2 * (1 - E ^ 2)⁻¹) :=
    (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ 3 * (E ^ 2) ^ n)).2 h0
  have h_term (n : ℕ+) : ‖c n * gaussianMonomial j (n * t)‖ ≤ 3 * (E ^ 2) ^ (n : ℕ) := by
    calc _ ≤ 1 * (3 * rexp (-(n * t)) ^ 2) := by
          rw [norm_mul, Complex.norm_real]
          have := norm_gaussianMonomial_le (j := j) (t := n * t) (by positivity)
          gcongr
          · exact hc _
      _ = 3 * (E ^ 2) ^ (n : ℕ) := by
          rw [one_mul, hE, ← pow_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 2
          push_cast
          ring
  -- `t E ≤ 1 - E²` from `t ≤ sinh t = (E⁻¹ - E)/2`
  have h_sinh : t * E ≤ 1 - E ^ 2 := by
    have h1 : t ≤ Real.sinh t := Real.self_le_sinh_iff.2 ht.le
    rw [Real.sinh_eq, ← hE] at h1
    have h2 : Real.exp t = E⁻¹ := by rw [hE, Real.exp_neg, inv_inv]
    rw [h2] at h1
    have : 2 * t * E ≤ 1 - E ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 hE0.le
      field_simp at this ⊢
      nlinarith [this]
    nlinarith [mul_pos ht hE0]
  have h_sum : 3 * E ^ 2 * (1 - E ^ 2)⁻¹ ≤ 3 * E / t := by
    have h_pos : 0 < 1 - E ^ 2 := by nlinarith
    calc 3 * E ^ 2 * (1 - E ^ 2)⁻¹ = 3 * E ^ 2 / (1 - E ^ 2) := by rw [div_eq_mul_inv]
      _ ≤ 3 * E / t := by
        rw [div_le_div_iff₀ h_pos ht]
        nlinarith [mul_pos ht hE0, h_sinh]
  exact ⟨h_geom.summable.of_norm_bounded h_term,
    (tsum_of_norm_bounded h_geom h_term).trans h_sum⟩

lemma norm_thetaSeries (u : ℝ) : ‖thetaSeries j c u‖ = √u * ‖gaussianTheta j c u‖ := by
  rw [thetaSeries, norm_mul, norm_real, norm_of_nonneg (sqrt_nonneg u)]

/-- Trivial bound `|θ(t)| ≤ 3 t^{-1/2} e^{-t}`. -/
lemma norm_thetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (ht : 0 < t) :
    ‖thetaSeries j c t‖ ≤ 3 * rexp (-t) / √t :=
  calc ‖thetaSeries j c t‖ ≤ √t * (3 * rexp (-t) / t) := by
        rw [norm_thetaSeries]; gcongr; exact (summable_and_norm_gaussianTheta_le hc ht).2
    _ = 3 * rexp (-t) / √t := by
        have : √t * √t = t := Real.mul_self_sqrt ht.le
        have hs : 0 < √t := Real.sqrt_pos.2 ht
        field_simp
        nlinarith [this]

lemma integrableOn_norm_thetaSeries_div (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun u : ℝ ↦ ‖thetaSeries j c u‖ / u) (Ioi r) := by
  refine (((integrableOn_exp_neg_Ioi r).const_mul 3).div_const √r |>.div_const r).mono'
    (measurable_thetaSeries.norm.div measurable_id).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : r < u) ↦ ?_)
  have hu0 : 0 < u := hr.trans hu
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 := norm_thetaSeries_le (j := j) hc hu0
  have h2 : 3 * rexp (-u) / √u ≤ 3 * rexp (-u) / √r := by
    gcongr
  calc ‖thetaSeries j c u‖ / u ≤ (3 * rexp (-u) / √r) / u := by gcongr; exact h1.trans h2
    _ ≤ (3 * rexp (-u) / √r) / r := by gcongr

/-! ### Mellin transform of the theta series -/

lemma cpow_smul_thetaSeries (s : ℂ) (ht : 0 < t) :
    (t : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j c t = (t : ℂ) ^ (s - 1) • gaussianTheta j c t := by
  have h_sqrt : (√t : ℂ) = (t : ℂ) ^ (2⁻¹ : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ht.le]; norm_num
  rw [thetaSeries, h_sqrt, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← cpow_add _ _ (ofReal_ne_zero.2 ht.ne')]
  ring_nf

lemma mellin_thetaSeries_sub_half (s : ℂ) :
    mellin (thetaSeries j c) (s - 2⁻¹) = mellin (gaussianTheta j c) s :=
  setIntegral_congr_fun measurableSet_Ioi fun _ ht ↦ cpow_smul_thetaSeries s ht

/-- Substitution `u = t²`: the Mellin transform of `t^k F(t²)` at `s` is half that of `F` at `(s+k)/2`. -/
lemma mellin_pow_mul_comp_sq (F : ℝ → ℂ) (k : ℕ) (s : ℂ) :
    mellin (fun t : ℝ ↦ t ^ k * F (t ^ 2)) s = mellin F ((s + k) / 2) / 2 := by
  -- Change variables `y = t²` directly: `∫ (|2| t) • g (t²) dt = ∫ g` for `g y = y^{(s+k)/2-1} F y`,
  -- and `2 t · (t²)^{(s+k)/2-1} F(t²) = 2 · t^{s-1} · t^k F(t²)`.
  have h := integral_comp_rpow_Ioi (fun y : ℝ ↦ (y : ℂ) ^ ((s + k) / 2 - 1) • F y)
    (p := 2) two_ne_zero
  have h_pt : ∀ t ∈ Ioi (0 : ℝ),
      (|(2 : ℝ)| * t ^ ((2 : ℝ) - 1)) • (((t ^ (2 : ℝ) : ℝ) : ℂ) ^ ((s + k) / 2 - 1) • F (t ^ (2 : ℝ))) =
        2 * ((t : ℂ) ^ (s - 1) • ((t : ℂ) ^ k * F (t ^ 2))) := by
    intro t ht
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht.ne'
    -- `log t` is real, so `(t^2)^a = t^(2a)` holds for complex powers
    have h_im : (Complex.log (t : ℂ) * 2).im = 0 := by
      rw [← ofReal_log ht.le]
      norm_cast
    have h_sq : ((t ^ (2 : ℝ) : ℝ) : ℂ) ^ ((s + k) / 2 - 1) = (t : ℂ) ^ (s + k - 2) := by
      rw [ofReal_cpow ht.le, ofReal_ofNat,
        ← cpow_mul _ (by rw [h_im]; linarith [pi_pos]) (by rw [h_im]; exact pi_pos.le)]
      congr 1
      ring
    have h_arg : t ^ (2 : ℝ) = t ^ 2 := Real.rpow_two t
    have h_lin : |(2 : ℝ)| * t ^ ((2 : ℝ) - 1) = 2 * t := by norm_num
    -- `t · t^(s+k-2) = t^(s-1) · t^k`
    have h_comb : (t : ℂ) * (t : ℂ) ^ (s + k - 2) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ k := by
      rw [← cpow_natCast, ← cpow_add _ _ ht0, show s - 1 + (k : ℂ) = s + k - 2 + 1 by ring,
        cpow_add _ _ ht0, cpow_one]
      ring
    rw [h_sq, h_arg, h_lin, Complex.real_smul, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination (2 * F (t ^ 2)) * h_comb
  rw [setIntegral_congr_fun measurableSet_Ioi h_pt, integral_const_mul] at h
  rw [mellin, mellin, eq_div_iff two_ne_zero]
  simpa [mul_comm] using h

/-- `∫₀^∞ e^{-πu} u^{z-1} du = π^{-z} Γ(z)` (scaling of the Gamma integral). -/
lemma mellin_exp_neg_pi_mul {z : ℂ} (hz : 0 < z.re) :
    mellin (fun u : ℝ ↦ (rexp (-π * u) : ℂ)) z = (π : ℂ) ^ (-z) * Complex.Gamma z := by
  have h := mellin_comp_mul_left (fun u : ℝ ↦ ((rexp (-u) : ℝ) : ℂ)) z pi_pos
  rw [← Complex.GammaIntegral_eq_mellin, ← Complex.Gamma_eq_integral hz] at h
  simpa [neg_mul, smul_eq_mul] using h

/-- `Γ_j(s) = Γℝ(s + j)/2`. -/
lemma gaussianMellin_eq (hs : 0 < s.re) : gaussianMellin j s = Gammaℝ (s + j.val) / 2 := by
  have hre : 0 < (s + j.val).re := by simpa using hs.trans_le (by simp)
  have h_fun : (fun t : ℝ ↦ ((gaussianMonomial j t : ℝ) : ℂ)) =
      fun t : ℝ ↦ (t : ℂ) ^ j.val * (rexp (-π * t ^ 2) : ℂ) := by
    ext t; simp [gaussianMonomial]
  rw [gaussianMellin, h_fun]
  have h := mellin_pow_mul_comp_sq (fun u : ℝ ↦ (rexp (-π * u) : ℂ)) j.val s
  rw [mellin_exp_neg_pi_mul (by simpa using hre.trans_le (by simp) : 0 < ((s + j.val) / 2).re)] at h
  rw [h, Gammaℝ_def]
  congr 2
  rw [neg_div]

/-- Integration term by term (`|c(n)| ≤ 1`, `Re s > 1`): `∫ ∑ c(n) w(nu) u^{s-1} du = Γ_j(s) L(s,c)`.
Each term is `c(n) n^{-s} Γ_j(s)` by `u ↦ nu`; the integrals of the absolute values are `n^{-σ} Γ_j(σ)`-like,
and `∑ n^{-σ} < ∞`. -/
lemma mellin_gaussianTheta (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (gaussianTheta j c) s = gaussianMellin j s * LSeries c s := by
  have hs0 : 0 < s.re := one_pos.trans hs
  -- each term
  have h_term (n : ℕ+) : mellin (fun u : ℝ ↦ (c n : ℂ) * gaussianMonomial j (n * u)) s =
      LSeries.term c s n * gaussianMellin j s := by
    have h1 := mellin_comp_mul_left (fun u : ℝ ↦ (gaussianMonomial j u : ℂ)) s
      (a := ((n : ℕ) : ℝ)) (by positivity)
    have h2 : mellin (fun u : ℝ ↦ (c n : ℂ) * gaussianMonomial j (n * u)) s =
        c n * mellin (fun u : ℝ ↦ (gaussianMonomial j (((n : ℕ) : ℝ) * u) : ℂ)) s := by
      simp only [mellin, smul_eq_mul]
      rw [← integral_const_mul]
      congr 1; ext u; ring
    rw [h2, h1, smul_eq_mul, LSeries.term_of_ne_zero n.ne_zero, gaussianMellin,
      Complex.cpow_neg, div_eq_mul_inv]
    push_cast
    ring
  -- exchange of sum and integral
  -- `∫ u^{s-1} w(u) du` converges: `|w(u)| ≤ 3 e^{-2u} ≤ 3 e^{-u}`
  have h_base : MellinConvergent (fun u : ℝ ↦ (gaussianMonomial j u : ℂ)) s := by
    refine (mellinConvergent_and_differentiableAt (D := 3) (fun t ht ↦ ?_)
      (measurable_ofReal.comp (by unfold gaussianMonomial; fun_prop)) hs0).1
    rw [Function.comp_apply, Complex.norm_real]
    refine (norm_gaussianMonomial_le ht.le).trans ?_
    have h1 : rexp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h0 : 0 ≤ rexp (-t) := (Real.exp_pos _).le
    nlinarith
  -- so does `∫ u^{s-1} c(n) w(n u) du`, by the scaling `u ↦ n u`
  have h_int (n : ℕ+) : Integrable (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) • ((c n : ℂ) * gaussianMonomial j (n * u)))
      (volume.restrict (Ioi 0)) := by
    have h_scaled := ((MellinConvergent.comp_mul_left (f := fun u : ℝ ↦ (gaussianMonomial j u : ℂ))
      (s := s) (by positivity : (0 : ℝ) < ((n : ℕ) : ℝ))).2 h_base).const_smul (c n)
    simpa [MellinConvergent, IntegrableOn, smul_eq_mul] using h_scaled
  have h_sum : Summable fun n : ℕ+ ↦ ∫ u : ℝ in Ioi 0,
      ‖(u : ℂ) ^ (s - 1) • ((c n : ℂ) * gaussianMonomial j (n * u))‖ := by
    -- each term is `‖c n‖ n^{-σ} J` with `J = ∫ v^{σ-1} |w(v)| dv`, by the scaling `v = n u`
    set σ : ℝ := s.re with hσ
    set J : ℝ := ∫ v : ℝ in Ioi 0, v ^ (σ - 1) * |gaussianMonomial j v| with hJ
    have hJ0 : 0 ≤ J := setIntegral_nonneg measurableSet_Ioi fun v hv ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hv) _) (abs_nonneg _)
    have h_eq (n : ℕ+) : ∫ u : ℝ in Ioi 0,
        ‖(u : ℂ) ^ (s - 1) • ((c n : ℂ) * gaussianMonomial j (n * u))‖ =
        ‖c n‖ * (((n : ℕ) : ℝ) ^ (-σ) * J) := by
      have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
      have h1 : ∀ u ∈ Ioi (0 : ℝ),
          ‖(u : ℂ) ^ (s - 1) • ((c n : ℂ) * gaussianMonomial j (n * u))‖ =
          ‖c n‖ * (((n : ℕ) : ℝ) ^ (1 - σ) *
            ((((n : ℕ) : ℝ) * u) ^ (σ - 1) * |gaussianMonomial j (((n : ℕ) : ℝ) * u)|)) := by
        intro u hu
        have hu : (0 : ℝ) < u := hu
        rw [smul_eq_mul, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu,
          Complex.norm_real, Real.norm_eq_abs, Real.mul_rpow hn.le hu.le, Complex.sub_re,
          Complex.one_re, ← hσ]
        have h_cancel : ((n : ℕ) : ℝ) ^ (1 - σ) * ((n : ℕ) : ℝ) ^ (σ - 1) = 1 := by
          rw [← Real.rpow_add hn]; simp
        have hnu : ((n : ℕ+) : ℝ) = ((n : ℕ) : ℝ) := rfl
        rw [hnu]
        linear_combination (-(‖c n‖ * u ^ (σ - 1) *
          |gaussianMonomial j (((n : ℕ) : ℝ) * u)|)) * h_cancel
      rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_const_mul, integral_const_mul,
        integral_comp_mul_left_Ioi (fun v ↦ v ^ (σ - 1) * |gaussianMonomial j v|) 0 hn,
        mul_zero, smul_eq_mul, ← hJ]
      have h_pow : ((n : ℕ) : ℝ) ^ (1 - σ) * (((n : ℕ) : ℝ))⁻¹ = ((n : ℕ) : ℝ) ^ (-σ) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hn]; ring_nf
      rw [← mul_assoc (((n : ℕ) : ℝ) ^ (1 - σ)), h_pow]
    have h_bound (n : ℕ+) : ‖c n‖ * (((n : ℕ) : ℝ) ^ (-σ) * J) ≤ ((n : ℕ) : ℝ) ^ (-σ) * J := by
      have : 0 ≤ ((n : ℕ) : ℝ) ^ (-σ) * J := mul_nonneg (by positivity) hJ0
      calc ‖c n‖ * (((n : ℕ) : ℝ) ^ (-σ) * J) ≤ 1 * (((n : ℕ) : ℝ) ^ (-σ) * J) :=
            mul_le_mul_of_nonneg_right (hc n) this
        _ = _ := one_mul _
    have h_summ : Summable fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-σ) * J := by
      have h := (Real.summable_nat_rpow.mpr (show -σ < -1 by linarith)).mul_right J
      exact h.comp_injective PNat.coe_injective
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) h_summ
    · exact integral_nonneg fun u ↦ norm_nonneg _
    · rw [h_eq n]; exact h_bound n
  have hHS := hasSum_integral_of_summable_integral_norm h_int h_sum
  have h_eq : mellin (gaussianTheta j c) s = ∑' n : ℕ+, LSeries.term c s n * gaussianMellin j s := by
    rw [← tsum_congr h_term]
    unfold mellin gaussianTheta
    beta_reduce
    rw [hHS.tsum_eq]
    -- pull the factor `u^{s-1}` into the series (no summability needed over a field)
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [smul_eq_mul]
    exact tsum_mul_left.symm
  rw [h_eq, tsum_mul_right, mul_comm]
  congr 1
  rw [LSeries, tsum_pnat_eq_tsum_of_eq_zero (LSeries.term_zero c s)]

lemma mellin_thetaSeries (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hs : 1 < s.re) :
    mellin (thetaSeries j c) (s - 2⁻¹) = gaussianMellin j s * LSeries c s := by
  rw [mellin_thetaSeries_sub_half, mellin_gaussianTheta hc hs]

lemma norm_mul_moebius_le_one (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (n : ℕ) : ‖c n * μ n‖ ≤ 1 := by
  have : ‖(μ n : ℂ)‖ ≤ 1 := by simpa using mod_cast abs_moebius_le_one (n := n)
  calc ‖c n * μ n‖ = ‖c n‖ * ‖(μ n : ℂ)‖ := norm_mul _ _
    _ ≤ 1 * 1 := by gcongr <;> first | exact hc n | exact this
    _ = 1 := one_mul 1

/-- `1/L`: the coefficients `χ(n)μ(n)` give `Γ_j(s)/L(s,χ)` for `Re s > 1`. -/
lemma mellin_thetaSeries_moebius (χ : DirichletCharacter ℂ q) (hs : 1 < s.re) :
    mellin (thetaSeries j fun n : ℕ ↦ χ n * μ n) (s - 2⁻¹) =
      gaussianMellin j s / χ.LFunction s := by
  have hL : χ.LFunction s ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr fun h ↦ by simp [h] at hs) hs.le
  rw [mellin_thetaSeries (norm_mul_moebius_le_one fun n ↦ χ.norm_le_one n) hs, eq_div_iff hL,
    χ.LFunction_eq_LSeries hs]
  linear_combination gaussianMellin j s * DirichletCharacter.LSeries.mul_mu_eq_one χ hs

/-! ### Poisson summation -/

omit [NeZero q] in
/-- An even/odd `Φ` vanishing at `0`: the sum over `ℤ` is twice the sum over `n ≥ 1`. -/
lemma two_mul_gaussianTheta (t : ℝ) {Φ : ZMod q → ℂ} {S : ℂ}
    (h_parity : ∀ x : ZMod q, Φ (-x) = (-1) ^ j.val * Φ x) (h_zero : Φ 0 = 0)
    (h_sum : HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) S) :
    2 * gaussianTheta j (fun n : ℕ ↦ Φ n) t = S := by
  set f : ℤ → ℂ := fun n ↦ Φ n * gaussianMonomial j (n * t)
  -- `f (-n) = f n`: the signs `(-1)^j` of `Φ` and of `w` cancel
  have h_neg (n : ℤ) : f (-n) = f n := by
    have hw : gaussianMonomial j (-(n : ℝ) * t) = (-1) ^ j.val * gaussianMonomial j (n * t) := by
      fin_cases j <;> simp [gaussianMonomial]
    simp only [f, Int.cast_neg, h_parity, hw]
    push_cast
    have : ((-1 : ℂ) ^ j.val) * (-1) ^ j.val = 1 := by rw [← mul_pow]; simp
    linear_combination (Φ n * gaussianMonomial j (n * t)) * this
  -- `ℤ = ℕ ⊔ (-ℕ-1)`, and `f(-(n+1)) = f(n+1)`
  have hs := h_sum.summable
  have h1 : Summable fun n : ℕ ↦ f n := hs.comp_injective Nat.cast_injective
  have h2 : Summable fun n : ℕ ↦ f (-(n + 1)) := hs.comp_injective (by
    intro m n h; simpa using h)
  have h_split := tsum_of_nat_of_neg_add_one h1 h2
  have h_shift (n : ℕ) : f (-((n : ℤ) + 1)) = f ((n + 1 : ℕ) : ℤ) := by
    rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, h_neg]
  have h0 : f 0 = 0 := by simp [f, h_zero]
  rw [← h_sum.tsum_eq, h_split, tsum_congr h_shift, h1.tsum_eq_zero_add]
  simp only [gaussianTheta, tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ Φ n * gaussianMonomial j (n * t))]
  simp [f, h0]
  ring

/-- Poisson summation for `w(z) = z^j e^{-πz²}`, the one-dimensional case of the Gaussian summation
theorem of `Lib/General/Analysis/GaussianSummation` with `A = (t²)` and shift `a`; the odd weight
comes from differentiating the even identity in `a` (`New.GaussianSummation.hasSum_odd`): for
`t > 0`, `a ∈ ℝ`, `∑_n e(a n) w(n/t) = i^j t ∑_n w((n + a) t)`. -/
lemma poisson_summation_gaussianMonomial (a : ℝ) (ht : 0 < t) : ∃ S : ℝ,
    HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a) * t)) S ∧
    HasSum (fun n : ℤ ↦ cexp (2 * π * I * a * n) * gaussianMonomial j (n * t⁻¹))
      (I ^ j.val * t * S) := by
  have h_sq : 0 < t ^ 2 := by positivity
  have h_sqrt : √(t ^ 2) = t := Real.sqrt_sq ht.le
  have h_arg (n : ℤ) : -π * (n * t⁻¹) ^ 2 = -π * n ^ 2 / t ^ 2 := by field_simp
  fin_cases j
  · -- even weight: `∑_n e(an) e^{-π n²/t²} = t ∑_n e^{-π t² (n+a)²}`
    obtain ⟨h1, h2⟩ := New.GaussianSummation.hasSum_even h_sq a
    refine ⟨_, h1.congr_fun fun n ↦ ?_, ?_⟩
    · simp only [gaussianMonomial, Fin.val_zero, pow_zero, one_mul]; ring_nf
    · rw [h_sqrt] at h2
      convert h2 using 1
      · funext n
        simp only [gaussianMonomial, Fin.val_zero, pow_zero, one_mul, h_arg]
      · simp
  · -- odd weight: `∑_n e(an) (n/t) e^{-π n²/t²} = i t · t ∑_n (n+a) e^{-π t² (n+a)²}`
    obtain ⟨h1, h2⟩ := New.GaussianSummation.hasSum_odd h_sq a
    set T := ∑' m : ℤ, (m + a) * rexp (-π * t ^ 2 * (m + a) ^ 2)
    refine ⟨t * T, (h1.mul_left t).congr_fun fun n ↦ ?_, ?_⟩
    · simp only [gaussianMonomial, Fin.val_one, pow_one]; ring_nf
    · rw [h_sqrt] at h2
      have h3 := h2.mul_left (t⁻¹ : ℂ)
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      convert h3 using 1
      · funext n
        simp only [gaussianMonomial, Fin.val_one, pow_one, h_arg]
        push_cast
        field_simp
      · push_cast
        field_simp

lemma gaussianMellin_differentiableOn_and_bdd :
    DifferentiableOn ℂ (gaussianMellin j) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Icc 2⁻¹ 2 → ‖gaussianMellin j z‖ ≤ G := by
  have h_bound (t : ℝ) (ht : 0 < t) : ‖(gaussianMonomial j t : ℂ)‖ ≤ 3 * rexp (-t) := by
    calc _ ≤ 3 * rexp (-t) ^ 2 := by simpa using norm_gaussianMonomial_le (j := j) ht.le
      _ ≤ 3 * rexp (-t) := by
        gcongr
        exact pow_le_of_le_one (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith)) two_ne_zero
  exact mellin_differentiableOn_and_bounded h_bound (by fun_prop [gaussianMonomial])

lemma exists_pos_le_norm_gaussianMellin {K : Set ℂ} (hK : IsCompact K)
    (h_re : ∀ s ∈ K, 0 < s.re) : ∃ c > (0 : ℝ), ∀ s ∈ K, c ≤ ‖gaussianMellin j s‖ := by
  refine hK.exists_forall_le'
    (gaussianMellin_differentiableOn_and_bdd.1.continuousOn.mono h_re).norm fun s hs ↦ ?_
  have hre : 0 < (s + j.val).re := by simpa using (h_re s hs).trans_le (by simp)
  simp [gaussianMellin_eq (h_re s hs), Gammaℝ_ne_zero_of_re_pos hre]

/-- Regrouping `ℤ` by residue classes mod `q`: `∑_n Φ(n) w(nt) = ∑_a Φ(a) ∑_m w((m + a/q) q t)`. -/
lemma hasSum_mul_gaussianMonomial_of_classes (Φ : ZMod q → ℂ) {S : ZMod q → ℝ}
    (h_class : ∀ a : ZMod q,
      HasSum (fun m : ℤ ↦ gaussianMonomial j ((m + a.val / q) * (q * t))) (S a)) :
    HasSum (fun n : ℤ ↦ Φ n * gaussianMonomial j (n * t)) (∑ a : ZMod q, Φ a * S a) := by
  have h_range (a : ZMod q) : HasSum
      (fun n : ℤ ↦ if (n : ZMod q) = a then Φ n * gaussianMonomial j (n * t) else 0) (Φ a * S a) := by
    -- the class of `a` is the image of the injection `m ↦ a.val + q m`
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have hg : Function.Injective (fun m : ℤ ↦ (a.val : ℤ) + q * m) := fun m m' h ↦ by
      simpa [NeZero.ne q] using h
    have h_off : ∀ n ∉ Set.range (fun m : ℤ ↦ (a.val : ℤ) + q * m),
        (if (n : ZMod q) = a then Φ n * gaussianMonomial j (n * t) else 0) = 0 := by
      intro n hn
      rw [if_neg]
      intro h
      refine hn ⟨(n - a.val) / q, ?_⟩
      -- `n ≡ a mod q`, so `q` divides `n - a.val` exactly
      have h_dvd : (q : ℤ) ∣ n - a.val := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [h, ZMod.natCast_zmod_val, sub_self]
      dsimp only
      rw [Int.mul_ediv_cancel' h_dvd]
      ring
    rw [← hg.hasSum_iff h_off]
    refine ((Complex.hasSum_ofReal.2 (h_class a)).mul_left (Φ a)).congr_fun fun m ↦ ?_
    -- `a.val + q m` lies in the class of `a`, and `(m + a.val/q)(q t) = (a.val + q m) t`
    have h_cls : ((((a.val : ℤ) + q * m : ℤ)) : ZMod q) = a := by
      push_cast
      rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    have h_arg : ((((a.val : ℤ) + q * m : ℤ)) : ℝ) * t = (m + a.val / q) * (q * t) := by
      push_cast
      field_simp
      ring
    simp only [Function.comp_apply]
    rw [if_pos h_cls, h_cls, h_arg]
  simpa using hasSum_sum fun (a : ZMod q) (_ : a ∈ Finset.univ) ↦ h_range a

/-- Fourier side: `𝓕⁻ Φ(n) = q⁻¹ ∑_a Φ(a) e(an/q)`, so the dual sum is the `Φ(a)/q`-weighted sum
of the dual class sums, and equals `i^j t ∑_a Φ(a) S a`. -/
lemma hasSum_invDFT_mul_gaussianMonomial (Φ : ZMod q → ℂ) {S : ZMod q → ℝ}
    (h_dual : ∀ a : ZMod q,
      HasSum (fun n : ℤ ↦
          cexp (2 * π * I * (a.val / q : ℝ) * n) * gaussianMonomial j (n * (q * t)⁻¹))
        (I ^ j.val * (q * t : ℝ) * S a)) :
    HasSum (fun n : ℤ ↦ 𝓕⁻ Φ n * gaussianMonomial j (n * (q * t)⁻¹))
      (I ^ j.val * t * ∑ a : ZMod q, Φ a * S a) := by
  have hq : (q : ℂ) ≠ 0 := NeZero.ne _
  have h_char (a : ZMod q) (n : ℤ) :
      stdAddChar (a * (n : ZMod q)) = cexp (2 * π * I * (a.val / q : ℝ) * n) := by
    rw [← zsmul_eq_mul', AddChar.map_zsmul_eq_zpow, stdAddChar_apply, toCircle_apply, ← exp_int_mul]
    push_cast; ring_nf
  have h_comb := hasSum_sum fun (a : ZMod q) (_ : a ∈ Finset.univ) ↦ (h_dual a).mul_left (Φ a / q)
  convert h_comb using 1
  · ext n
    simp only [invDFT_apply, h_char, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    push_cast
    field_simp

/-- **Poisson in the classes mod `q`.** `t |∑ χ(n) w(nt)| = |∑ 𝓕⁻χ(n) w(n/(qt))|` for `χ ≠ 1` of
parity `j`; the sums are over `n ≥ 1`. -/
lemma gaussianTheta_poisson_summation (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) :
    t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ =
      ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ := by
  have h_parity (x : ZMod q) : χ (-x) = (-1) ^ j.val * χ x := by
    rw [← hχ_parity, ← map_mul, neg_one_mul]
  have h_poisson (a : ZMod q) : ∃ S : ℝ,
      HasSum (fun n : ℤ ↦ gaussianMonomial j ((n + a.val / q) * (q * t))) S ∧
      HasSum (fun n : ℤ ↦
          cexp (2 * π * I * (a.val / q : ℝ) * n) * gaussianMonomial j (n * (q * t)⁻¹))
        (I ^ j.val * (q * t : ℝ) * S) :=
    poisson_summation_gaussianMonomial (a.val / q) (mul_pos (Nat.cast_pos.2 (NeZero.pos q)) ht)
  choose S h_class h_dual using h_poisson
  have h_parity_dual (n : ZMod q) : 𝓕⁻ χ (-n) = (-1) ^ j.val * 𝓕⁻ χ n := by
    simp_rw [invDFT_apply', ← congrFun (dft_comp_neg χ) (-n), h_parity, dft_const_mul]; ring
  have h_zero_dual : 𝓕⁻ χ 0 = 0 := by simp [invDFT_apply, χ.sum_eq_zero_of_ne_one hχ_ne]
  have h1 : 2 * gaussianTheta j (fun n : ℕ ↦ χ n) t = ∑ a : ZMod q, χ a * S a :=
    two_mul_gaussianTheta t h_parity (χ.map_zero' (hχ_ne ∘ χ.level_one'))
      (hasSum_mul_gaussianMonomial_of_classes χ h_class)
  have h2 : 2 * gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹ =
      I ^ j.val * t * ∑ a : ZMod q, χ a * S a :=
    two_mul_gaussianTheta _ h_parity_dual h_zero_dual (hasSum_invDFT_mul_gaussianMonomial χ h_dual)
  have h3 : gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹ =
      I ^ j.val * t * gaussianTheta j (fun n : ℕ ↦ χ n) t := by
    linear_combination h2 / 2 - I ^ j.val * t / 2 * h1
  rw [h3, norm_mul, norm_mul, norm_pow, norm_I, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg ht.le]

/-- **Functional equation (in absolute value).** For primitive `χ ≠ 1` of conductor `q` and parity
`j`: `|θ_χ(1/(q t))| = |θ_χ(t)|`. Poisson gives `t |g_χ(t)| = |g_{𝓕⁻χ}(1/(qt))|`, and the Fourier
vector of `χ` is `τ(χ) χ̄ / q` with `|τ| = √q`, so `|g_χ(u)| = √q |g_{𝓕⁻χ}(u)|`. -/
theorem norm_thetaSeries_inv (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) (ht : 0 < t) :
    ‖thetaSeries j (fun n : ℕ ↦ χ n) (q * t)⁻¹‖ = ‖thetaSeries j (fun n : ℕ ↦ χ n) t‖ := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq
  have hst : 0 < √t := Real.sqrt_pos.2 ht
  -- the Fourier vector is a unimodular multiple of `n ↦ conj χ(n)` scaled by `√q⁻¹`
  have h_dual (u : ℝ) : ‖gaussianTheta j (fun n : ℕ ↦ χ n) u‖ =
      √q * ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u‖ := by
    have h_coeff (n : ZMod q) : 𝓕⁻ χ n = (q : ℂ)⁻¹ * gaussSum χ stdAddChar * star (χ n) := by
      rw [invDFT_apply', hχ.fourierTransform_eq_inv_mul_gaussSum, neg_neg, smul_eq_mul,
        χ.star_apply', mul_comm (χ⁻¹ n), mul_assoc]
    have h_theta : gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) u =
        (q : ℂ)⁻¹ * gaussSum χ stdAddChar * star (gaussianTheta j (fun n : ℕ ↦ χ n) u) := by
      simp [gaussianTheta, tsum_star, h_coeff, mul_assoc, ← tsum_mul_left]
    rw [h_theta, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_gaussSum_of_isPrimitive hχ,
      norm_star]
    have : √(q : ℝ) * √q = q := Real.mul_self_sqrt hq.le
    field_simp
    nlinarith [this, Real.sq_sqrt hq.le, norm_nonneg (gaussianTheta j (fun n : ℕ ↦ χ n) u)]
  have hA : ‖gaussianTheta j (fun n : ℕ ↦ χ n) (q * t)⁻¹‖ =
      √q * (t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖) := by
    rw [h_dual, gaussianTheta_poisson_summation hχ_ne hχ_parity ht]
  have h_scale : √((q * t : ℝ)⁻¹) * (√q * t) = √t := by
    rw [Real.sqrt_inv, Real.sqrt_mul hq.le]
    have := Real.mul_self_sqrt ht.le
    field_simp
    nlinarith [this]
  rw [norm_thetaSeries, norm_thetaSeries, hA, ← h_scale]
  ring

/-- For `χ ≠ 1` of parity `j`: `|∑_{n≥1} χ(n) w(nt)| ≤ 3 q e e^{-t}` for **all** `t > 0` (trivial bound
for `t ≥ 1`; for `t ≤ 1` pass to the Fourier coefficients, of modulus `≤ 1`, at `1/(qt)`). -/
lemma norm_gaussianTheta_char_le (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (ht : 0 < t) : ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * q * rexp 1 * rexp (-t) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n := q)
  obtain h | h := le_total 1 t
  · calc ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖ ≤ 3 * rexp (-t) / t :=
        (summable_and_norm_gaussianTheta_le (fun n ↦ χ.norm_le_one n) ht).2
      _ ≤ 3 * rexp (-t) := div_le_self (by positivity) h
      _ ≤ 3 * q * rexp 1 * rexp (-t) := by
        have : (1 : ℝ) ≤ q * rexp 1 := by nlinarith [Real.add_one_le_exp (1 : ℝ)]
        nlinarith [Real.exp_pos (-t)]
  · have h_dft (n : ℕ) : ‖𝓕⁻ χ n‖ ≤ 1 := by
      have hq0 : (q : ℝ) ≠ 0 := NeZero.ne _
      have h_sum : ‖∑ a : ZMod q, χ a * stdAddChar (a * (n : ZMod q))‖ ≤ q := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ a : ZMod q, ‖χ a * stdAddChar (a * (n : ZMod q))‖ ≤ ∑ _a : ZMod q, (1 : ℝ) :=
              Finset.sum_le_sum fun a _ ↦ by simpa [AddChar.norm_apply] using χ.norm_le_one a
          _ = q := by simp
      have key : ‖(q : ℂ)⁻¹ • ∑ a : ZMod q, χ a * stdAddChar (a * (n : ZMod q))‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Complex.norm_natCast]
        calc (q : ℝ)⁻¹ * ‖∑ a : ZMod q, χ a * stdAddChar (a * (n : ZMod q))‖ ≤ (q : ℝ)⁻¹ * q := by gcongr
          _ = 1 := inv_mul_cancel₀ hq0
      simpa [invDFT_apply, ZMod.card, mul_comm] using key
    have h_pos : 0 < (q * t)⁻¹ := inv_pos.2 (mul_pos (by positivity) ht)
    refine le_of_mul_le_mul_left ?_ ht
    calc t * ‖gaussianTheta j (fun n : ℕ ↦ χ n) t‖
        = ‖gaussianTheta j (fun n : ℕ ↦ 𝓕⁻ χ n) (q * t)⁻¹‖ :=
          gaussianTheta_poisson_summation hχ_ne hχ_parity ht
      _ ≤ 3 * rexp (-(q * t)⁻¹) / (q * t)⁻¹ := (summable_and_norm_gaussianTheta_le h_dft h_pos).2
      _ ≤ 3 * rexp (1 - t) / (q * t)⁻¹ := by
          gcongr
          have : (q * t)⁻¹ ≥ 0 := h_pos.le
          have h1 : (q * t)⁻¹ ≥ t - 1 := by linarith
          linarith
      _ = t * (3 * q * rexp 1 * rexp (-t)) := by simp [sub_eq_add_neg, Real.exp_add, field]

/-- `Γ_j(s) L(s, χ) = ∫₀^∞ ∑ χ(n) w(nu) u^{s-1} du` for `Re s > 0`: the difference of the two sides is
holomorphic on `re > 0` and vanishes near `2` (where the series converges), hence is `0`. -/
lemma mellin_gaussianTheta_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    mellin (gaussianTheta j fun n : ℕ ↦ χ n) s = gaussianMellin j s * χ.LFunction s := by
  let h (z : ℂ) : ℂ := mellin (gaussianTheta j fun n : ℕ ↦ χ n) z - gaussianMellin j z * χ.LFunction z
  have hf : DifferentiableOn ℂ (mellin (gaussianTheta j fun n : ℕ ↦ χ n)) {z : ℂ | 0 < z.re} :=
    (mellin_differentiableOn_and_bounded
      (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity) measurable_gaussianTheta).1
  have hg : DifferentiableOn ℂ (fun z ↦ gaussianMellin j z * χ.LFunction z) {z : ℂ | 0 < z.re} :=
    gaussianMellin_differentiableOn_and_bdd.1.mul (by fun_prop)
  have hh : AnalyticOnNhd ℂ h {z : ℂ | 0 < z.re} :=
    (hf.sub hg).analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  have h_near : h =ᶠ[nhds 2] 0 := .mono ((isOpen_re_gt 1).mem_nhds (by simp)) fun z hz ↦ by
    simp [h, mellin_gaussianTheta (fun n ↦ χ.norm_le_one n) hz, χ.LFunction_eq_LSeries hz]
  have := hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_gt 0).isPreconnected (show (2 : ℂ) ∈ {z : ℂ | 0 < z.re} by simp) h_near hs
  exact sub_eq_zero.1 this

/-- **Riemann's formula** `∫₀^∞ θ_χ(u) u^{s-1/2} du/u = Γ_j(s) L(s,χ)` with absolute convergence. -/
theorem hasMellin_thetaSeries_char (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hs : 0 < s.re) :
    HasMellin (thetaSeries j fun n : ℕ ↦ χ n) (s - 2⁻¹)
      (gaussianMellin j s * χ.LFunction s) := by
  refine ⟨?_, by rw [mellin_thetaSeries_sub_half, mellin_gaussianTheta_char hχ_ne hχ_parity hs]⟩
  -- the integrand differs from that of `gaussianTheta` by `cpow_smul_thetaSeries`, pointwise on `t > 0`
  have h_conv := (mellinConvergent_and_differentiableAt
    (fun _ ↦ norm_gaussianTheta_char_le hχ_ne hχ_parity) measurable_gaussianTheta hs).1
  exact (integrableOn_congr_fun (fun t ht ↦ (cpow_smul_thetaSeries s ht).symm)
    measurableSet_Ioi).1 h_conv

/-! ### Folding at the fixed point of `u ↦ 1/(qu)` -/

/-- The inversion `u ↦ (b u)⁻¹` with fixed point `r` maps `(r, ∞)` onto `(0, r)`. -/
lemma image_inv_const_mul_Ioi {b r : ℝ} (hb : 0 < b) (hr : 0 < r) (h_fix : (b * r)⁻¹ = r) :
    (fun u : ℝ ↦ (b * u)⁻¹) '' Ioi r = Ioo 0 r := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu0 : 0 < u := hr.trans hu
    exact ⟨inv_pos.2 (by positivity), by
      calc (b * u)⁻¹ < (b * r)⁻¹ := inv_strictAnti₀ (by positivity) (by gcongr; exact hu)
        _ = r := h_fix⟩
  · rintro ⟨hv0, hvr⟩
    refine ⟨(b * v)⁻¹, ?_, by field_simp⟩
    calc r = (b * r)⁻¹ := h_fix.symm
      _ < (b * v)⁻¹ := inv_strictAnti₀ (by positivity) (by gcongr)

/-- `∫₀^∞ |θ_χ| du/u = 2 ∫_{q^{-1/2}}^∞ |θ_χ| du/u` for primitive `χ ≠ 1`. The substitution
`u ↦ 1/(qu)` carries `(q^{-1/2}, ∞)` onto `(0, q^{-1/2})` and preserves `|θ_χ| du/u`. -/
lemma integral_norm_thetaSeries_div (hχ_ne : χ ≠ 1) (hχ_parity : χ (-1) = (-1) ^ j.val)
    (hχ : χ.IsPrimitive) :
    ∫ u : ℝ in Ioi 0, ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u =
      2 * ∫ u : ℝ in Ioi (√q)⁻¹, ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u := by
  set f : ℝ → ℝ := fun u ↦ ‖thetaSeries j (fun n : ℕ ↦ χ n) u‖ / u
  set r : ℝ := (√q)⁻¹
  have hq : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have hr : 0 < r := by positivity
  have h_fix : (q * r)⁻¹ = r := by rw [← div_eq_mul_inv, div_sqrt]
  have h_int : IntegrableOn f (Ioi 0) := by
    refine (hasMellin_thetaSeries_char hχ_ne hχ_parity (s := 2⁻¹) (by simp)).1.norm.congr
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    simp [f, cpow_neg_one, abs_of_pos hu, div_eq_inv_mul]
  have h_deriv (u : ℝ) (hu : u ∈ Ioi r) :
      HasDerivWithinAt (fun u : ℝ ↦ (q * u)⁻¹) (-q / (q * u) ^ 2) (Ioi r) u :=
    (hasDerivAt_const_mul _).hasDerivWithinAt.fun_inv (mul_pos hq (hr.trans hu)).ne'
  have h_inj : InjOn (fun u : ℝ ↦ (q * u)⁻¹) (Ioi r) := fun u _ v _ h ↦ by simp_all [hq.ne']
  -- `|d/du (qu)⁻¹| f((qu)⁻¹) = f u`: the weight `du/u` and `|θ_χ|` are both invariant
  have h_invariant (u : ℝ) (hu : u ∈ Ioi r) : |-q / (q * u) ^ 2| • f (q * u)⁻¹ = f u := by
    have hu0 : 0 < u := hr.trans hu
    simp only [f, norm_thetaSeries_inv hχ_ne hχ_parity hχ hu0, neg_div, abs_neg, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field
  -- substitute on `(r, ∞)`: the integral over `(0, r)` equals that over `(r, ∞)`
  have h_fold : ∫ u : ℝ in Ioo 0 r, f u = ∫ u : ℝ in Ioi r, f u := by
    rw [← image_inv_const_mul_Ioi hq hr h_fix,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi h_deriv h_inj,
      setIntegral_congr_fun measurableSet_Ioi h_invariant]
  calc ∫ u : ℝ in Ioi 0, f u = (∫ u : ℝ in Ioc 0 r, f u) + ∫ u : ℝ in Ioi r, f u := by
        rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (h_int.mono_set Ioc_subset_Ioi_self) (h_int.mono_set (Ioi_subset_Ioi hr.le)),
          Ioc_union_Ioi_eq_Ioi hr.le]
    _ = 2 * ∫ u : ℝ in Ioi r, f u := by rw [integral_Ioc_eq_integral_Ioo, h_fold, two_mul]

end New

end
