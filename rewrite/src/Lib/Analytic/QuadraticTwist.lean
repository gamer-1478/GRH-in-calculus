import Lib.Analytic.DirichletTheta
import Lib.Analytic.EntireLFunction

/-!
# A prime `d` in a class whose quadratic twists have no zero in a box

Model. Twists of a character `ξ` mod `N` by the Legendre symbol `(·/d)` for primes `d ≡ 7 (8)` in a
fixed class; their `L`-functions are Mellin transforms of Gaussian theta series. Averages over the
twist parameter are computed on explicit vectors: for fixed `u`, the vectors
`θ_v = (α_n (-v/n°) w(nu))_n`, `v ≤ T²`, have Gram matrix `G_{n,m} = ∑_v (-v/(nm)°)`, whose entries
are `≤ T²` on the diagonal-like pairs (`(nm)°` a square) and `≪ √(nm) log (nm)` off them
(Pólya–Vinogradov, i.e. a Gauss-sum bound).

1. **Three lines.** For a primitive `χ ≠ 1`, a zero in the box forces
   `J(χ,T) = ∫_{1/T}^∞ (|θ_χ| + |θ_{μχ}|) du/u > T^{2δ}` (`eventually_rpow_lt_thetaTailIntegral`).
2. **Mean square.** `∑_{v ≤ T²} |θ_v(u)|² ≪ T² u^{-2δ}` (`sum_sq_thetaSeries_jacobiSym_le`), by
   expanding through the Gram matrix; Cauchy–Schwarz over `v` and integration in `u` give
   `∑_v J ≪ T^{2+δ}` (`sum_thetaTailIntegral_le`).
3. **Reciprocity.** `(n/d) = (-d/n°)` for `d ≡ 7 (8)`, so the twists are the vectors of step 2.
4. **Counting.** Markov's inequality: at most `T^{2-δ}` primes have a zero; summing over the
   characters `ξ` mod `N` with `T² = N X` gives `O(X^{1-δ/2})` bad primes up to `X`.
5. **Choice.** If all primes of an invertible class were bad, dyadic blocks would make
   `∑ log p / p` converge over the class, against Dirichlet.

Sources: Jutila, *On mean values of Dirichlet polynomials with real characters*, Acta Arith. 27
(1975); Heath-Brown, *A mean value estimate for real character sums*, Acta Arith. 72 (1995);
Hadamard three-lines theorem (Mathlib `Complex.HadamardThreeLines`). Cited from memory.
-/

open ArithmeticFunction DirichletCharacter Complex Moebius Finset Real ZMod vonMangoldt LSeries
  Filter jacobiSym legendreSym MeasureTheory Nat NumberTheorySymbols

noncomputable section

namespace New

variable {N : ℕ} [NeZero N] (j : Fin 2) {δ : ℝ}

/-! ### 1. The theta tail integral, the mollifier and the three-lines bound -/

section ThreeLines

open Set HadamardThreeLines

/-- `J(c,T) = ∫_{1/T}^∞ (|θ_c(u)| + |θ_{μc}(u)|) du/u`: how much cancellation the sequence `c` has. -/
def thetaTailIntegral (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u : ℝ in Ioi T⁻¹, (‖thetaSeries j c u‖ + ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖) / u

/-- The truncated Mellin transform of `θ_{μc}`; for `c = χ` it approximates `Γ_j/L`. -/
def mollifier (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u : ℝ in Ioi T⁻¹, (u : ℂ) ^ (s - 2⁻¹ - 1) • thetaSeries j (fun n : ℕ ↦ c n * μ n) u

variable {j} {c : ℕ → ℂ} {T : ℝ} {z : ℂ}

lemma thetaTailIntegral_eq_add (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    thetaTailIntegral j c T = (∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j c u‖ / u) +
      ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ ↦ c n * μ n) u‖ / u := by
  unfold thetaTailIntegral
  simp_rw [add_div]
  exact integral_add (integrableOn_norm_thetaSeries_div hc (inv_pos.2 hT))
    (integrableOn_norm_thetaSeries_div (norm_mul_moebius_le_one hc) (inv_pos.2 hT))

lemma integral_norm_thetaSeries_div_nonneg {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u :=
  setIntegral_nonneg measurableSet_Ioi fun _ hu ↦ div_nonneg (norm_nonneg _) (hr.trans hu.out.le)

/-- On the line `re z = 1/2` the factor `u^{z-1/2}` has modulus `1`, so the Mellin integral of `θ`
over `u > r` is at most `∫_r^∞ |θ| du/u`. -/
lemma norm_integral_cpow_smul_thetaSeries_le (hz : z.re = 2⁻¹) {r : ℝ} (hr : 0 ≤ r) :
    ‖∫ u : ℝ in Ioi r, (u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤
      ∫ u : ℝ in Ioi r, ‖thetaSeries j c u‖ / u := by
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi ?_)
  intro u (hu : r < u)
  have hu0 : 0 < u := hr.trans_lt hu
  rw [norm_smul, norm_cpow_eq_rpow_re_of_pos hu0]
  simp [hz, Real.rpow_neg_one, div_eq_inv_mul]

/-- On `re z = 2` the integrand of the mollifier is dominated by `3 e^{-u}`. -/
lemma norm_cpow_smul_thetaSeries_le (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hz : z.re = 2) {u : ℝ}
    (hu : 0 < u) : ‖(u : ℂ) ^ (z - 2⁻¹ - 1) • thetaSeries j c u‖ ≤ 3 * rexp (-u) := by
  have h_pow : ‖(u : ℂ) ^ (z - 2⁻¹ - 1)‖ = √u := by
    rw [norm_cpow_eq_rpow_re_of_pos hu, Real.sqrt_eq_rpow]
    congr 1; simp [hz]; norm_num
  rw [norm_smul, h_pow]
  calc √u * ‖thetaSeries j c u‖ ≤ √u * (3 * rexp (-u) / √u) := by
        gcongr; exact norm_thetaSeries_le hc hu
    _ = 3 * rexp (-u) := mul_div_cancel₀ _ (Real.sqrt_pos.2 hu).ne'

/-- Pointwise comparison `‖θ_c(u)‖ / u ≤ 3 T e^{-u}` of the tail of the Gaussian sum. -/
lemma norm_gaussianTheta_le_of_gt (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) {u : ℝ}
    (hu : T⁻¹ < u) : ‖gaussianTheta j c u‖ ≤ 3 * T * rexp (-u) := by
  have hu0 : 0 < u := (inv_pos.2 hT).trans hu
  have h1 : 1 ≤ T * u := by
    have := mul_lt_mul_of_pos_left hu hT
    rwa [mul_inv_cancel₀ hT.ne'] at this |>.le
  calc ‖gaussianTheta j c u‖ ≤ 3 * rexp (-u) / u := (summable_and_norm_gaussianTheta_le hc hu0).2
    _ ≤ 3 * T * rexp (-u) := by
      rw [div_le_iff₀ hu0]
      nlinarith [Real.exp_pos (-u)]

/-- The mollifier is holomorphic on `re z > 0` and bounded on `1/2 ≤ re z ≤ 2`: it is the Mellin
transform of `θ_{μc}` cut at `1/T`, which is `≪ T e^{-u}`. -/
lemma mollifier_differentiableOn_and_bounded (hc : ∀ n : ℕ, ‖c n‖ ≤ 1) (hT : 0 < T) :
    DifferentiableOn ℂ (mollifier j c T) {z : ℂ | 0 < z.re} ∧
    ∃ G : ℝ, ∀ z : ℂ, z.re ∈ Set.Icc 2⁻¹ 2 → ‖mollifier j c T z‖ ≤ G := by
  let f : ℝ → ℂ := (Ioi T⁻¹).indicator (gaussianTheta j fun n : ℕ ↦ c n * μ n)
  have hf (u : ℝ) (hu : 0 < u) : ‖f u‖ ≤ 3 * T * rexp (-u) := by
    by_cases h : u ∈ Ioi T⁻¹
    · simpa [f, h] using norm_gaussianTheta_le_of_gt (norm_mul_moebius_le_one hc) hT h
    · simp only [f, indicator_of_notMem h, norm_zero]; positivity
  have hmeas : Measurable f := measurable_gaussianTheta.indicator measurableSet_Ioi
  have h_eq : mollifier j c T = mellin f := by
    sorry -- `mellin f s = ∫_{Ioi 0} t^{s-1} • 1_{Ioi T⁻¹} (t) gaussianTheta` ; use `cpow_smul_thetaSeries`
  rw [h_eq]
  exact mellin_differentiableOn_and_bounded hf hmeas

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- On `re z = 2`: `|Γ_j(z) L(z,χ) 𝓜(z) - Γ_j(z)²| ≤ 9/T`. Indeed `Γ_j/L - 𝓜` is the integral of
`u^{z-1/2} θ_{μχ}` over `(0, 1/T]` and `|Γ_j L| ≤ 3`. -/
lemma norm_mul_mollifier_sub_le (hT : 0 < T) (hz : z.re = 2) :
    ‖gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z - gaussianMellin j z ^ 2‖ ≤
      9 / T := by
  have hz1 : 1 < z.re := by rw [hz]; norm_num
  have hχ (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have hL : χ.LFunction z ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr (fun h ↦ by simp [h] at hz)) hz1.le
  -- (a) `|Γ_j L| ≤ ∫₀^∞ 3 e^{-u} du = 3`, from Riemann's formula for the series of `χ`
  have h_prod : ‖gaussianMellin j z * χ.LFunction z‖ ≤ 3 := by
    rw [χ.LFunction_eq_LSeries hz1, ← mellin_thetaSeries hχ hz1]
    sorry -- `norm_integral_le_of_norm_le` with `norm_cpow_smul_thetaSeries_le`, `∫ 3e^{-u} = 3`
  -- (b) the head of the Mellin integral of `θ_{μχ}`: `|∫_{(0,1/T]}| ≤ 3/T`
  have h_head : ‖gaussianMellin j z / χ.LFunction z - mollifier j (χ ·) T z‖ ≤ 3 / T := by
    sorry -- `mellin_thetaSeries_moebius`, split `Ioi 0 = Ioc 0 T⁻¹ ∪ Ioi T⁻¹`, bound `3 e^{-u} ≤ 3`
  calc _ = ‖gaussianMellin j z * χ.LFunction z *
        (mollifier j (χ ·) T z - gaussianMellin j z / χ.LFunction z)‖ := by
        congr 1; field_simp; ring
    _ ≤ 3 * (3 / T) := by
        rw [norm_mul, norm_sub_rev]
        exact mul_le_mul h_prod h_head (norm_nonneg _) (by norm_num)
    _ = 9 / T := by ring

/-- On `re z = 1/2` and for primitive `χ ≠ 1` of conductor `q ≤ T²`:
`|Γ_j(z) L(z,χ)| ≤ 2 J(χ,T)`; the functional equation folds `∫₀^∞ |θ_χ| du/u` at `q^{-1/2} ≥ 1/T`. -/
lemma norm_gaussianMellin_mul_LFunction_le (hχ : χ.IsPrimitive) (hχ_ne : χ ≠ 1)
    (h_parity : χ (-1) = (-1) ^ j.val) (hT : 0 < T) (hq : q ≤ T ^ 2) (hz : z.re = 2⁻¹) :
    ‖gaussianMellin j z * χ.LFunction z‖ ≤ 2 * thetaTailIntegral j (χ ·) T := by
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  have h_fix : T⁻¹ ≤ (√q)⁻¹ := inv_anti₀ (by simp [NeZero.pos]) (Real.sqrt_le_iff.2 ⟨hT.le, hq⟩)
  have h1 : ‖gaussianMellin j z * χ.LFunction z‖ ≤ ∫ u : ℝ in Ioi 0, ‖thetaSeries j (χ ·) u‖ / u := by
    rw [← (hasMellin_thetaSeries_char hχ_ne h_parity (by norm_num [hz])).2]
    exact norm_integral_cpow_smul_thetaSeries_le hz le_rfl
  have h2 : ∫ u : ℝ in Ioi (√q)⁻¹, ‖thetaSeries j (χ ·) u‖ / u ≤
      ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (χ ·) u‖ / u :=
    setIntegral_mono_set (integrableOn_norm_thetaSeries_div hχ_le (inv_pos.2 hT))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        div_nonneg (norm_nonneg _) ((inv_pos.2 hT).trans hu).le)
      (Ioi_subset_Ioi h_fix).eventuallyLE
  have h3 : ∫ u : ℝ in Ioi T⁻¹, ‖thetaSeries j (χ ·) u‖ / u ≤ thetaTailIntegral j (χ ·) T := by
    rw [thetaTailIntegral_eq_add hχ_le hT]
    exact le_add_of_nonneg_right (integral_norm_thetaSeries_div_nonneg (inv_pos.2 hT).le)
  rw [integral_norm_thetaSeries_div hχ_ne h_parity hχ] at h1
  linarith

/-- **Interpolation.** A bound `A` on the line `re = 1/2` and `B` on `re = 2` gives, at a point of
real part `σ`, the bound `A^{1-w} B^w` with `w = (σ - 1/2)/(3/2)`; with `A = C T^{4δ}`, `B = C/T` and
`σ ≥ 1/2 + 9δ` this is at most `C T^{-2δ}`. -/
lemma rpow_interp_le {C T δ w : ℝ} (hC : 1 ≤ C) (hT : 1 ≤ T) (hδ : 0 < δ) (hw : 6 * δ ≤ w) :
    (C * T ^ (4 * δ)) ^ (1 - w) * (C * T ^ (-1 : ℝ)) ^ w ≤ C * T ^ (-(2 * δ)) := by
  have hT0 : 0 < T := by linarith
  have hC0 : 0 < C := by linarith
  have hw1 : w ≤ 1 ∨ 1 < w := le_or_gt w 1
  sorry -- `mul_rpow`, exponent `4δ(1-w) - w ≤ -2δ` since `w ≥ 6δ`; and `C^{1-w+w} = C`

/-- **Three lines.** For each parity `j` there is `C` such that: if `χ ≠ 1` is primitive of conductor
`q ≤ T²`, `J(χ,T) ≤ T^{2δ}`, and `s` is a zero of `L(·,χ)` with `1/2 + 9δ ≤ re s ≤ 1`, then
`|Γ_j(s)|² ≤ C T^{-2δ}`. The function `Ψ = Γ_j L 𝓜 - Γ_j²` is `-Γ_j²` at the zero. -/
theorem three_lines_bound_of_LFunction_eq_zero (j : Fin 2) :
    ∃ C : ℝ, ∀ {δ T : ℝ} {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ}, 0 < δ →
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → 0 < T → q ≤ T ^ 2 →
      thetaTailIntegral j (χ ·) T ≤ T ^ (2 * δ) →
      χ.LFunction s = 0 → 1 / 2 + 9 * δ ≤ s.re → s.re ≤ 1 →
      ‖gaussianMellin j s‖ ^ 2 ≤ C * T ^ (-(2 * δ)) := by
  obtain ⟨hΓ_diff, G, hG⟩ := (gaussianMellin_differentiableOn_and_bdd (j := j))
  set C : ℝ := 9 + G ^ 2 + 1
  refine ⟨C, fun {δ T q _ χ s} hδ hχ hχ_ne h_par hT hq hJ h_zero h_re h_re_le ↦ ?_⟩
  have hT1 : 1 ≤ T := (one_le_sq_iff₀ hT.le).1 (hq.trans' (Nat.one_le_cast.2 NeZero.one_le))
  have hχ_le (n : ℕ) : ‖χ n‖ ≤ 1 := χ.norm_le_one n
  let Ψ (z : ℂ) : ℂ := gaussianMellin j z * χ.LFunction z * mollifier j (χ ·) T z -
    gaussianMellin j z ^ 2
  have h_left (z : ℂ) (hz : z.re = 2⁻¹) : ‖Ψ z‖ ≤ C * T ^ (4 * δ) := by
    have h_prod := (norm_gaussianMellin_mul_LFunction_le hχ hχ_ne h_par hT hq hz).trans
      (mul_le_mul_of_nonneg_left hJ (by norm_num : (0 : ℝ) ≤ 2))
    have h𝓜 : ‖mollifier j (χ ·) T z‖ ≤ T ^ (2 * δ) := by
      sorry -- `|𝓜| ≤ J(χ,T)` on `re z = 1/2` (as `norm_integral_cpow_smul_thetaSeries_le` for `μχ`)
    have h_sq : T ^ (2 * δ) * T ^ (2 * δ) = T ^ (4 * δ) := by rw [← rpow_add hT]; ring_nf
    sorry -- `‖Ψ‖ ≤ ‖ΓL‖ ‖𝓜‖ + ‖Γ‖² ≤ 2 T^{4δ} + G²`, and `T^{4δ} ≥ 1`
  have h_right (z : ℂ) (hz : z.re = 2) : ‖Ψ z‖ ≤ C * T ^ (-1 : ℝ) := by
    refine (norm_mul_mollifier_sub_le hT hz).trans ?_
    rw [rpow_neg_one, ← div_eq_mul_inv]
    gcongr; linarith [sq_nonneg G]
  obtain ⟨h𝓜_diff, G₂, hG₂⟩ := mollifier_differentiableOn_and_bounded (j := j) hχ_le hT
  have h_diff : DiffContOnCl ℂ Ψ (verticalStrip 2⁻¹ 2) := by
    sorry -- `Ψ` is holomorphic on `re > 0 ⊇ closure (strip)` (`differentiable_LFunction`)
  have h_bdd : BddAbove (norm ∘ Ψ '' verticalClosedStrip 2⁻¹ 2) := by
    sorry -- `Γ_j L = mellin (gaussianTheta χ)` is bounded on the strip, `𝓜` and `Γ_j` too
  set w : ℝ := (s.re - 2⁻¹) / (2 - 2⁻¹)
  have h_w : 6 * δ ≤ w := (le_div_iff₀ (by norm_num)).2 (by linarith)
  have hs_mem : s ∈ verticalClosedStrip 2⁻¹ 2 := ⟨by linarith, by linarith⟩
  have key := norm_le_interp_of_mem_verticalClosedStrip' (by norm_num : (2⁻¹ : ℝ) < 2) hs_mem
    h_diff h_bdd h_left h_right
  calc ‖gaussianMellin j s‖ ^ 2 = ‖Ψ s‖ := by simp [Ψ, h_zero]
    _ ≤ (C * T ^ (4 * δ)) ^ (1 - w) * (C * T ^ (-1 : ℝ)) ^ w := key
    _ ≤ C * T ^ (-(2 * δ)) := rpow_interp_le (by linarith [sq_nonneg G]) hT1 hδ h_w

/-- **A zero in the box makes `J` large.** For `T` large (in terms of `δ`, `H`), a primitive `χ ≠ 1`
of conductor `≤ T²` and parity `j` with a zero in `re s ≥ 1/2 + 9δ`, `|im s| ≤ H` has
`J(χ,T) > T^{2δ}`: otherwise `|Γ_j(s)|² ≤ C T^{-2δ}` while `|Γ_j|` is bounded below on the box. -/
theorem eventually_rpow_lt_thetaTailIntegral (j : Fin 2) (hδ : 0 < δ) (H : ℝ) :
    ∀ᶠ T : ℝ in atTop, ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {s : ℂ},
      χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1) ^ j.val → q ≤ T ^ 2 →
      1 / 2 + 9 * δ ≤ s.re → |s.im| ≤ H → χ.LFunction s = 0 →
      T ^ (2 * δ) < thetaTailIntegral j (χ ·) T := by
  obtain ⟨C, hC⟩ := three_lines_bound_of_LFunction_eq_zero j
  obtain ⟨c, hc_pos, hc⟩ : ∃ c > 0, ∀ s ∈ Set.Icc 2⁻¹ 1 ×ℂ Set.Icc (-H) H, c ≤ ‖gaussianMellin j s‖ :=
    exists_pos_le_norm_gaussianMellin (isCompact_Icc.reProdIm isCompact_Icc)
      fun s hs ↦ lt_of_lt_of_le (by norm_num) (mem_reProdIm.1 hs).1.1
  have h_lim : Tendsto (fun T : ℝ ↦ C * T ^ (-(2 * δ))) atTop (nhds 0) := by
    simpa using (tendsto_rpow_neg_atTop (by positivity : 0 < 2 * δ)).const_mul C
  filter_upwards [h_lim.eventually_lt_const (pow_pos hc_pos 2), eventually_gt_atTop 0]
    with T h_small hT q _ χ s hχ hχ_ne h_par hq h_re h_im h_zero
  have h_re_le : s.re ≤ 1 :=
    le_of_not_ge fun hs ↦ χ.LFunction_ne_zero_of_one_le_re (.inl hχ_ne) hs h_zero
  by_contra! hJ
  have := hC hδ hχ hχ_ne h_par hT hq hJ h_zero h_re h_re_le
  have hlow : c ^ 2 ≤ ‖gaussianMellin j s‖ ^ 2 :=
    pow_le_pow_left₀ hc_pos.le (hc s ⟨⟨by linarith, h_re_le⟩, abs_le.1 h_im⟩) 2
  linarith

end ThreeLines

/-! ### 2. Jacobi symbols as characters, and their partial sums -/

lemma norm_jacobiSym_le_one (v : ℤ) (m : ℕ) : ‖(J(v | m) : ℂ)‖ ≤ 1 := by
  rcases jacobiSym.trichotomy v m with h | h | h <;> simp [h]

lemma norm_mul_jacobiSym_le_one {α : ℕ → ℂ} (hα : ∀ n : ℕ, ‖α n‖ ≤ 1) (v n : ℕ) :
    ‖α n * J(-v | ordCompl[2] n)‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ (hα n) (norm_nonneg _) (norm_jacobiSym_le_one _ _)

/-- For `b ≠ 0` the symbol `(·/b)` is a Dirichlet character modulo `b`: well defined on `ZMod b`
because `J(a | b)` depends only on `a mod b`, multiplicative in `a`, and zero off the units. -/
def jacobiChar (b : ℕ) [NeZero b] : DirichletCharacter ℂ b where
  toFun a := (J(a.val | b) : ℂ)
  map_one' := by
    sorry -- `(1 : ZMod b).val` is `1` or `0` (`b = 1`); `jacobiSym.one_left`, `mod_left`
  map_mul' x y := by
    sorry -- `jacobiSym.mul_left`, `jacobiSym.mod_left'` with `ZMod.val_mul`
  map_nonunit' x hx := by
    sorry -- `(x.val).gcd b ≠ 1` when `x` is not a unit; `jacobiSym.eq_zero_iff`

lemma jacobiChar_apply {b : ℕ} [NeZero b] (v : ℤ) : jacobiChar b v = J(v | b) := by
  sorry -- `((v : ZMod b).val : ℤ) % b = v % b`, `jacobiSym.mod_left`

/-- If the odd number `m` is not a square, `(·/m)` takes the value `-1` on some integer prime to `m`,
so `jacobiChar m` is non-principal. Choose a prime `p` of odd multiplicity in `m` and, by the Chinese
remainder theorem, `v ≡` a non-residue mod `p`, `v ≡ 1` mod the cofactor. -/
lemma jacobiChar_ne_one {m : ℕ} [NeZero m] (h_odd : Odd m) (h_not_sq : ¬IsSquare m) :
    jacobiChar m ≠ 1 := by
  sorry -- exists prime `p` with `Odd (m.factorization p)` (`Nat.isSquare_iff...`); CRT as in `quadTwist_ne_one`

/-- `∑_{v ≤ X} (-v/m)` is at most `2√m (1 + log m)` for odd non-square `m`: Pólya–Vinogradov for the
non-principal character `(·/m)`, i.e. the Gauss-sum bound `|τ| = √m` for the Fourier vector. -/
lemma norm_sum_jacobiSym_le {m : ℕ} (h_odd : Odd m) (h_not_sq : ¬IsSquare m) (X : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 X, (J(-v | m) : ℂ)‖ ≤ 2 * √m * (1 + Real.log m) := by
  have : NeZero m := ⟨h_odd.pos.ne'⟩
  have h_neg (v : ℕ) : (J(-v | m) : ℂ) = jacobiChar m (-1) * jacobiChar m v := by
    sorry -- `jacobiSym.mul_left` and `jacobiChar_apply`
  rw [Finset.sum_congr rfl fun v _ ↦ h_neg v, ← Finset.mul_sum, norm_mul]
  calc _ ≤ 1 * (2 * √m * (1 + Real.log m)) := by
        gcongr
        · exact (jacobiChar m).norm_le_one _
        · exact polya_vinogradov (jacobiChar_ne_one h_odd h_not_sq) X |>.trans_eq' (by
            simp [jacobiChar_apply])
    _ = _ := one_mul _

/-- If the odd part `n°` of `n ≠ 0` is not a square, then for `δ > 0` the sums of `(-v/n°)` are at
most `2 (1 + 2/δ) n^{1/2 + δ/2}`: `1 + log n ≤ (1 + 2/δ) n^{δ/2}`. -/
lemma norm_sum_jacobiSym_ordCompl_le (hδ : 0 < δ) {n : ℕ} (hn : n ≠ 0)
    (h_not_sq : ¬IsSquare (ordCompl[2] n)) (X : ℕ) :
    ‖∑ v ∈ Finset.Ioc 0 X, (J(-v | ordCompl[2] n) : ℂ)‖ ≤
      2 * (1 + 2 / δ) * (n : ℝ) ^ (1 / 2 + δ / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h_odd : Odd (ordCompl[2] n) := Nat.coprime_two_left.1 (Nat.coprime_ordCompl Nat.prime_two hn)
  have h_log : 1 + Real.log n ≤ (1 + 2 / δ) * (n : ℝ) ^ (δ / 2) := by
    have h1 : 1 ≤ (n : ℝ) ^ (δ / 2) := Real.one_le_rpow (mod_cast hn.bot_lt) (half_pos hδ).le
    have h2 : Real.log n ≤ (n : ℝ) ^ (δ / 2) / (δ / 2) := Real.log_le_rpow_div hn_pos.le (half_pos hδ)
    exact (add_le_add h1 h2).trans_eq (by field_simp)
  refine (norm_sum_jacobiSym_le h_odd h_not_sq X).trans ?_
  have hle : (ordCompl[2] n : ℝ) ≤ n := by exact_mod_cast Nat.ordCompl_le n 2
  calc 2 * √(ordCompl[2] n : ℕ) * (1 + Real.log (ordCompl[2] n : ℕ))
      ≤ 2 * √n * (1 + Real.log n) := by
        have hpos : (0 : ℝ) < (ordCompl[2] n : ℕ) := by exact_mod_cast h_odd.pos
        gcongr
        exact Real.log_le_log hpos hle
    _ ≤ 2 * √n * ((1 + 2 / δ) * (n : ℝ) ^ (δ / 2)) := by gcongr
    _ = _ := by rw [Real.sqrt_eq_rpow, mul_assoc, ← mul_assoc (n ^ _ : ℝ), ← Real.rpow_add hn_pos]; ring_nf

/-! ### 3. The mean square over the twist parameter, through the Gram matrix -/

/-- The weight `w(x) = x^j e^{-πx²}` is `≪_A x^{-A}`: `x^j e^{-πx²} ≤ 3 e^{-2x}`, and `e^{-x} ≤ (A/x)^A`. -/
lemma exists_abs_gaussianMonomial_le_rpow {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), |gaussianMonomial j x| ≤ C * x ^ (-A) := by
  refine ⟨3 * A ^ A, by positivity, fun x hx ↦ ?_⟩
  have h1 := norm_gaussianMonomial_le (j := j) hx.le
  rw [Real.norm_eq_abs] at h1
  have h2 : rexp (-x) ≤ (A / x) ^ A := by
    sorry -- `(x/A)^A ≤ e^x` from `log t ≤ t - 1`: `A log (x/A) ≤ x`
  sorry -- `3 e^{-2x} ≤ 3 e^{-x} ≤ 3 (A/x)^A = 3 A^A x^{-A}`

/-- `u |w(nu)| |w(mu)| ≪_A u^{1-2A} (nm)^{-A}`. -/
lemma exists_mul_abs_gaussianMonomial_mul_le {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ u > (0 : ℝ), ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| ≤
        C * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_gaussianMonomial_le_rpow (j := j) hA
  refine ⟨C ^ 2, by positivity, fun u hu n m ↦ ?_⟩
  have hn : (0 : ℝ) < n * u := by positivity
  have hm : (0 : ℝ) < m * u := by positivity
  calc u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)|
      ≤ u * (C * (n * u) ^ (-A)) * (C * (m * u) ^ (-A)) := by
        gcongr <;> exact hC _ ‹_›
    _ = C ^ 2 * u ^ (1 - 2 * A) * (n * m : ℝ) ^ (-A) := by
        rw [Real.mul_rpow (by positivity) hu.le, Real.mul_rpow (by positivity) hu.le,
          Real.mul_rpow (by positivity) (by positivity), show 1 - 2 * A = 1 + -A + -A by ring,
          Real.rpow_add hu, Real.rpow_add hu, Real.rpow_one]
        ring

/-- Pairs `(n,m)` with `(nm)°` a square. Grouping by the product `k = nm`, which is `l²` or `2l²`,
there are `d(k) ≪_ε k^ε` pairs for each `k`; so for `σ > 1/2` the terms `(nm)^{-σ}` of these pairs
have a summable nonnegative majorant. -/
lemma exists_summable_ge_of_isSquare_ordCompl {σ : ℝ} (hσ : 1 / 2 < σ) :
    ∃ W : ℕ+ × ℕ+ → ℝ, Summable W ∧ (∀ p : ℕ+ × ℕ+, 0 ≤ W p) ∧
      ∀ n m : ℕ+, IsSquare (ordCompl[2] (n * m : ℕ)) → (n * m : ℝ) ^ (-σ) ≤ W (n, m) := by
  sorry -- take `W (n,m) = (nm)^{-σ}` on pairs with `(nm)°` square, else `0`; summable by the
        -- divisor bound `∑_{k = l² or 2 l²} d(k) k^{-σ} ≲ ∑_l l^{2ε - 2σ} < ∞`

/-- **Entry bound of the Gram matrix.** `G(n,m) = ∑_{v ≤ T²} (-v/(nm)°)` satisfies
`|G| ≤ T²` always and `|G| ≤ 2(1+2/δ)(nm)^{1/2+δ/2}` when `(nm)°` is not a square. Combined with the
decay of `w`, `u|w(nu)||w(mu)||G(n,m)| ≤ M(n,m) T² u^{-2δ}` for `u ≥ 1/T` with `M` summable. -/
lemma exists_summable_mul_norm_sum_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M : ℕ+ × ℕ+ → ℝ, Summable M ∧ ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ n m : ℕ+,
      u * |gaussianMonomial j (n * u)| * |gaussianMonomial j (m * u)| *
          ‖∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, (J(-v | ordCompl[2] (n * m : ℕ)) : ℂ)‖ ≤
        M (n, m) * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_mul_abs_gaussianMonomial_mul_le (j := j) (A := 1 / 2 + δ)
    (by positivity)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_mul_abs_gaussianMonomial_mul_le (j := j) (A := 3 / 2 + δ)
    (by positivity)
  obtain ⟨W, hW, hW0, hWge⟩ := exists_summable_ge_of_isSquare_ordCompl (σ := 1 / 2 + δ)
    (by linarith)
  sorry -- cases `(nm)°` square (trivial bound `T²`, `hC₁`, `hWge`) or not (`norm_sum_jacobiSym_ordCompl_le`,
        -- `hC₂`, and `u^{-2} ≤ T²`); `M = C₁ W + C₃ (n m)^{-1-δ/2}`

/-- **Mean value** `∑_{v ≤ T²} |θ_v(u)|² ≪_δ T² u^{-2δ}` for `u ≥ 1/T`, `|α_n| ≤ 1`, where
`θ_v(u) = u^{1/2} ∑ α_n (-v/n°) w(nu)`. Expand `‖θ_v‖² = θ_v conj θ_v` as a double series over the
Gram matrix `G(n,m)`; the pairs are controlled by `exists_summable_mul_norm_sum_jacobiSym_le`. -/
theorem sum_sq_thetaSeries_jacobiSym_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ u ≥ T⁻¹, ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊,
          ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ ^ 2 ≤
        C * (T ^ 2 * u ^ (-2 * δ)) := by
  obtain ⟨M, hM, hM_le⟩ := exists_summable_mul_norm_sum_jacobiSym_le j hδ
  refine ⟨∑' p, M p, fun T hT u hu α hα ↦ ?_⟩
  sorry -- Gram expansion: `∑_v ‖θ_v‖² = ‖∑_{n,m} α_n conj α_m u w(nu) w(mu) G(n,m)‖ ≤ ∑ M(n,m) T² u^{-2δ}`
        -- using `(-v/n°)(-v/m°) = (-v/(nm)°)` (`jacobiSym.mul_right'`, `Nat.ordCompl_mul`)

/-- Cauchy–Schwarz over `v` and integration in `u`: `∑_{v ≤ T²} ∫_{1/T}^∞ |θ_v| du/u ≪ T^{2+δ}`. -/
lemma sum_integral_norm_thetaSeries_div_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊,
          ∫ u : ℝ in Set.Ioi T⁻¹, ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ / u ≤
        C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_sq_thetaSeries_jacobiSym_le j hδ
  refine ⟨√C / δ, fun T hT α hα ↦ ?_⟩
  -- pointwise in `u`: `∑_v |θ_v(u)| ≤ √(#v · ∑_v |θ_v|²) ≤ √C T² u^{-δ}`
  have h_mean (u : ℝ) (hu : T⁻¹ < u) :
      ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊,
        ‖thetaSeries j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) u‖ ≤ √C * T ^ 2 * u ^ (-δ) := by
    sorry -- `sq_sum_le_card_mul_sum_sq`, `Nat.card_Ioc`, `Nat.floor_le`, `hC T hT u hu.le α hα`
  -- integrate against `du/u` over `(1/T, ∞)`: `∫ u^{-δ-1} = T^δ/δ`
  sorry -- `integral_finset_sum`, `setIntegral_mono_on`, `integral_Ioi_rpow_of_lt`

lemma sum_thetaTailIntegral_le (j : Fin 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, ∀ T > (0 : ℝ), ∀ α : ℕ → ℂ, (∀ n : ℕ, ‖α n‖ ≤ 1) →
      ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊,
          thetaTailIntegral j (fun n : ℕ ↦ α n * J(-v | ordCompl[2] n)) T ≤ C * T ^ (2 + δ) := by
  obtain ⟨C, hC⟩ := sum_integral_norm_thetaSeries_div_le j hδ
  refine ⟨C + C, fun T hT α hα ↦ ?_⟩
  -- the `μ`-twisted coefficients are `(α μ) (-v/n°)`, again bounded by `1`
  sorry -- `thetaTailIntegral_eq_add`, `Finset.sum_add_distrib`, `hC` for `α` and for `α * μ`

/-! ### 4. Twists, reciprocity and the count of bad primes -/

/-- For a prime `d ≡ 7 (8)` and `n ≠ 0`: `(n/d) = (-d/n°)`; `(2/d) = 1` and reciprocity with
`(-1/n°)` absorbing the sign. -/
lemma legendreSym_eq_jacobiSym_ordCompl {d : ℕ} [Fact d.Prime] (h8 : d % 8 = 7) {n : ℕ}
    (hn : n ≠ 0) : legendreSym d n = J(-d | ordCompl[2] n) := by
  sorry -- write `n = 2^k m`, `J(2|d) = 1` (`jacobiSym.at_two`), `quadratic_reciprocity'`

/-- The twist of a primitive character mod `M` by `(·/d)`, `d ∤ M` odd prime, is primitive: removing
one factor from the conductor of the product leaves the other factor's conductor. -/
lemma isPrimitive_quadTwist {M d : ℕ} [NeZero M] [Fact d.Prime] {ψ : DirichletCharacter ℂ M}
    (hψ : ψ.IsPrimitive) (h2 : d ≠ 2) (hM : M.Coprime d) : (quadTwist ψ d).IsPrimitive := by
  sorry -- conductors of `ψ` (= M) and of `(·/d)` (= d) are coprime; `conductor_mul_dvd_lcm_conductor`,
        -- `conductor_changeLevel`; `M * d ∣ conductor` by coprimality

/-- `d` is prime and `L(s, ψ (·/d))` vanishes at some point of the box `re s ≥ β`, `|im s| ≤ H`. -/
structure IsPrimeWithTwistZero (ψ : DirichletCharacter ℂ N) (β H : ℝ) (d : ℕ) : Prop where
  [prime : Fact d.Prime]
  exists_zero : ∃ s : ℂ, β ≤ s.re ∧ |s.im| ≤ H ∧ (quadTwist ψ d).LFunction s = 0

open scoped Classical in
/-- **Markov count.** For `ψ` primitive mod `M`, only `O(T^{2-δ})` primes `d ≡ 7 (8)` with `M d ≤ T²`
prime to `M` have `L(·, ψ(·/d))` vanishing in the box: each has `J > T^{2δ}` while `∑ J ≪ T^{2+δ}`. -/
lemma exists_card_zero_quadTwist_le {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {M : ℕ} [NeZero M]
    {ψ : DirichletCharacter ℂ M} (hψ : ψ.IsPrimitive) :
    ∃ C : ℝ, ∀ᶠ T : ℝ in atTop,
      #{d ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
        IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d} ≤ C * T ^ (2 - δ) := by
  -- twisting by `(·/d)` with `d ≡ 3 (4)` flips the parity: pick `j` opposite to that of `ψ`
  have h_parity : ∃ j : Fin 2, ψ (-1) = -(-1) ^ j.val := by
    rcases ψ.even_or_odd with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  obtain ⟨j, hj⟩ := h_parity
  obtain ⟨C, hC⟩ := sum_thetaTailIntegral_le j hδ
  refine ⟨C, ?_⟩
  filter_upwards [eventually_rpow_lt_thetaTailIntegral j hδ H, eventually_gt_atTop 0]
    with T h_lines hT
  -- `F v` is the tail integral of the coefficients `ψ(n) (-v/n°)`
  let F (v : ℕ) : ℝ := thetaTailIntegral j (fun n : ℕ ↦ ψ n * J(-v | ordCompl[2] n)) T
  set S : Finset ℕ := {d ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊ | d % 8 = 7 ∧ M.Coprime d ∧ M * d ≤ T ^ 2 ∧
    IsPrimeWithTwistZero ψ (1 / 2 + 9 * δ) H d}
  have h_large : ∀ d ∈ S, T ^ (2 * δ) < F d := by
    intro d hd
    obtain ⟨-, h8, hM, hd2, h_twist⟩ := mem_filter.1 hd
    haveI := h_twist.prime
    obtain ⟨s, h_re, h_im, h_zero⟩ := h_twist.exists_zero
    have h_par : quadTwist ψ d (-1) = (-1) ^ j.val := by
      sorry -- `quadTwist_apply`, `legendreSym.at_neg_one` (`d ≡ 3 mod 4`), and `hj`
    have h_coeff (n : ℕ+) : quadTwist ψ d n = ψ n * J(-d | ordCompl[2] (n : ℕ)) := by
      simpa [legendreSym_eq_jacobiSym_ordCompl h8 n.ne_zero] using quadTwist_apply ψ d (n : ℕ)
    have := h_lines (isPrimitive_quadTwist hψ (by omega) hM) (quadTwist_ne_one ψ d (by omega) hM)
      h_par (by exact_mod_cast hd2) h_re h_im h_zero
    sorry -- identify `thetaTailIntegral j (quadTwist ψ d ·) T` with `F d` through `h_coeff`
  have hF0 (v : ℕ) : 0 ≤ F v := setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    div_nonneg (by positivity) ((inv_pos.2 hT).trans hu).le
  -- Markov: `#S · T^{2δ} ≤ ∑_{d ∈ S} F d ≤ ∑_{v ≤ T²} F v ≤ C T^{2+δ}`
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hT (2 * δ))
  calc #S * T ^ (2 * δ) ≤ ∑ d ∈ S, F d := by
        simpa using card_nsmul_le_sum S F _ fun d hd ↦ (h_large d hd).le
    _ ≤ ∑ v ∈ Finset.Ioc 0 ⌊T ^ 2⌋₊, F v :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ ↦ hF0 v
    _ ≤ C * T ^ (2 + δ) := hC T hT _ fun n ↦ ψ.norm_le_one n
    _ = C * T ^ (2 - δ) * T ^ (2 * δ) := by
        rw [mul_assoc, ← Real.rpow_add hT]; ring_nf

/-- A prime `d` of the class `a` mod `N` is bad if some `L(s, ξ (·/d))`, `ξ` mod `N`, vanishes in the box. -/
def IsBadPrime (a : ZMod N) (β H : ℝ) (d : ℕ) : Prop :=
  (d : ZMod N) = a ∧ ∃ ξ : DirichletCharacter ℂ N, IsPrimeWithTwistZero ξ β H d

open scoped Classical in
/-- **Bad primes are rare.** With `β = 1/2 + 9δ` and `a` a class all of whose primes are `≡ 7 (8)` and
prime to `N`, the number of bad primes `d ≤ X` is `O(X^{1-δ/2})`: take `T² = N X`, pass from each
`ξ` mod `N` to its primitive character (`L` changes by nonvanishing Euler factors), sum over `ξ`. -/
lemma zero_density_quadTwist {δ : ℝ} (hδ : 0 < δ) (H : ℝ) {a : ZMod N}
    (h_class : ∀ d : ℕ, d.Prime → (d : ZMod N) = a → d % 8 = 7 ∧ N.Coprime d) :
    (fun X : ℕ ↦ (#{d ∈ Finset.Ioc 0 X | IsBadPrime a (1 / 2 + 9 * δ) H d} : ℝ)) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 - δ / 2) := by
  sorry -- as described; `exists_isPrimitive_changeLevel_eq`, `LFunction_changeLevel`,
        -- `prod_euler_factor_ne_zero`, `exists_card_zero_quadTwist_le`, `Finset.card_biUnion_le`

/-! ### 5. Dyadic blocks: a thin set of primes has `∑ log p / p < ∞` -/

/-- If `f ≥ 0` is bounded by `1` and `#{n ≤ X : f n ≠ 0} ≤ C X^θ` with `θ < 1`, then `∑ f(n) log n / n`
converges: over the block `(2^k, 2^{k+1}]` the sum is at most `(k+1) log 2 · C 2^{(k+1)θ} / 2^k`,
which is geometrically small. -/
lemma summable_log_div_of_count_le {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) (hf1 : ∀ n, f n ≤ 1) {θ : ℝ}
    (hθ : θ < 1)
    (hcount : (fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, f n) =O[atTop] fun X : ℕ ↦ (X : ℝ) ^ θ) :
    Summable fun n : ℕ ↦ f n * Real.log n / n := by
  sorry -- dyadic grouping `Nat.Ico (2^k) (2^(k+1))` and comparison with `∑ (k+1) 2^{-k(1-θ)}`

open scoped Classical in
/-- **Choice of the prime.** Let `β > 1/2`, `H` real and `a` an invertible class mod `N` all of whose
primes are `≡ 7 (8)` and prime to `N`. For some prime `d` of the class, no `L(s, ξ (·/d))`, `ξ` mod
`N`, vanishes in `β ≤ re s`, `|im s| ≤ H`; here `entireL (quadTwist ξ d) = L`, as twists are not
principal. If all primes of the class were bad, `summable_log_div_of_count_le` would make
`∑ Λ(p)/p` over the class converge, contradicting Dirichlet. -/
lemma exists_entireL_quadTwist_ne_zero {β : ℝ} (H : ℝ) {a : ZMod N} (hβ : 1 / 2 < β)
    (ha : IsUnit a)
    (h_class : ∀ d : Nat.Primes, ((d : ℕ) : ZMod N) = a → (d : ℕ) % 8 = 7 ∧ N.Coprime d) :
    ∃ d : Nat.Primes, ((d : ℕ) : ZMod N) = a ∧ ∀ (ξ : DirichletCharacter ℂ N) (s : ℂ),
      β ≤ s.re → |s.im| ≤ H → entireL (quadTwist ξ d) s ≠ 0 := by
  -- reduce to `β < 1`: a smaller `β` gives a larger box
  wlog hβ_lt : β < 1 generalizing β with h_lt_one
  · obtain ⟨d, hd, h_ne⟩ := h_lt_one (β := 3 / 4) (by norm_num) (by norm_num)
    exact ⟨d, hd, fun ξ s h_re ↦ h_ne ξ s (by linarith)⟩
  obtain ⟨δ, rfl⟩ : ∃ δ, β = 1 / 2 + 9 * δ := ⟨(β - 1 / 2) / 9, by ring⟩
  have hδ : 0 < δ := by linarith
  by_contra! h_all
  -- every prime of the class is bad
  have h_bad (d : Nat.Primes) (hd : ((d : ℕ) : ZMod N) = a) :
      IsBadPrime a (1 / 2 + 9 * δ) H d := by
    obtain ⟨ξ, s, h_re, h_im, h_zero⟩ := h_all d hd
    obtain ⟨h8, hcop⟩ := h_class d hd
    haveI : Fact (d : ℕ).Prime := ⟨d.2⟩
    have hne : quadTwist ξ d ≠ 1 := quadTwist_ne_one ξ d (by omega) hcop
    rw [entireL, if_neg hne] at h_zero
    exact ⟨hd, ξ, ⟨s, h_re, h_im, h_zero⟩⟩
  let f : ℕ → ℝ := fun n ↦ if n.Prime ∧ (n : ZMod N) = a then 1 else 0
  have h_count : (fun X : ℕ ↦ ∑ n ∈ Finset.Icc 1 X, f n) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ (1 - δ / 2) := by
    refine .trans (.of_norm_le fun X ↦ ?_) (zero_density_quadTwist hδ H fun d hd ↦ h_class ⟨d, hd⟩)
    sorry -- `∑_{n ≤ X} f n = #{primes ≤ X in class} ≤ #{bad primes ≤ X}`
  have h_sum := summable_log_div_of_count_le (f := f) (fun n ↦ by simp only [f]; split_ifs <;> simp)
    (fun n ↦ by simp only [f]; split_ifs <;> simp) (by linarith : 1 - δ / 2 < 1) h_count
  refine vonMangoldt.not_summable_residueClass_prime_div ha (Summable.of_norm_bounded h_sum.norm ?_)
  intro n
  sorry -- on primes `Λ n = log n`, and `residueClass a n ≤ Λ n · 1_{n ≡ a}`; indicator is `f n`

end New

end
