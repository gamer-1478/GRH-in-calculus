import Lib.Analytic.PrimeNumberTheorem.LFunctionGrowth

/-!
# A zero-free region for Dirichlet L-functions

Model: the function `h(σ) = 3 log|L(σ,1)|² + 4 log|L(σ+it,χ)|² + log|L(σ+2it,χ²)|²` of a real
variable. Its derivative is `-2 ∑ Λ(n) n^{-σ} (3 + 4 cos θ_n + cos 2θ_n) ≤ 0` over `n` prime to
`N`, and `h(∞) = 0`, so `h ≥ 0`. The resulting lower bound for `L` right of `re s = 1` is carried
across the line by integrating the derivative bound along a horizontal segment.

The width is `l⁻²⁵` for `|s| ≤ e^l`; how large `l` must be depends on `χ`.
-/

open Complex Real Set Filter Topology Metric ArithmeticFunction
open scoped ComplexConjugate

namespace New

variable {N : ℕ} [NeZero N]

lemma eventually_le_norm_regularL (χ : DirichletCharacter ℂ N) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ s : ℂ, ‖s - 1‖ ≤ r → r ≤ ‖regularL χ s‖ := by
  have h1 : regularL χ 1 ≠ 0 := by
    have := entireL_ne_zero χ (s := 1) (by simp)
    simpa [regularL] using this
  set c : ℝ := ‖regularL χ 1‖ with hc
  have hc0 : 0 < c := norm_pos_iff.2 h1
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1
    (differentiableAt_regularL χ (s := 1) (by simp)).continuousAt (c / 2) (half_pos hc0)
  filter_upwards [Iio_mem_nhds (lt_min hδ (half_pos hc0))] with r (hr : r < min δ (c / 2)) s hs
  obtain ⟨hrδ, hrc⟩ := lt_min_iff.1 hr
  have h := hclose (x := s) (by rw [dist_eq_norm]; exact hs.trans_lt hrδ)
  rw [dist_comm, dist_eq_norm] at h
  have := norm_sub_norm_le (regularL χ 1) (regularL χ s)
  linarith

/-! ### The inequality `3 + 4 cos θ + cos 2θ ≥ 0` -/

/-- The derivative of `σ ↦ log |L(σ + iτ, ψ)|²` is `-2 re ∑ ψ(n) Λ(n) n^{-σ-iτ}`. -/
lemma hasDerivAt_log_normSq_LFunction (ψ : DirichletCharacter ℂ N) (τ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y : ℝ ↦ Real.log (‖ψ.LFunction (y + τ * I)‖ ^ 2))
      (-2 * (LSeries ((ψ ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) (x + τ * I)).re) x := by
  set s : ℂ := x + τ * I with hs_def
  have hs : 1 < s.re := by simpa [hs_def] using hx
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; exact lt_irrefl _ hs
  set D := LSeries ((ψ ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s with hD
  have hne : ψ.LFunction s ≠ 0 := ψ.LFunction_ne_zero_of_one_le_re (.inr hs1) hs.le
  have hquot : deriv ψ.LFunction s = -D * ψ.LFunction s := by
    have h := ψ.LSeries_twist_vonMangoldt_eq hs
    rw [← ψ.deriv_LFunction_eq_deriv_LSeries hs, ← ψ.LFunction_eq_LSeries hs] at h
    rw [hD, h]
    field_simp
  have hL : HasDerivAt ψ.LFunction (-D * ψ.LFunction s) s := by
    rw [← hquot]
    exact (ψ.differentiableAt_LFunction s (.inl hs1)).hasDerivAt
  have hline : HasDerivAt (fun y : ℝ ↦ ψ.LFunction (y + τ * I)) (-D * ψ.LFunction s) x :=
    (hL.comp_add_const (x : ℂ) (τ * I)).comp_ofReal
  have h := (hline.norm_sq).log (pow_ne_zero 2 (norm_ne_zero_iff.2 hne))
  refine h.congr_deriv ?_
  have hinner : inner ℝ (ψ.LFunction s) (-D * ψ.LFunction s) =
      -D.re * ‖ψ.LFunction s‖ ^ 2 := by
    rw [Complex.inner, mul_assoc, Complex.mul_conj, re_mul_ofReal, neg_re,
      Complex.normSq_eq_norm_sq]
  change 2 * inner ℝ (ψ.LFunction s) (-D * ψ.LFunction s) / ‖ψ.LFunction s‖ ^ 2 = -2 * D.re
  rw [hinner]
  have : ‖ψ.LFunction s‖ ≠ 0 := norm_ne_zero_iff.2 hne
  field_simp

/-- Termwise positivity: the three coefficients at `n` are `Λ(n) n^{-x}` times `1`, `w`, `w²`
with `w = χ(n) n^{-it}` on the unit circle (or all vanish). -/
lemma three_four_one_term_nonneg (χ : DirichletCharacter ℂ N) (x t : ℝ) (n : ℕ) :
    0 ≤ 3 * (LSeries.term (((1 : DirichletCharacter ℂ N) ·) *
          (fun n : ℕ ↦ (vonMangoldt n : ℂ))) x n).re +
      4 * (LSeries.term ((χ ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) (x + t * I) n).re +
      (LSeries.term (((χ ^ 2) ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ)))
        (x + (2 * t : ℝ) * I) n).re := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  set a : ℝ := vonMangoldt n / (n : ℝ) ^ x with ha
  have ha0 : 0 ≤ a := div_nonneg vonMangoldt_nonneg (by positivity)
  set u : ℂ := (n : ℂ) ^ ((t : ℂ) * I) with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    simp
  have hx : (n : ℂ) ^ (x : ℂ) = (((n : ℝ) ^ x : ℝ) : ℂ) := by
    rw [ofReal_cpow (Nat.cast_nonneg n), ofReal_natCast]
  have h1 : (n : ℂ) ^ ((x : ℂ) + t * I) = (((n : ℝ) ^ x : ℝ) : ℂ) * u := by
    rw [cpow_add _ _ hnC, hx]
  have h2 : (n : ℂ) ^ ((x : ℂ) + (2 * t : ℝ) * I) = (((n : ℝ) ^ x : ℝ) : ℂ) * u ^ 2 := by
    rw [show (x : ℂ) + (2 * t : ℝ) * I = x + (t * I + t * I) by push_cast; ring,
      cpow_add _ _ hnC, cpow_add _ _ hnC, hx, sq]
  set w : ℂ := χ n * u⁻¹ with hw
  have e0 : LSeries.term (((1 : DirichletCharacter ℂ N) ·) *
      (fun n : ℕ ↦ (vonMangoldt n : ℂ))) x n = a * (1 : DirichletCharacter ℂ N) n := by
    rw [LSeries.term_of_ne_zero hn, hx, ha, Pi.mul_apply]
    push_cast; ring
  have e1 : LSeries.term ((χ ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) (x + t * I) n = a * w := by
    rw [LSeries.term_of_ne_zero hn, h1, ha, hw, Pi.mul_apply]
    push_cast; ring
  have e2 : LSeries.term (((χ ^ 2) ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ)))
      (x + (2 * t : ℝ) * I) n = a * ((χ ^ 2 : DirichletCharacter ℂ N) n * (u⁻¹) ^ 2) := by
    rw [LSeries.term_of_ne_zero hn, h2, ha, Pi.mul_apply, inv_pow]
    push_cast; ring
  rw [e0, e1, e2, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul,
    MulChar.pow_apply' χ two_ne_zero, ← mul_pow, ← hw]
  by_cases h : IsUnit (n : ZMod N)
  · have hw1 : ‖w‖ = 1 := by
      have hχ : ‖χ n‖ = 1 := by
        have := χ.unit_norm_eq_one h.unit
        rwa [h.unit_spec] at this
      rw [hw, norm_mul, norm_inv, hu1, hχ, inv_one, one_mul]
    have hcircle : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw1, one_pow]
    have hsq : (w ^ 2).re = w.re * w.re - w.im * w.im := by rw [sq, mul_re]
    rw [MulChar.one_apply h, one_re, hsq]
    nlinarith [mul_nonneg ha0 (sq_nonneg (w.re + 1))]
  · have hw0 : w = 0 := by rw [hw, χ.map_nonunit h, zero_mul]
    rw [MulChar.map_nonunit _ h, hw0]
    simp

/-- `1 ≤ |L(σ,1)|³ |L(σ+it,χ)|⁴ |L(σ+2it,χ²)|` for `σ > 1`. -/
lemma one_le_norm_LSeries_three_four_one (χ : DirichletCharacter ℂ N) {σ : ℝ} (hσ : 1 < σ)
    (t : ℝ) :
    1 ≤ ‖LSeries ((1 : DirichletCharacter ℂ N) ·) σ‖ ^ 3 * ‖LSeries (χ ·) (σ + t * I)‖ ^ 4 *
      ‖LSeries ((χ ^ 2) ·) (σ + (2 * t : ℝ) * I)‖ := by
  let g (ψ : DirichletCharacter ℂ N) (τ y : ℝ) : ℝ :=
    Real.log (‖ψ.LFunction (y + τ * I)‖ ^ 2)
  let h (y : ℝ) : ℝ := 3 * g 1 0 y + 4 * g χ t y + g (χ ^ 2) (2 * t) y
  let D (ψ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
    LSeries ((ψ ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s
  have hderiv (y : ℝ) (hy : 1 < y) : HasDerivAt h
      (3 * (-2 * (D 1 (y + (0 : ℝ) * I)).re) + 4 * (-2 * (D χ (y + t * I)).re) +
        -2 * (D (χ ^ 2) (y + (2 * t : ℝ) * I)).re) y :=
    (((hasDerivAt_log_normSq_LFunction 1 0 hy).const_mul 3).add
      ((hasDerivAt_log_normSq_LFunction χ t hy).const_mul 4)).add
      (hasDerivAt_log_normSq_LFunction (χ ^ 2) (2 * t) hy)
  have hpos (y : ℝ) (hy : 1 < y) : 0 ≤ 3 * (D 1 y).re + 4 * (D χ (y + t * I)).re +
      (D (χ ^ 2) (y + (2 * t : ℝ) * I)).re := by
    have summ (ψ : DirichletCharacter ℂ N) (s : ℂ) (hs : 1 < s.re) :
        Summable fun n ↦ (LSeries.term ((ψ ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s n).re :=
      (Complex.hasSum_re (ψ.LSeriesSummable_twist_vonMangoldt hs).hasSum).summable
    have s0 := summ 1 (y : ℂ) (by simpa using hy)
    have s1 := summ χ (y + t * I) (by simpa using hy)
    have s2 := summ (χ ^ 2) (y + (2 * t : ℝ) * I) (by simpa using hy)
    have re_D (ψ : DirichletCharacter ℂ N) (s : ℂ) (hs : 1 < s.re) : (D ψ s).re =
        ∑' n, (LSeries.term ((ψ ·) * (fun n : ℕ ↦ (vonMangoldt n : ℂ))) s n).re :=
      Complex.re_tsum (ψ.LSeriesSummable_twist_vonMangoldt hs)
    rw [re_D 1 (y : ℂ) (by simpa using hy), re_D χ (y + t * I) (by simpa using hy),
      re_D (χ ^ 2) (y + (2 * t : ℝ) * I) (by simpa using hy), ← tsum_mul_left, ← tsum_mul_left,
      ← (s0.mul_left 3).tsum_add (s1.mul_left 4),
      ← ((s0.mul_left 3).add (s1.mul_left 4)).tsum_add s2]
    exact tsum_nonneg fun n ↦ three_four_one_term_nonneg χ y t n
  have hanti : AntitoneOn h (Ioi 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 1)
      (fun y hy ↦ (hderiv y hy).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Ioi]
      exact fun y hy ↦ (hderiv y hy).differentiableAt.differentiableWithinAt
    · rw [interior_Ioi]
      intro y hy
      rw [(hderiv y hy).deriv, ofReal_zero, zero_mul, add_zero]
      linarith [hpos y hy]
  have hlim (ψ : DirichletCharacter ℂ N) (τ : ℝ) : Tendsto (g ψ τ) atTop (𝓝 0) := by
    have hL : Tendsto (fun y : ℝ ↦ ψ.LFunction (y + τ * I)) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (g := fun y : ℝ ↦ 1 / (y - 1))
        (Eventually.of_forall fun y ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [eventually_gt_atTop 1] with y hy
        have hs : 1 < ((y : ℂ) + τ * I).re := by simpa using hy
        rw [ψ.LFunction_eq_LSeries hs]
        simpa using norm_LSeries_char_sub_one_le ψ hs
      · exact tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (-1) tendsto_id)
    have := ((hL.norm.pow 2).log (by norm_num))
    simpa only [norm_one, one_pow, Real.log_one] using this
  have hhlim : Tendsto h atTop (𝓝 0) := by
    simpa using (((hlim 1 0).const_mul 3).add ((hlim χ t).const_mul 4)).add (hlim (χ ^ 2) (2 * t))
  have h0 : 0 ≤ h σ := by
    refine le_of_tendsto hhlim ?_
    filter_upwards [eventually_ge_atTop σ] with y hy
    exact hanti hσ (lt_of_lt_of_le hσ hy) hy
  have value (ψ : DirichletCharacter ℂ N) (τ : ℝ) :
      g ψ τ σ = 2 * Real.log ‖LSeries (ψ ·) (σ + τ * I)‖ ∧ 0 < ‖LSeries (ψ ·) (σ + τ * I)‖ := by
    have hs : 1 < ((σ : ℂ) + τ * I).re := by simpa using hσ
    have hs1 : (σ : ℂ) + τ * I ≠ 1 := fun h ↦ by rw [h, one_re] at hs; exact lt_irrefl _ hs
    have hne := ψ.LFunction_ne_zero_of_one_le_re (.inr hs1) hs.le
    constructor
    · simp only [g, Real.log_pow, ψ.LFunction_eq_LSeries hs, Nat.cast_ofNat]
    · rw [← ψ.LFunction_eq_LSeries hs]
      exact norm_pos_iff.2 hne
  obtain ⟨v0, p0⟩ := value 1 0
  obtain ⟨v1, p1⟩ := value χ t
  obtain ⟨v2, p2⟩ := value (χ ^ 2) (2 * t)
  simp only [ofReal_zero, zero_mul, add_zero] at v0 p0
  have v0' : g 1 0 σ = 2 * Real.log ‖LSeries ((1 : DirichletCharacter ℂ N) ·) σ‖ := v0
  refine (Real.log_nonneg_iff (by positivity)).1 ?_
  rw [Real.log_mul (mul_pos (pow_pos p0 3) (pow_pos p1 4)).ne' p2.ne',
    Real.log_mul (pow_pos p0 3).ne' (pow_pos p1 4).ne', Real.log_pow, Real.log_pow]
  simp only [h, v0', v1, v2] at h0
  push_cast
  linarith

/-! ### From `re s > 1` to across the line -/

lemma pow_three_le_mul_norm_regularL_pow (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l) {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1)
    (h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖) (h_re : 1 + η ≤ s.re)
    (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    η ^ 3 ≤ 256 * l ^ 7 * ‖regularL χ s‖ ^ 4 := by
  have hl1 : 1 ≤ l := by linarith
  have hσ : 1 < s.re := by linarith
  set s₂ : ℂ := s.re + (2 * s.im : ℝ) * I with hs₂
  have re₂ : s₂.re = s.re := by simp [hs₂]
  have im₂ : s₂.im = 2 * s.im := by simp [hs₂]
  have norm₂ : ‖s₂‖ ≤ 3 * rexp l := by
    have e : s₂ = s + (s.im : ℂ) * I := by
      apply Complex.ext
      · simp [re₂]
      · simp [im₂, two_mul]
    have h1 : ‖(s.im : ℂ) * I‖ ≤ ‖s‖ := by simpa using abs_im_le_norm s
    have h2 := norm_add_le s ((s.im : ℂ) * I)
    rw [e]; linarith
  have dist₂ : ‖s - 1‖ ≤ ‖s₂ - 1‖ := by
    have h : normSq (s - 1) ≤ normSq (s₂ - 1) := by
      simp only [normSq_apply, sub_re, sub_im, one_re, one_im, re₂, im₂]
      nlinarith [sq_nonneg s.im]
    rw [Complex.norm_def, Complex.norm_def]
    exact Real.sqrt_le_sqrt h
  have prod := one_le_norm_LSeries_three_four_one χ hσ s.im
  rw [re_add_im, ← hs₂] at prod
  have b0 : ‖LSeries ((1 : DirichletCharacter ℂ N) ·) s.re‖ ≤ 2 / η := by
    have h := norm_LSeries_char_le (1 : DirichletCharacter ℂ N) (s := (s.re : ℂ))
      (one_div_pos.2 hη) (by simpa using h_re)
    have h1 : 1 ≤ 1 / η := (le_div_iff₀ hη).2 (by linarith)
    have e : 2 / η = 1 / η + 1 / η := by ring
    linarith
  have b1 : ‖LSeries (χ ·) s‖ ≤ 2 * l * ‖regularL χ s‖ :=
    norm_LSeries_le_mul_norm_regularL χ hσ hl1 fun hχ ↦ h_far (by rw [hχ, one_pow])
  have b2 : ‖LSeries ((χ ^ 2) ·) s₂‖ ≤ 2 * l * l ^ 2 := by
    have h1 : ‖LSeries ((χ ^ 2) ·) s₂‖ ≤ 2 * l * ‖regularL (χ ^ 2) s₂‖ :=
      norm_LSeries_le_mul_norm_regularL (χ ^ 2) (by rwa [re₂]) hl1 fun hχ ↦ (h_far hχ).trans dist₂
    have h2 : ‖regularL (χ ^ 2) s₂‖ ≤ l ^ 2 := by
      refine norm_regularL_le_sq (χ ^ 2) hl hN ?_ norm₂
      have : 0 < 1 / l := by positivity
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h := prod.trans (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) b0 3)
    (pow_le_pow_left₀ (norm_nonneg _) b1 4) (by positivity) (by positivity)) b2 (norm_nonneg _)
    (by positivity))
  have e : (2 / η) ^ 3 * (2 * l * ‖regularL χ s‖) ^ 4 * (2 * l * l ^ 2) =
      256 * l ^ 7 * ‖regularL χ s‖ ^ 4 / η ^ 3 := by
    field_simp
    ring
  rw [e, le_div_iff₀ (pow_pos hη 3), one_mul] at h
  exact h

lemma div_pow_le_norm_regularL (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 + 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ 3 / 2 * rexp l) :
    12 / l ^ 22 ≤ ‖regularL χ s‖ := by
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  by_cases hnear : χ ^ 2 = 1 ∧ ‖s - 1‖ < 1 / l
  · refine le_trans ?_ (h_near hnear.1 s hnear.2.le)
    rw [div_le_div_iff₀ (pow_pos hl0 22) hl0, one_mul]
    have h1 : 12 ≤ l ^ 21 := le_trans (by linarith) (le_self_pow₀ hl1 (by norm_num))
    calc 12 * l ≤ l ^ 21 * l := mul_le_mul_of_nonneg_right h1 hl0.le
      _ = l ^ 22 := by ring
  · have h_far : χ ^ 2 = 1 → 1 / l ≤ ‖s - 1‖ := fun hχ ↦ not_lt.1 fun h ↦ hnear ⟨hχ, h⟩
    have h := pow_three_le_mul_norm_regularL_pow χ hl hN (η := 1 / l ^ 25) (by positivity)
      (div_le_one_of_le₀ (one_le_pow₀ hl1) (by positivity)) h_far h_re h_norm
    by_contra hlt
    rw [not_le] at hlt
    have h4 : ‖regularL χ s‖ ^ 4 ≤ (12 / l ^ 22) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hlt.le 4
    have h5 := h.trans (mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 256 * l ^ 7))
    have e1 : (1 / l ^ 25) ^ 3 = l ^ 6 / l ^ 81 := by field_simp
    have e2 : 256 * l ^ 7 * (12 / l ^ 22) ^ 4 = 5308416 / l ^ 81 := by field_simp; ring
    rw [e1, e2, div_le_div_iff_of_pos_right (pow_pos hl0 81)] at h5
    have h6 : l ≤ l ^ 6 := le_self_pow₀ hl1 (by norm_num)
    linarith

lemma norm_logDeriv_regularL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    regularL χ s ≠ 0 ∧ ‖logDeriv (regularL χ) s‖ ≤ l ^ 25 := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hexp := Real.add_one_le_exp l
  have hinv : 1 / l ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  set η : ℝ := 1 / l ^ 25 with hη
  have hη0 : 0 < η := by positivity
  have hη_small : η ≤ 1 / l / 6 := by
    have h1 : 6 * l ≤ l ^ 25 := by
      have h2 : 6 ≤ l ^ 24 := le_trans (by linarith) (le_self_pow₀ hl1 (by norm_num))
      calc 6 * l ≤ l ^ 24 * l := mul_le_mul_of_nonneg_right h2 hl0.le
        _ = l ^ 25 := by ring
    rw [hη, div_div, mul_comm l]
    exact one_div_le_one_div_of_le (by positivity) h1
  -- the segment from `s` to `s + 2η`
  have point (x : ℝ) (hx : x ∈ Icc 0 (2 * η)) :
      0 < (s + x).re ∧ 1 - 1 / l / 2 ≤ (s + x).re ∧ ‖s + (x : ℂ)‖ ≤ 2 * rexp l := by
    have h1 : (s + x).re = s.re + x := by simp
    have h2 : ‖s + (x : ℂ)‖ ≤ ‖s‖ + x := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_real, Real.norm_of_nonneg hx.1]
    have h3 := hx.1
    have h4 := hx.2
    exact ⟨by linarith, by linarith, by linarith⟩
  have hline (x : ℝ) (hx : x ∈ Icc 0 (2 * η)) : HasDerivWithinAt
      (fun y : ℝ ↦ regularL χ (s + y)) (deriv (regularL χ) (s + x)) (Icc 0 (2 * η)) x :=
    (((differentiableAt_regularL χ (point x hx).1).hasDerivAt.comp_const_add s
      (x : ℂ)).comp_ofReal).hasDerivWithinAt
  have hder (x : ℝ) (hx : x ∈ Icc 0 (2 * η)) : ‖deriv (regularL χ) (s + x)‖ ≤ 2 * l ^ 3 :=
    norm_deriv_regularL_le χ hl hN (point x hx).2.1 (point x hx).2.2
  have hend : 2 * η ∈ Icc 0 (2 * η) := ⟨by positivity, le_rfl⟩
  have hstart : (0 : ℝ) ∈ Icc 0 (2 * η) := ⟨le_rfl, by positivity⟩
  have change : ‖regularL χ (s + (2 * η : ℝ)) - regularL χ s‖ ≤ 4 / l ^ 22 := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' hline
      (fun x hx ↦ hder x (Ico_subset_Icc_self hx)) (2 * η) hend
    rw [ofReal_zero, add_zero, sub_zero] at h
    exact h.trans_eq (by rw [hη]; field_simp; ring)
  have far : 12 / l ^ 22 ≤ ‖regularL χ (s + (2 * η : ℝ))‖ := by
    refine div_pow_le_norm_regularL χ hl hN h_near ?_ ?_
    · rw [add_re, ofReal_re, ← hη]; linarith
    · have h2 : ‖s + ((2 * η : ℝ) : ℂ)‖ ≤ ‖s‖ + 2 * η := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
  have low : 8 / l ^ 22 ≤ ‖regularL χ s‖ := by
    have h := norm_sub_norm_le (regularL χ (s + (2 * η : ℝ))) (regularL χ s)
    have e : 8 / l ^ 22 = 12 / l ^ 22 - 4 / l ^ 22 := by ring
    linarith
  have pos : 0 < ‖regularL χ s‖ := lt_of_lt_of_le (by positivity) low
  refine ⟨norm_pos_iff.1 pos, ?_⟩
  have hd := hder 0 hstart
  rw [ofReal_zero, add_zero] at hd
  rw [logDeriv_apply, norm_div, div_le_iff₀ pos]
  refine hd.trans (le_trans ?_ (mul_le_mul_of_nonneg_left low (by positivity)))
  have e : l ^ 25 * (8 / l ^ 22) = 8 * l ^ 3 := by field_simp
  rw [e]
  nlinarith [pow_pos hl0 3]

lemma norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}
    (hl : 10 ^ 10 ≤ l) (hN : N ≤ rexp l)
    (h_near : χ ^ 2 = 1 → ∀ z : ℂ, ‖z - 1‖ ≤ 1 / l → 1 / l ≤ ‖regularL χ z‖)
    (h_re : 1 - 1 / l ^ 25 ≤ s.re) (h_norm : ‖s‖ ≤ rexp l) :
    entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have hl1 : 1 ≤ l := by linarith
  have big : 2 ≤ l ^ 25 := le_trans (by linarith) (le_self_pow₀ hl1 (by norm_num))
  have hre : 1 / 2 ≤ s.re := by
    have h1 : 1 / l ^ 25 ≤ 1 / 2 := one_div_le_one_div_of_le two_pos big
    linarith
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by linarith)
  obtain ⟨hne, hbound⟩ := norm_logDeriv_regularL_le χ hl hN h_near h_re h_norm
  have hdiff := differentiableAt_regularL χ (s := s) (by linarith)
  by_cases hχ : χ = 1
  · have prod : entireL χ =ᶠ[𝓝 s] fun z ↦ regularL χ z * z := by
      filter_upwards [isOpen_ne.mem_nhds hs0] with z hz
      rw [regularL, ite_eq_left hχ, div_mul_cancel₀ _ hz]
    have hval : entireL χ s = regularL χ s * s := prod.eq_of_nhds
    refine ⟨by rw [hval]; exact mul_ne_zero hne hs0, ?_⟩
    have hlog : logDeriv (entireL χ) s = logDeriv (regularL χ) s + 1 / s := by
      have h1 : logDeriv (entireL χ) s = logDeriv (fun z ↦ regularL χ z * z) s := by
        simp only [logDeriv_apply, prod.deriv_eq, hval]
      rw [h1, logDeriv_mul (g := fun z ↦ z) s hne hs0 hdiff differentiableAt_id, logDeriv_id']
    have h2 : ‖(1 : ℂ) / s‖ ≤ 2 := by
      have : 1 / 2 ≤ ‖s‖ := hre.trans (re_le_norm s)
      rw [norm_div, norm_one, div_le_iff₀ (by linarith)]
      linarith
    rw [hlog]
    linarith [norm_add_le (logDeriv (regularL χ) s) (1 / s)]
  · have e : entireL χ = regularL χ := funext fun z ↦ by rw [regularL, ite_eq_right hχ, div_one]
    rw [e]
    exact ⟨hne, hbound.trans (by linarith)⟩

/-- **Zero-free region** for a fixed character. -/
theorem eventually_norm_logDeriv_entireL_le (χ : DirichletCharacter ℂ N) :
    ∀ᶠ l : ℝ in atTop, ∀ s : ℂ, 1 - 1 / l ^ 25 ≤ s.re → ‖s‖ ≤ rexp l →
      entireL χ s ≠ 0 ∧ ‖logDeriv (entireL χ) s‖ ≤ 2 * l ^ 25 := by
  have small : Tendsto (fun l : ℝ ↦ 1 / l) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero
  filter_upwards [small.eventually (eventually_le_norm_regularL χ), eventually_ge_atTop (10 ^ 10),
    Real.tendsto_exp_atTop.eventually_ge_atTop (N : ℝ)] with l hnear hl hN s hre hnorm
  exact norm_logDeriv_entireL_le χ hl hN (fun _ ↦ hnear) hre hnorm

end New
