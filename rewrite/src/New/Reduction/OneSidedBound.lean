import New.Reduction.Data.Existence
import New.Reduction.MainInequality
import New.Reduction.PrimeSums
import New.Reduction.Zeros.Criterion
import New.Reduction.Zeros.PrimeNumberTheorem
import Statements

/-!
# The one-sided bound, and the theorem in half-plane form (calculus version)

For admissible data at an integer `x`, the main inequality and the prime number theorem at a much
larger cut-off `x₁` give the bound `R_{q₀}(x) ≤ x ^ (-1/2 + ε)` for large `x`; the one-sided
criterion turns it into the non-vanishing of all Dirichlet `L`-functions in `re s > 1/2`.

Notions from other files:
* `Parameters`: a multiple `q₀ = P.q₀` of `18480` and a prime `d = P.d ≡ q₀ / 2 - 1` modulo `q₀`.
* `primeRemainder d q x`: the remainder `R_q(x) = ∑_{n ≤ x} λ(n) (1/n - 1/x) - log x / φ(q) - c_q`.
  Here `λ(n) = Λ(n) (1 - chiK d n)` for `n ≡ 1` modulo `q` and `0` otherwise, with `chiK d` the
  Legendre symbol modulo `d`; for odd `d` prime to `q`, `c_q` is the constant with `R_q(x) → 0`.
* `Data P`: admissible data, among them the scales `x`, `x₁`, `b`, `a = x b`, the number of lifts
  `m` and two finite sets of places of a number field, `Φ_a = D.aPlaces` and `Φ_b = D.bPlaces`.
-/

open DirichletCharacter Filter Finset Real ZMod MeasureTheory intervalIntegral

namespace New

/-! ### Real-variable lemmas -/

/-- Bounded integrand over a short interval: `|∫_a^b f| ≤ C (b - a)`. -/
lemma abs_integral_le_of_bound {f : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (h : ∀ t ∈ Set.Icc a b, |f t| ≤ C) : |∫ t in a..b, f t| ≤ C * (b - a) := by
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (fun t ht ↦ by simpa [Set.uIoc_of_le hab] using h t ⟨ht.1.le, ht.2⟩)

/-- Monotone comparison of powers at `x ≥ 1`. -/
lemma rpow_comparison {x s t : ℝ} (hx : 1 ≤ x) (hst : s ≤ t) : x ^ s ≤ x ^ t :=
  rpow_le_rpow_of_exponent_le hx hst

/-- A constant is eventually dominated by any positive power (growth-rate comparison). -/
lemma eventually_const_le_rpow {δ : ℝ} (hδ : 0 < δ) (C : ℝ) : ∀ᶠ y : ℝ in atTop, C ≤ y ^ δ :=
  (tendsto_rpow_atTop hδ).eventually_ge_atTop C

/-- `R_q(y) - R_q(⌊y⌋) ≤ 26 / y` for `y ≥ 2`: the floor step is the integral of `E(t)/t²`
over `[⌊y⌋, y]`, where `|E(t)/t²| ≤ 13/⌊y⌋` and `y - ⌊y⌋ < 1`. -/
lemma remainder_floor_step {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q] {y : ℝ} (hy : 2 ≤ y) :
    primeRemainder d q y - primeRemainder d q ⌊y⌋₊ ≤ 26 / y := by
  have hle : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le (zero_le_two.trans hy)
  have hlt : y < ⌊y⌋₊ + 1 := Nat.lt_floor_add_one y
  have hone : (1 : ℝ) ≤ ⌊y⌋₊ := by linarith
  have h13 := abs_primeRemainder_sub_le (d := d) (q := q) hone hle
  have hhalf : y / 2 ≤ ⌊y⌋₊ := by linarith
  have hy0 : 0 < y := by linarith
  calc primeRemainder d q y - primeRemainder d q ⌊y⌋₊ ≤ 13 * ((y - ⌊y⌋₊) / ⌊y⌋₊) :=
        (le_abs_self _).trans h13
    _ ≤ 13 * (1 / (y / 2)) := by
        gcongr
        · linarith
        · linarith
    _ = 26 / y := by field_simp; ring

/-- For `y ≥ 2`, `-1 ≤ t ≤ 0`: `⌊y⌋ᵗ ≤ 2 yᵗ`, from `y/2 ≤ ⌊y⌋ ≤ y`. -/
lemma natFloor_rpow_le_two_mul_rpow {y t : ℝ} (hy : 2 ≤ y) (ht_ge : -1 ≤ t) (ht_le : t ≤ 0) :
    (⌊y⌋₊ : ℝ) ^ t ≤ 2 * y ^ t := by
  have hy0 : 0 < y := by linarith
  have hhalf : y / 2 ≤ ⌊y⌋₊ := by linarith [Nat.lt_floor_add_one y]
  have h1 : (⌊y⌋₊ : ℝ) ^ t ≤ (y / 2) ^ t := rpow_le_rpow_of_nonpos (half_pos hy0) hhalf ht_le
  have h2 : (y / 2) ^ t = y ^ t * (2 ^ t)⁻¹ := by
    rw [div_rpow hy0.le zero_le_two, div_eq_mul_inv]
  have h3 : (2 ^ t)⁻¹ ≤ 2 := by
    rw [← rpow_neg zero_le_two]
    calc (2 : ℝ) ^ (-t) ≤ 2 ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := rpow_one 2
  calc (⌊y⌋₊ : ℝ) ^ t ≤ y ^ t * (2 ^ t)⁻¹ := h2 ▸ h1
    _ ≤ y ^ t * 2 := by gcongr; positivity
    _ = 2 * y ^ t := mul_comm _ _

/-- The congruence `d ≡ q₀/2 - 1 (mod q₀)` (`q₀ = 2h`) says `d + 1 = 2hk + h`; hence
`q₀ ∣ 2(d+1)` and `q₀ ∤ d+1`. -/
lemma dvd_two_mul_succ_and_not_dvd_succ {q₀ d : ℕ} (hq₀_pos : 0 < q₀) (hq₀_even : 2 ∣ q₀)
    (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1 := by
  obtain ⟨h, rfl⟩ := hq₀_even
  have hh : 0 < h := by omega
  have hmod : d % (2 * h) = h - 1 := by
    have h' : (2 * h / 2 - 1) % (2 * h) = h - 1 := by
      have e : 2 * h / 2 - 1 = h - 1 := by omega
      rw [e]; exact Nat.mod_eq_of_lt (by omega)
    have e := hd
    unfold Nat.ModEq at e
    rw [e, h']
  have hdiv := Nat.div_add_mod d (2 * h)
  set k := d / (2 * h)
  have hd1 : d + 1 = 2 * h * k + h := by omega
  refine ⟨⟨2 * k + 1, by rw [hd1]; ring⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  -- `2 h c = 2 h k + h` forces `h ≡ 0 (mod 2h)`, impossible for `0 < h < 2h`
  have : 2 * h ∣ h := by
    have : 2 * h ∣ 2 * h * k + h := ⟨c, by rw [← hd1, hc]⟩
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).1 this
  exact absurd (Nat.le_of_dvd hh this) (by omega)

/-! ### The one-sided bound at integers and at reals -/

/-- Admissible data with remainder inequality: `R_{q₀}(x) ≤ φ(q₀) log⁶ b / m + |R_{q₀}(x₁)| +
log b |R₁(x₁)|`, from the main inequality divided by `m a #Φ_b` and `f = φ(q₀)#Φ_a`,
`#Φ_a ≤ #Φ_b log b`. -/
lemma Data.primeRemainder_le {P : Parameters} (D : Data P) :
    primeRemainder P.d P.q₀ D.x ≤ P.q₀.totient * D.logB ^ 6 / D.m +
      |primeRemainder P.d P.q₀ D.x₁| + D.logB * |primeRemainder P.d 1 D.x₁| := by
  have hm : (0 : ℝ) < D.m := D.m_pos
  have hlogB : 0 < D.logB := D.logB_pos
  have hapos : (0 : ℝ) < #D.aPlaces := D.card_aPlaces_pos
  have hcard : (#D.aPlaces : ℝ) ≤ #D.bPlaces * D.logB := by
    rw [D.card_aPlaces]; exact D.towerDeg_le_card_bPlaces_mul
  have hbpos : (0 : ℝ) < #D.bPlaces :=
    (mul_pos_iff_of_pos_right hlogB).1 (hapos.trans_le hcard)
  have hratio : (#D.aPlaces : ℝ) / #D.bPlaces ≤ D.logB := (div_le_iff₀' hbpos).2 hcard
  have hmain : D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 / D.m :=
    (le_div_iff₀' hm).2 (star_inequality D)
  have hid : primeRemainder P.d P.q₀ D.x =
      D.totalRemainder / (D.a * #D.bPlaces) + primeRemainder P.d P.q₀ D.x₁ -
        #D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁ := by
    have ha : (0 : ℝ) < D.a := D.a_pos
    rw [D.totalRemainder_eq]; field_simp; ring
  have h1 : D.totalRemainder / (D.a * #D.bPlaces) ≤
      P.q₀.totient * D.logB ^ 6 / D.m := by
    have ha : (0 : ℝ) < D.a := D.a_pos
    rw [div_le_iff₀ (by positivity)]
    calc D.totalRemainder ≤ D.f * D.a * D.logB ^ 5 / D.m := hmain
      _ = P.q₀.totient * (#D.aPlaces * D.a * D.logB ^ 5) / D.m := by
          rw [D.f_eq_card_aPlaces_mul]; push_cast; ring
      _ ≤ P.q₀.totient * (D.logB * #D.bPlaces * D.a * D.logB ^ 5) / D.m := by
          gcongr; nlinarith
      _ = _ := by ring
  have h2 : -(#D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁) ≤
      D.logB * |primeRemainder P.d 1 D.x₁| := by
    have hr0 : (0 : ℝ) ≤ #D.aPlaces / #D.bPlaces := div_nonneg hapos.le hbpos.le
    calc -(#D.aPlaces / #D.bPlaces * primeRemainder P.d 1 D.x₁)
        = #D.aPlaces / #D.bPlaces * (-primeRemainder P.d 1 D.x₁) := by ring
      _ ≤ #D.aPlaces / #D.bPlaces * |primeRemainder P.d 1 D.x₁| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) hr0
      _ ≤ D.logB * |primeRemainder P.d 1 D.x₁| :=
          mul_le_mul_of_nonneg_right hratio (abs_nonneg _)
  rw [hid]
  have := le_abs_self (primeRemainder P.d P.q₀ D.x₁)
  linarith

/-- For all large `x` there is admissible data at `x` with `log b ≤ 2 x^ε`, `√x ≤ m`,
`x^{ε/12} ≤ log x₁` (existence theorem of `Data/Existence`). -/
lemma eventually_exists_data_scales (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P, D.x = x ∧ D.logB ≤ 2 * (x : ℝ) ^ ε ∧
      (x : ℝ) ^ (1 / 2 : ℝ) ≤ D.m ∧ (x : ℝ) ^ (ε / 12) ≤ D.logX₁ := by
  have h2 : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [eventually_exists_data P hε hε_lt, h2, eventually_ge_atTop 1]
    with x ⟨D, hx, -, -, -, -, hx₁, hb⟩ hx2 hx1
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx1
  have hxeq : D.x = x := by rw [← hx, ← D.exp_logX]
  refine ⟨D, hxeq, by linarith [one_le_rpow hx_ge hε.le, hb.2], ?_, ?_⟩
  · rw [← hxeq, Data.x, ← exp_mul, mul_one_div]; exact (Set.mem_Icc.1 D.m_mem).1
  · have : (x : ℝ) ^ (ε / 6) = (x : ℝ) ^ (ε / 12) * (x : ℝ) ^ (ε / 12) := by
      rw [← rpow_add (by positivity)]; ring_nf
    nlinarith

/-- Prime number theorem at `x₁`: for `l ≥ x^{ε/12}`, `|R_{q₀}(eˡ)|, |R₁(eˡ)| ≤ x⁻²`
(`|R(y)| ≤ 1/(log y)^B` with `B ≥ 24/ε`). -/
lemma eventually_abs_primeRemainder_exp_le (P : Parameters) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ l : ℝ, (x : ℝ) ^ (ε / 12) ≤ l →
      |primeRemainder P.d P.q₀ (exp l)| ≤ (x : ℝ) ^ (-2 : ℝ) ∧
      |primeRemainder P.d 1 (exp l)| ≤ (x : ℝ) ^ (-2 : ℝ) := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 24 / ε ≤ B := exists_nat_ge (24 / ε)
  have hd : P.d ≠ 2 := by linarith [P.sixty_four_lt_d]
  have hcop : P.q₀.Coprime P.d := (P.coprime_q₁_d 0).coprime_mul_right
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, ∀ y ≥ Y,
      |primeRemainder P.d P.q₀ y| ≤ 1 / log y ^ B ∧ |primeRemainder P.d 1 y| ≤ 1 / log y ^ B :=
    eventually_atTop.1 ((eventually_abs_primeRemainder_le hd hcop B).and
      (eventually_abs_primeRemainder_le hd P.d.coprime_one_left B))
  have hlarge : ∀ᶠ x : ℕ in atTop, Y ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y
  filter_upwards [hlarge, eventually_ge_atTop 1] with x hYx hx1 l hl
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx1
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  have hexp : -(ε / 12 * B) ≤ -2 := by linarith [(div_le_iff₀ hε).1 hB]
  have hsmall : 1 / log (exp l) ^ B ≤ (x : ℝ) ^ (-2 : ℝ) :=
    calc 1 / log (exp l) ^ B ≤ 1 / ((x : ℝ) ^ (ε / 12)) ^ B := by
          rw [log_exp]; gcongr; positivity
      _ = (x : ℝ) ^ (-(ε / 12 * B)) := by
          rw [← rpow_mul_natCast hx_pos.le, rpow_neg hx_pos.le, one_div]
      _ ≤ (x : ℝ) ^ (-2 : ℝ) := rpow_comparison hx_ge hexp
  exact (hY (exp l) (by linarith [add_one_le_exp l])).imp (hsmall.trans' ·) (hsmall.trans' ·)

/-- One-sided bound at integers: `R_{q₀}(x) ≤ (64 φ(q₀) + 3) x^{-1/2 + 6ε}`. -/
lemma eventually_primeRemainder_natCast_le (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop,
      primeRemainder P.d P.q₀ x ≤ (64 * P.q₀.totient + 3) * (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
  filter_upwards [eventually_exists_data_scales P hε hε_lt,
    eventually_abs_primeRemainder_exp_le P hε, eventually_ge_atTop 1]
    with x ⟨D, hxeq, hlogB, hm, hlogX₁⟩ hat hx1
  have hx_ge : (1 : ℝ) ≤ x := mod_cast hx1
  have hx_pos : (0 : ℝ) < x := one_pos.trans_le hx_ge
  obtain ⟨hq, h1⟩ := hat D.logX₁ hlogX₁
  have hlogB_pos : 0 < D.logB := D.logB_pos
  -- the three terms, each against `x^{-1/2+6ε}` by exponent comparison
  have hA : (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * ε) := rpow_comparison hx_ge (by linarith)
  have hB : (x : ℝ) ^ ε * (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
    rw [← rpow_add hx_pos]; exact rpow_comparison hx_ge (by linarith)
  have hC : ((x : ℝ) ^ ε) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
    rw [← rpow_mul_natCast hx_pos.le, ← rpow_sub hx_pos]; ring_nf
  have hstep := D.primeRemainder_le
  rw [hxeq] at hstep
  calc primeRemainder P.d P.q₀ x
      ≤ P.q₀.totient * D.logB ^ 6 / D.m + |primeRemainder P.d P.q₀ D.x₁| +
        D.logB * |primeRemainder P.d 1 D.x₁| := hstep
    _ ≤ P.q₀.totient * (2 * (x : ℝ) ^ ε) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) + (x : ℝ) ^ (-2 : ℝ) +
        2 * (x : ℝ) ^ ε * (x : ℝ) ^ (-2 : ℝ) := by
      gcongr
    _ ≤ (64 * P.q₀.totient + 3) * (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
      rw [mul_pow, mul_div_assoc, mul_div_assoc, hC]; nlinarith

/-- **One-sided bound.** For `q₀` a multiple of `18480` and a prime `d ≡ q₀/2 - 1 (q₀)`:
`R_{q₀}(y) ≤ y^{-1/2 + ε}` for large real `y`. Floor step + integer bound + growth comparison. -/
theorem eventually_primeRemainder_le_rpow {q₀ : ℕ} [NeZero q₀] (hq₀ : 18480 ∣ q₀) {d : ℕ}
    [hd_prime : Fact d.Prime] (hd : d ≡ q₀ / 2 - 1 [MOD q₀]) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ y ≤ y ^ (-1 / 2 + ε) := by
  let P : Parameters :=
    { q₀ := q₀, d := d, dvd_q₀ := hq₀, d_prime := hd_prime.out
      q₀_dvd_and_not_dvd := dvd_two_mul_succ_and_not_dvd_succ (NeZero.pos q₀) (by omega) hd }
  obtain ⟨δ, hδ, hδ_lt, hδε⟩ : ∃ δ > (0 : ℝ), δ < 1 / 100 ∧ 7 * δ ≤ ε :=
    ⟨min (1 / 200) (ε / 7), by positivity, by linarith [min_le_left (1 / 200) (ε / 7)],
      by linarith [min_le_right (1 / 200) (ε / 7)]⟩
  set C : ℝ := 64 * q₀.totient + 3
  set t : ℝ := -1 / 2 + 6 * δ with ht
  have ht_ge : -1 ≤ t := by linarith
  have ht_le : t ≤ 0 := by linarith
  have hfloor : ∀ᶠ y : ℝ in atTop, primeRemainder d q₀ ⌊y⌋₊ ≤ C * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually (eventually_primeRemainder_natCast_le P hδ hδ_lt)
  filter_upwards [hfloor, eventually_const_le_rpow hδ (2 * C + 26), eventually_ge_atTop 2]
    with y hyf hyl hy2
  have hy1 : 1 ≤ y := one_le_two.trans hy2
  have hy0 : 0 < y := one_pos.trans_le hy1
  have hstep := remainder_floor_step (d := d) (q := q₀) hy2
  have hinv : (26 / y : ℝ) = 26 * y ^ (-1 : ℝ) := by rw [rpow_neg_one]; ring
  calc primeRemainder d q₀ y ≤ primeRemainder d q₀ ⌊y⌋₊ + 26 / y := by linarith
    _ ≤ C * (2 * y ^ t) + 26 * y ^ t := by
        have := natFloor_rpow_le_two_mul_rpow hy2 ht_ge ht_le
        have h26 : y ^ (-1 : ℝ) ≤ y ^ t := rpow_comparison hy1 ht_ge
        have hC : 0 ≤ C := by positivity
        nlinarith
    _ = (2 * C + 26) * y ^ t := by ring
    _ ≤ y ^ δ * y ^ t := by gcongr
    _ = y ^ (δ + t) := (rpow_add hy0 δ t).symm
    _ ≤ y ^ (-1 / 2 + ε) := rpow_comparison hy1 (by linarith)

/-- **Half-plane form of the main theorem.** Landau's argument: the one-sided bound
`R(y) ≤ y^{β-1}` makes the Laplace transform `∫ R(eᵘ) e^{(1-s)u} du` analytic up to `Re s = β`
(`Zeros/Criterion`), so no `L(·, ψ)` has a zero with `Re ρ > β > 1/2`; then induced characters
differ from `χ` by finite Euler factors. -/
theorem grh : DirichletLNonvanishingRightOfHalf := by
  intro q _ χ ρ hρ h_pole
  obtain rfl | hρ_ne := eq_or_ne ρ 1
  · exact χ.LFunction_ne_zero_of_one_le_re h_pole le_rfl
  obtain ⟨β, hβ, hβρ⟩ : ∃ β : ℝ, 1 / 2 < β ∧ β < ρ.re := exists_between hρ
  have hq_pos : 0 < q := NeZero.pos q
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℕ, d₀ + 1 = 9240 * q := ⟨9240 * q - 1, by omega⟩
  have hd₀_cop : d₀.Coprime (18480 * q) := by
    have h2 : d₀.Coprime 2 := (Nat.odd_iff.2 (by omega)).coprime_two_right
    have : 18480 * q = 2 * (d₀ + 1) := by omega
    rw [this]; exact h2.mul_right (by simp)
  have hbound (d : Nat.Primes) (hd : (d : ℕ) ≡ d₀ [MOD 18480 * q]) :
      ∀ᶠ x : ℝ in atTop, primeRemainder d (18480 * q) x ≤ x ^ (β - 1) := by
    have hd₀eq : d₀ = 18480 * q / 2 - 1 := by omega
    rw [hd₀eq] at hd
    have : β - 1 = -1 / 2 + (β - 1 / 2) := by ring
    rw [this]
    exact eventually_primeRemainder_le_rpow (dvd_mul_right 18480 q) hd (sub_pos.2 hβ)
  have hind : (χ.changeLevel (dvd_mul_left q 18480)).LFunction ρ ≠ 0 :=
    LFunction_ne_zero_of_primeRemainder_le (by omega) (by omega) hd₀_cop hβ hbound _ hρ_ne hβρ
  rw [LFunction_changeLevel _ χ h_pole] at hind
  exact left_ne_zero_of_mul hind

end New
