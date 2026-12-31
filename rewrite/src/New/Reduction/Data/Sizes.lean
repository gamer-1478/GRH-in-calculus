import Mathlib
import New.Reduction.Data.LevelAndTwists

/-!
# Sizes of the data

Table of growth rates (degree in `x`): `s ≤ 32 log x`; `m ∈ [√x, 2√x]` (1/2); `k, r, t` (5);
`n_m` (11/2); `2^s = m^22 ≤ f ≤ q₁ ≤ x¹²` (11–12); `rd_E ∈ [x¹⁰, x¹²]`; `Ω ∈ [x⁻¹³, 1]`;
`Δ = 2r⁸` (40); `x₁ ≥ x^(10⁶)`; `b ≥ x₁^(10⁶)`; `M ∈ [b²⁰, b²²]`; `log N ∈ [m log b, 30 m log b]`.

Model: each line is an inequality between exponentials of linear forms in `u = (log x, log x₁, log b,
log log b, log log x₁)` (`Magnitudes`); the proofs below take logarithms and use the cone of scales.
-/

noncomputable section

namespace New.Data

open Real Set Parameters

variable {P : New.Parameters} (D : Data P)

lemma x_pow_le_x₁ : D.x ^ 1000000 ≤ D.x₁ := by
  show exp D.logX ^ 1000000 ≤ exp D.logX₁
  rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith [D.logX_le_logX₁]

lemma x₁_pow_le_b : D.x₁ ^ 1000000 ≤ D.b := by
  show exp D.logX₁ ^ 1000000 ≤ exp D.logB
  rw [← exp_nat_mul, exp_le_exp]; push_cast; linarith [D.logX₁_le_logB]

lemma logX₁_pow_le_logB : D.logX₁ ^ 6 ≤ D.logB := by
  rw [← Real.log_le_log_iff (pow_pos D.logX₁_pos 6) D.logB_pos, Real.log_pow]
  push_cast; exact D.log_logX₁_le_log_logB

lemma logB_pow_le_x : D.logB ^ 100 ≤ D.x := by
  rw [show D.x = exp D.logX from rfl, ← Real.log_le_iff_le_exp (pow_pos D.logB_pos 100), Real.log_pow]
  push_cast; exact D.mul_log_logB_le_logX

lemma m_sq_mem_Icc : (D.m : ℝ) ^ 2 ∈ Icc D.x (4 * D.x) := by
  have h_sq : exp (D.logX / 2) ^ 2 = D.x := by
    rw [sq, ← exp_add, add_halves]
  obtain ⟨h1, h2⟩ := D.m_mem
  constructor
  · calc D.x = exp (D.logX / 2) ^ 2 := h_sq.symm
      _ ≤ (D.m : ℝ) ^ 2 := by gcongr
  · calc (D.m : ℝ) ^ 2 ≤ (2 * exp (D.logX / 2)) ^ 2 := by gcongr
      _ = 4 * D.x := by rw [mul_pow, h_sq]; ring

lemma towerExp_ne_zero : D.towerExp ≠ 0 := by
  obtain ⟨e, -, hs⟩ := D.exists_m_eq_two_pow; omega

/-- `x₁^(3 l₀²) ≤ √b`. -/
lemma x₁_pow_le_sqrt_b : D.x₁ ^ (3 * New.l₀ D.towerExp ^ 2) ≤ √D.b := by
  sorry -- `l₀ ≤ 81 s ≤ 2592 log x ≤ 2592 log x₁`; `3 (2592 log x₁)² log x₁ ≤ (log x₁)⁶ ≤ log b/2`

lemma m_pow_eq_two_pow_towerExp : D.m ^ 22 = 2 ^ D.towerExp := by
  obtain ⟨e, hm, hs⟩ := D.exists_m_eq_two_pow
  rw [hm, hs, pow_mul]

lemma m_pow_le_two_pow_l₀ : D.m ^ 594 ≤ 2 ^ New.l₀ D.towerExp :=
  calc D.m ^ 594 = (D.m ^ 22) ^ 27 := by rw [← pow_mul]
    _ = 2 ^ (27 * D.towerExp) := by rw [m_pow_eq_two_pow_towerExp, ← pow_mul, mul_comm]
    _ ≤ 2 ^ New.l₀ D.towerExp := Nat.pow_le_pow_right two_pos (New.mul_lt_l₀ D.towerExp).le

/-- `m^22 ≤ f ≤ q₁`: `f = φ(q₁) = towerDeg · φ(q₀)`. -/
lemma f_mem_Icc : D.f ∈ Icc (D.m ^ 22) D.q₁ := by
  rw [show D.f = New.towerDeg D.towerExp * P.q₀.totient from P.numInfPlaces_E D.towerExp]
  constructor
  · calc D.m ^ 22 = 2 ^ D.towerExp := D.m_pow_eq_two_pow_towerExp
      _ ≤ New.towerDeg D.towerExp := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _)))
  · show _ ≤ P.q₀ * New.towerDeg D.towerExp
    rw [mul_comm P.q₀]; exact Nat.mul_le_mul_left _ (Nat.totient_le _)

lemma f_even : Even D.f := by
  rw [show D.f = New.towerDeg D.towerExp * P.q₀.totient from P.numInfPlaces_E D.towerExp,
    New.towerDeg]
  exact (Nat.even_mul.2 (Or.inl (by simp [Nat.even_pow, D.towerExp_ne_zero])))

lemma q₁_le : (D.q₁ : ℝ) ≤ D.x ^ 12 := by
  sorry -- `q₁ ≤ q₀ · 3^(log₃ s + 5) · 2^s`, `2^s = m²² ≤ (2√x)²² = 2²² x¹¹`, `q₀ 3⁵ 2²² ≤ x`

lemma q₂_le : (P.q₂ D.towerExp : ℝ) ≤ D.x ^ (33 * (P.q₀ * P.d)) := by
  have h_exp : (D.towerExp + 6 : ℝ) ≤ 33 * D.logX := by
    linarith [D.towerExp_le, D.logX_big]
  have hq : ((P.q₀ * P.d : ℕ) : ℝ) ≤ exp ((P.q₀ * P.d : ℕ) : ℝ) := by
    linarith [add_one_le_exp ((P.q₀ * P.d : ℕ) : ℝ)]
  calc (P.q₂ D.towerExp : ℝ) = ((P.q₀ * P.d : ℕ) : ℝ) ^ (D.towerExp + 6) := by
        rw [Parameters.q₂, Nat.cast_pow]
    _ ≤ exp ((P.q₀ * P.d : ℕ) : ℝ) ^ (D.towerExp + 6) := by gcongr
    _ = exp ((D.towerExp + 6) * ((P.q₀ * P.d : ℕ) : ℝ)) := by
        rw [← exp_nat_mul]; push_cast; ring_nf
    _ ≤ exp (33 * D.logX * ((P.q₀ * P.d : ℕ) : ℝ)) := by gcongr
    _ = D.x ^ (33 * (P.q₀ * P.d)) := by
        rw [show D.x = exp D.logX from rfl, ← exp_nat_mul]; push_cast; ring_nf

/-- Minkowski's bound for the class number of `E` (degree `n = 2f`, `|disc| = rd^(2f)`):
`h_E ≤ (2^n |disc|)^(n+1)`. In the model this is the bound itself. -/
def classNumberBound : ℝ := (2 ^ (2 * D.f) * (D.rootDisc ^ D.f) ^ 2) ^ (2 * D.f + 1)

lemma log_classNumberBound_le : Real.log D.classNumberBound ≤ D.x ^ 30 := by
  sorry -- `f ≤ x¹²`, `log rd ≤ 12 log x`: `(2f+1)(2f log 2 + 2 f log rd) ≤ x³⁰`

/-- `a / x₁ ∈ [x⁹⁹⁹, b / x⁹⁹⁹]`. -/
lemma a_div_x₁_mem_Icc : (D.a : ℝ) / D.x₁ ∈ Icc (D.x ^ 999) (D.b / D.x ^ 999) := by
  have hq : (D.a : ℝ) / D.x₁ = exp (D.logX + D.logB - D.logX₁) := by
    rw [exp_sub, exp_add, cast_a]; rfl
  rw [hq]
  constructor
  · calc D.x ^ 999 = exp (999 * D.logX) := by
          rw [show D.x = exp D.logX from rfl, ← exp_nat_mul]; norm_num
      _ ≤ _ := exp_le_exp.2 (by linarith [D.logX_le_logX₁, D.logX₁_le_logB])
  · calc exp (D.logX + D.logB - D.logX₁) ≤ exp (D.logB - 999 * D.logX) :=
          exp_le_exp.2 (by linarith [D.logX_le_logX₁])
      _ = D.b / D.x ^ 999 := by
          rw [exp_sub, show D.x = exp D.logX from rfl, ← exp_nat_mul]; norm_num; rfl

/-- `p_i ∈ (b², N)`. -/
lemma levelPrime_mem_Ioo (i : Fin 2) : (D.levelPrime i : ℝ) ∈ Ioo (D.b ^ 2) D.N := by
  sorry -- `p_i ≥ b¹⁰ > b²` and `log N ≥ m log b ≥ 101 log b` (`sandwich_logN`) so `N ≥ b¹⁰¹ > b¹¹ ≥ p_i`

lemma bigOmega_le_one : P.bigOmega D.towerExp ≤ 1 := by
  have := D.sandwich_bigOmega.2
  simpa [UpperBy, eval, Expo.const, abs_of_pos D.sandwich_bigOmega.pos] using this

lemma log_M_div_bigOmega_mem_Icc :
    Real.log (D.M / P.bigOmega D.towerExp) ∈ Icc (20 * D.logB) (23 * D.logB) := by
  sorry -- `b²⁰ ≤ M ≤ M/Ω ≤ b²² x¹³ ≤ b²³` (`x¹³ ≤ b`)

lemma abs_log_M_mul_rootDisc_le : |Real.log (D.M * D.rootDisc / (2 * π))| ≤ 23 * D.logB := by
  sorry -- `1 ≤ M rd/2π ≤ b²² x¹² ≤ b²³`, `log` is monotone

end New.Data
