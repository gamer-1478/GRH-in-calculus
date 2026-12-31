import Mathlib
import New.Reduction.Data.AdmissibleData

/-!
# Magnitudes of the data: exponent vectors

Every size estimate in the proof reads `exp (e·u) ≲ F ≲ exp (e'·u)` where
`u = (log x, log x₁, log b, log log b, log log x₁) ∈ ℝ⁵` is the vector of logarithmic coordinates
(`Data.coord`) and `e = (c, k) ∈ ℝ⁵ × ℝ` is an *exponent*: a dot product plus a constant
(`Expo.eval`). Products add exponents, powers scale them; comparing two sizes is the inequality
`e·u < e'·u`, a linear inequality in `u`, decided from the five scale inequalities
(`Data.scale_inequalities`) which cut out a convex cone in ℝ⁵.
-/

noncomputable section

open Real Set Finset Nat

namespace New

/-- An exponent: coefficient vector in ℝ⁵ and a constant. -/
abbrev Expo : Type := (Fin 5 → ℝ) × ℝ

namespace Expo
def cX : Expo := (![1, 0, 0, 0, 0], 0)
def cX₁ : Expo := (![0, 1, 0, 0, 0], 0)
def cB : Expo := (![0, 0, 1, 0, 0], 0)
def cLB : Expo := (![0, 0, 0, 1, 0], 0)
def cLX₁ : Expo := (![0, 0, 0, 0, 1], 0)
def const (c : ℝ) : Expo := (0, c)
end Expo

end New

namespace New.Data

variable {P : Parameters} (D : Data P)

/-- The logarithmic coordinates `u = (log x, log x₁, log b, log log b, log log x₁)`. -/
def coord : Fin 5 → ℝ := ![D.logX, D.logX₁, D.logB, Real.log D.logB, Real.log D.logX₁]

/-- `e·u + k`. -/
def eval (e : Expo) : ℝ := ∑ i, e.1 i * D.coord i + e.2

@[simp] lemma eval_add (e e' : Expo) : D.eval (e + e') = D.eval e + D.eval e' := by
  simp [eval, add_mul, Finset.sum_add_distrib]; ring

@[simp] lemma eval_smul (c : ℝ) (e : Expo) : D.eval (c • e) = c * D.eval e := by
  simp [eval, mul_add, Finset.mul_sum, mul_assoc]

@[simp] lemma eval_const (c : ℝ) : D.eval (Expo.const c) = c := by simp [eval, Expo.const]

@[simp] lemma eval_cX : D.eval Expo.cX = D.logX := by
  simp [eval, Expo.cX, Fin.sum_univ_five, coord]
@[simp] lemma eval_cX₁ : D.eval Expo.cX₁ = D.logX₁ := by
  simp [eval, Expo.cX₁, Fin.sum_univ_five, coord]
@[simp] lemma eval_cB : D.eval Expo.cB = D.logB := by
  simp [eval, Expo.cB, Fin.sum_univ_five, coord]
@[simp] lemma eval_cLB : D.eval Expo.cLB = Real.log D.logB := by
  simp [eval, Expo.cLB, Fin.sum_univ_five, coord]
@[simp] lemma eval_cLX₁ : D.eval Expo.cLX₁ = Real.log D.logX₁ := by
  simp [eval, Expo.cLX₁, Fin.sum_univ_five, coord]

/-- Upper size: `|F| ≤ exp (e·u)`. -/
def UpperBy (F : ℝ) (e : Expo) : Prop := |F| ≤ exp (D.eval e)
/-- Lower size: `exp (e·u) ≤ F`. -/
def LowerBy (F : ℝ) (e : Expo) : Prop := exp (D.eval e) ≤ F
/-- `lo·u ⪅ F ⪅ hi·u`. -/
def Sandwich (F : ℝ) (lo hi : Expo) : Prop := D.LowerBy F lo ∧ D.UpperBy F hi

/-! ### The cone of scales -/

lemma le_constantBound :
    64 ≤ P.constantBound ∧ (P.q₀ : ℝ) ≤ P.constantBound ∧ (P.d : ℝ) ≤ P.constantBound ∧
      (P.q₀.totient : ℝ) ≤ P.constantBound := by
  have hd : (64 : ℝ) < P.d := by exact_mod_cast P.sixty_four_lt_d
  have hφ : (P.q₀.totient : ℝ) ≤ P.q₀ := by exact_mod_cast Nat.totient_le P.q₀
  have hv : (0 : ℝ) ≤ P.vacuumBoundConst := Nat.cast_nonneg _
  have hs : 0 ≤ ∑ w ∈ primitiveRoots P.q₀ ℂ, |Real.log ‖(Polynomial.cyclotomic P.q₀ ℂ).derivative.eval w‖| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hq : (0 : ℝ) ≤ P.q₀ := Nat.cast_nonneg _
  have h : (P.q₀ : ℝ) + (2 * P.d + 6) ≤ P.constantBound := by
    unfold Parameters.constantBound; linarith [abs_nonneg (chowlaSelbergConst P.d)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The five scale inequalities: a convex cone in ℝ⁵. -/
lemma scale_inequalities :
    1e12 * P.constantBound ≤ Real.log D.logB ∧ 100 * Real.log D.logB ≤ D.logX ∧
    1e6 * D.logX ≤ D.logX₁ ∧ 1e6 * D.logX₁ ≤ D.logB ∧ 6 * Real.log D.logX₁ ≤ Real.log D.logB :=
  ⟨D.constantBound_le, D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX₁_le_logB,
    D.log_logX₁_le_log_logB⟩

lemma logX_big : 6e15 ≤ D.logX := by
  obtain ⟨h1, h2, -⟩ := D.scale_inequalities
  linarith [le_constantBound (D := D).1]

lemma logX_pos : 0 < D.logX := by linarith [D.logX_big]
lemma logX₁_pos : 0 < D.logX₁ := by linarith [D.logX_pos, D.logX_le_logX₁]
lemma logB_pos : 0 < D.logB := by linarith [D.logX₁_pos, D.logX₁_le_logB]

/-- Compare sizes: an upper exponent strictly below a lower exponent gives `F < G`. -/
lemma lt_of_bounds {F G : ℝ} {e e' : Expo} (hF : D.UpperBy F e) (hG : D.LowerBy G e')
    (h : D.eval e < D.eval e') : F < G :=
  calc F ≤ |F| := le_abs_self F
    _ ≤ exp (D.eval e) := hF
    _ < exp (D.eval e') := exp_lt_exp.2 h
    _ ≤ G := hG

lemma le_of_bounds {F G : ℝ} {e e' : Expo} (hF : D.UpperBy F e) (hG : D.LowerBy G e')
    (h : D.eval e < D.eval e') : F ≤ G := (D.lt_of_bounds hF hG h).le

lemma nat_le_of_bounds {A B : ℕ} {e e' : Expo} (hF : D.UpperBy (A : ℝ) e) (hG : D.LowerBy (B : ℝ) e')
    (h : D.eval e < D.eval e') : A ≤ B := by exact_mod_cast D.le_of_bounds hF hG h

/-! ### Calculus of sizes -/

lemma LowerBy.pos {F : ℝ} {e : Expo} (h : D.LowerBy F e) : 0 < F := lt_of_lt_of_le (exp_pos _) h

lemma lowerBy_exp {c : ℝ} {e : Expo} (h : c = D.eval e) : D.LowerBy (exp c) e := by
  simp [LowerBy, h]
lemma upperBy_exp {c : ℝ} {e : Expo} (h : c = D.eval e) : D.UpperBy (exp c) e := by
  simp [UpperBy, h, abs_of_pos (exp_pos _)]

lemma LowerBy.mono {F : ℝ} {e e' : Expo} (h : D.LowerBy F e) (hle : D.eval e' ≤ D.eval e) :
    D.LowerBy F e' := (exp_le_exp.2 hle).trans h
lemma UpperBy.mono {F : ℝ} {e e' : Expo} (h : D.UpperBy F e) (hle : D.eval e ≤ D.eval e') :
    D.UpperBy F e' := h.trans (exp_le_exp.2 hle)

lemma LowerBy.mul {F G : ℝ} {e e' : Expo} (hF : D.LowerBy F e) (hG : D.LowerBy G e') :
    D.LowerBy (F * G) (e + e') := by
  unfold LowerBy at *; rw [eval_add, exp_add]
  exact mul_le_mul hF hG (exp_pos _).le (lt_of_lt_of_le (exp_pos _) hF).le

lemma UpperBy.mul {F G : ℝ} {e e' : Expo} (hF : D.UpperBy F e) (hG : D.UpperBy G e') :
    D.UpperBy (F * G) (e + e') := by
  unfold UpperBy at *; rw [eval_add, exp_add, abs_mul]; exact mul_le_mul hF hG (abs_nonneg _) (exp_pos _).le

lemma LowerBy.pow {F : ℝ} {e : Expo} (hF : D.LowerBy F e) (n : ℕ) : D.LowerBy (F ^ n) ((n : ℝ) • e) := by
  unfold LowerBy at *
  rw [eval_smul, show (n : ℝ) * D.eval e = D.eval e * n by ring, ← exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hF n

lemma UpperBy.pow {F : ℝ} {e : Expo} (hF : D.UpperBy F e) (n : ℕ) : D.UpperBy (F ^ n) ((n : ℝ) • e) := by
  unfold UpperBy at *; rw [eval_smul, abs_pow, show (n : ℝ) * D.eval e = D.eval e * n by ring,
    ← exp_nat_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hF n

lemma UpperBy.add {F G : ℝ} {e : Expo} (hF : D.UpperBy F e) (hG : D.UpperBy G e) :
    D.UpperBy (F + G) (e + Expo.const 1) := by
  unfold UpperBy at *; rw [eval_add, eval_const, exp_add]
  calc |F + G| ≤ |F| + |G| := abs_add_le F G
    _ ≤ exp (D.eval e) * 2 := by linarith
    _ ≤ exp (D.eval e) * exp 1 := by gcongr; exact exp_one_gt_two.le

lemma LowerBy.add_nonneg {F G : ℝ} {e : Expo} (hF : D.LowerBy F e) (hG : 0 ≤ G) : D.LowerBy (F + G) e :=
  hF.trans (le_add_of_nonneg_right hG)

lemma UpperBy.of_le {F G : ℝ} {e : Expo} (hG : D.UpperBy G e) (h : |F| ≤ |G|) : D.UpperBy F e := h.trans hG

/-- A quantity between two others inherits their exponents. -/
lemma Sandwich.of_Icc {F G H : ℝ} {lo hi lo' hi' : Expo} (hG : D.LowerBy G lo) (hH : D.UpperBy H hi)
    (h : F ∈ Icc G H) (hl : D.eval lo' ≤ D.eval lo) (hh : D.eval hi ≤ D.eval hi') :
    D.Sandwich F lo' hi' := by
  have hF : 0 < F := lt_of_lt_of_le hG.pos h.1
  refine ⟨(hG.mono hl).trans h.1, ?_⟩
  unfold UpperBy at *
  rw [abs_of_pos hF]
  exact h.2.trans ((le_abs_self H).trans hH) |>.trans (exp_le_exp.2 hh)

lemma Sandwich.pos {F : ℝ} {lo hi : Expo} (h : D.Sandwich F lo hi) : 0 < F := h.1.pos

/-! ### Elementary identities of the data -/

lemma cast_a : (D.a : ℝ) = D.x * D.b := by
  rw [a, Nat.cast_mul, ← D.exp_logX, ← D.exp_logB]

lemma q₁_mul_natX₁_dvd_a : D.q₁ * D.natX₁ ∣ D.a := D.dvd_natB.mul_left D.natX

lemma cast_offWeight : (D.offWeight : ℝ) = D.a / D.x₁ := by
  rw [offWeight, Nat.cast_div ((dvd_mul_left D.natX₁ D.q₁).trans D.q₁_mul_natX₁_dvd_a)
    (by rw [← D.exp_logX₁]; exact (exp_pos _).ne'), ← D.exp_logX₁]

lemma cast_natB : (D.natB : ℝ) = D.b := D.exp_logB.symm

lemma weight_eq_ite (σ : D.Φ) : D.weight σ = if σ ∈ D.bPlaces then D.natB else D.offWeight :=
  D.weight_eq σ

lemma weight_le_natB_add_offWeight (σ : D.Φ) : D.weight σ ≤ D.natB + D.offWeight := by
  rw [weight_eq_ite]; split <;> omega

lemma q₁_dvd_weight (σ : D.Φ) : D.q₁ ∣ D.weight σ := by
  rw [weight_eq_ite]
  split
  · exact (dvd_mul_right D.q₁ D.natX₁).trans D.dvd_natB
  · exact Nat.dvd_div_of_mul_dvd ((mul_comm D.natX₁ D.q₁).dvd.trans D.q₁_mul_natX₁_dvd_a)

lemma liftWeight_eq (j : ℕ) (σ : D.Φ) : D.liftWeight j σ = D.weight σ + j * D.gap + D.halfGap := by
  rw [liftWeight, shiftedWeight, gap]; ring

lemma levelPrime_modEq_one (i : Fin 2) : D.levelPrime i ≡ 1 [MOD P.q₁ D.towerExp * P.d] :=
  (D.levelPrime_modEq_one_q₂_sq i).of_dvd (by
    sorry) -- `q₁ d ∣ q₂ ∣ q₂²` (`q₁_mul_d_dvd_q₂`)

lemma dvd_levelPrime_sub_one (i : Fin 2) : P.q₂ D.towerExp ^ 2 ∣ D.levelPrime i - 1 :=
  (Nat.modEq_iff_dvd' (D.levelPrime_prime i).one_le).1 (D.levelPrime_modEq_one_q₂_sq i).symm

lemma r_odd : Odd D.r := by
  obtain ⟨e, h⟩ := D.exists_r_eq_three_pow; rw [h]; exact Odd.pow (by decide)

lemma m_even : Even D.m := by
  obtain ⟨e, h, -⟩ := D.exists_m_eq_two_pow
  exact ⟨2 ^ e, by rw [h]; ring⟩

/-! ### Sizes of the scales and ranks -/

lemma exp_five_eq : exp (5 * D.logX) = exp (D.logX / 2) * exp (9 * D.logX / 2) := by
  rw [← exp_add]; ring_nf

lemma exp_big : 1000 ≤ exp (9 * D.logX / 2) := by
  have := add_one_le_exp (9 * D.logX / 2); linarith [D.logX_big]

lemma five_hundred_m_le_r : 500 * (D.m : ℝ) ≤ D.r := by
  obtain ⟨-, h2⟩ := D.m_mem
  obtain ⟨h3, -⟩ := D.r_mem
  rw [exp_five_eq] at h3
  have hpos := exp_pos (D.logX / 2)
  nlinarith [mul_le_mul_of_nonneg_left D.exp_big hpos.le, D.m_mem.1]

lemma ten_thousand_le_m : 10000 ≤ D.m := by
  have h := add_one_le_exp (D.logX / 2)
  have : (10000 : ℝ) ≤ D.m := by linarith [D.m_mem.1, D.logX_big]
  exact_mod_cast this

lemma five_hundred_mul_m_le_r : 500 * D.m ≤ D.r := by exact_mod_cast D.five_hundred_m_le_r

/-- `r + 1 = k + m` (the subtraction in `k` is exact). -/
lemma r_add_one : D.r + 1 = D.k + D.m := by
  have := D.five_hundred_mul_m_le_r; unfold k; omega

lemma k_le_r : D.k ≤ D.r := by unfold k; omega
@[simp] lemma k_pos : 0 < D.k := by
  have := D.five_hundred_mul_m_le_r; have := D.ten_thousand_le_m; unfold k; omega
lemma hundred_mul_m_le_k : 100 * D.m ≤ D.k := by
  have := D.five_hundred_mul_m_le_r; unfold k; omega
lemma r_le_two_mul_k : D.r ≤ 2 * D.k := by
  have := D.five_hundred_mul_m_le_r; have := D.ten_thousand_le_m; unfold k; omega

lemma n_mono : Monotone D.n := fun i j hij => by simp only [n]; gcongr

lemma k_even : Even D.k := by
  obtain ⟨a, ha⟩ := D.r_odd; obtain ⟨c, hc⟩ := D.m_even
  have := D.five_hundred_mul_m_le_r
  unfold k; exact ⟨(a + 1 - c), by omega⟩

lemma t_odd : Odd D.t := by
  obtain ⟨a, ha⟩ := D.r_odd; exact ⟨5 * a + 2, by unfold t; omega⟩

lemma r_add_six_le_t : D.r + 6 ≤ D.t := by
  have := D.five_hundred_mul_m_le_r; have := D.ten_thousand_le_m; unfold t; omega

lemma k_add_t_add_one_le_halfGap : D.k + D.t + 1 ≤ D.halfGap := by
  have h1 := D.k_le_r
  have h2 : 7 ≤ D.r := by have := D.five_hundred_mul_m_le_r; have := D.ten_thousand_le_m; omega
  unfold t halfGap
  have : D.r * D.r ≤ D.r ^ 8 := by
    calc D.r * D.r = D.r ^ 2 := (sq _).symm
      _ ≤ D.r ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

/-! ### Sandwiches for the numbers of the data -/

open Expo in
lemma sandwich_m : D.Sandwich D.m ((1/2 : ℝ) • cX) ((1/2 : ℝ) • cX + const 2) := by
  refine Sandwich.of_Icc D (lowerBy_exp D (c := D.logX / 2) (e := (1/2 : ℝ) • cX) (by simp; ring))
    (upperBy_exp D (c := D.logX / 2 + Real.log 2) (e := (1/2 : ℝ) • cX + const 2) (by simp; sorry)) ?_ le_rfl ?_
  · sorry -- `m ∈ [exp (x/2), 2 exp (x/2)] = [.., exp (log x/2 + log 2)]`, `log 2 ≤ 2`
  · sorry

open Expo in
lemma sandwich_r : D.Sandwich D.r ((5 : ℝ) • cX) ((5 : ℝ) • cX + const 3) := by
  sorry -- `r ∈ [exp 5X, 3 exp 5X]` and `log 3 ≤ 3`, as `sandwich_m`

open Expo in
lemma sandwich_k : D.Sandwich D.k ((5 : ℝ) • cX + const (-2)) ((5 : ℝ) • cX + const 3) := by
  sorry -- `k ∈ [r/2, r]` (`r_le_two_mul_k`, `k_le_r`) and `sandwich_r`; `e⁻² ≤ 1/2`

open Expo in
lemma sandwich_t : D.Sandwich D.t ((5 : ℝ) • cX) ((5 : ℝ) • cX + const 8) := by
  sorry -- `t = 5 r`, `log 5 ≤ 8` hence `5 · 3 exp 5X ≤ exp (5X + 8)`

open Expo in
lemma sandwich_halfGap : D.Sandwich D.halfGap ((40 : ℝ) • cX) ((40 : ℝ) • cX + const 25) := by
  sorry -- `r^8` from `sandwich_r` with `LowerBy.pow`, `UpperBy.pow`

open Expo in
lemma sandwich_gap : D.Sandwich D.gap ((40 : ℝ) • cX) ((40 : ℝ) • cX + const 27) := by
  sorry -- `gap = 2 halfGap`

open Expo in
lemma sandwich_a : D.Sandwich D.a (cB + cX) (cB + cX) := by
  have h : (D.a : ℝ) = exp (D.eval (cB + cX)) := by
    rw [cast_a, eval_add, eval_cB, eval_cX, exp_add, mul_comm]
  rw [h]
  exact ⟨le_rfl, by simp [UpperBy, abs_of_pos (exp_pos _)]⟩

open Expo in
lemma sandwich_natB : D.Sandwich D.natB cB cB := by
  rw [cast_natB]
  exact ⟨by simp [LowerBy, b], by simp [UpperBy, b, abs_of_pos (exp_pos _)]⟩

open Expo in
lemma sandwich_offWeight :
    D.Sandwich D.offWeight (cB + (-1 : ℝ) • cX₁ + cX) (cB + (-1 : ℝ) • cX₁ + cX) := by
  rw [cast_offWeight, cast_a]
  have : D.x * D.b / D.x₁ = exp (D.logB + (-1) * D.logX₁ + D.logX) := by
    simp only [x, b, x₁, ← exp_neg, exp_add, div_eq_mul_inv]; ring_nf
    sorry
  refine ⟨?_, ?_⟩ <;> simp [LowerBy, UpperBy, this, abs_of_pos (exp_pos _)]

open Expo in
lemma sandwich_levelPrime (i : Fin 2) :
    D.Sandwich (D.levelPrime i) ((10 : ℝ) • cB) ((11 : ℝ) • cB) := by
  refine Sandwich.of_Icc D (lowerBy_exp D (c := D.b ^ 10) (e := (10 : ℝ) • cB) ?_)
    (upperBy_exp D (c := 0) (e := (11 : ℝ) • cB) ?_) (D.levelPrime_mem i) le_rfl le_rfl
  all_goals sorry -- `exp (log b)^10 = exp (10 log b)`; the second is `exp logB ^ 11` (use `upperBy` of a power)

/-- `b²⁰ ≤ M ≤ b²²`. -/
lemma M_mem_Icc : (D.M : ℝ) ∈ Icc (D.b ^ 20) (D.b ^ 22) := by
  have h0 := D.levelPrime_mem 0; have h1 := D.levelPrime_mem 1
  unfold M; rw [Nat.cast_mul]; constructor
  · calc D.b ^ 20 = D.b ^ 10 * D.b ^ 10 := by ring
      _ ≤ _ := mul_le_mul h0.1 h1.1 (by positivity) (by positivity)
  · calc _ ≤ D.b ^ 11 * D.b ^ 11 := mul_le_mul h0.2 h1.2 (by positivity) (by positivity)
      _ = D.b ^ 22 := by ring

open Expo in
lemma sandwich_M : D.Sandwich D.M ((20 : ℝ) • cB) ((22 : ℝ) • cB) := by
  sorry -- from `M_mem_Icc`

open Expo in
/-- `towerDeg s = 3^(⌊log₃ s⌋+5) 2^s ∈ [x¹¹, x¹¹ (log b)^{1/5}]`. -/
lemma sandwich_towerDeg :
    D.Sandwich (New.towerDeg D.towerExp) ((11 : ℝ) • cX) ((11 : ℝ) • cX + (1/5 : ℝ) • cLB) := by
  sorry -- `2^s = m^22 ≥ x^11`; `3^(log₃ s) ≤ s ≤ 32 log x ≤ exp (LB/6 + 4)` by `s ≤ 32 log x ≤ log x₁`

open Expo in
/-- `f = φ(q₁) = towerDeg · φ(q₀) ∈ [x¹¹, e^c x¹¹ (log b)^{1/5}]`. -/
lemma sandwich_f :
    D.Sandwich D.f ((11 : ℝ) • cX) ((11 : ℝ) • cX + (1/5 : ℝ) • cLB + const P.constantBound) := by
  sorry -- `card_Φ = towerDeg · φ q₀` (`numInfPlaces_E`), `φ q₀ ≤ constantBound`

open Expo in
lemma sandwich_n_m : D.Sandwich (D.n D.m) ((11/2 : ℝ) • cX) ((11/2 : ℝ) • cX + const 12) := by
  sorry -- `k + m (t + 1) ∈ [m t, e^12 x^{11/2}]`

end New.Data
