import Mathlib
import New.Reduction.Data.Magnitudes

/-!
# Weights, the level `N`, characters of `U(1)`, twists and m-fold twists

Model of the automorphic characters of `U(1)` over `E`. A character of weight `e` and tame part `ψ`
is the pair
  `(e, ψ) ∈ (Φ → ℤ) × ∏_w (ℤ/ℓ_w)^∨`,
read as the function `(z, u) ↦ ∏_{v ∈ Φ} z_v^{e v} · ∏_w ψ_w(u_w)` on `(S¹)^Φ × ∏_w (ℤ/ℓ_w)ˣ`:
a power `z ↦ zⁿ` of the unit circle at each infinite place times a Dirichlet character modulo each
prime of a finite set `Q`. The group law is pointwise, so `AutChar` is an `abbrev` for a product group.
Global automorphy is the predicate `IsAutomorphic`: the character is trivial on the roots of unity
`ζᵏ` of `E` (which are exactly the norm-one units, `exists_zeta_pow_eq`).

Finite places `w` of `E` of degree one over `ℓ` are triples `(ℓ, √-d mod ℓ, ζ mod ℓ)`; conjugation is
`(ℓ, s, r) ↦ (ℓ, -s, r⁻¹)`. These are the places on which twists are built.
-/

noncomputable section

open Real Set

namespace New

variable (P : Parameters) (s : ℕ)

/-- A finite place of `E` of residue degree one: `ℓ` prime, the residue `√-d ∈ ℤ/ℓ` of `i√d`, and the
residue `ζ ∈ ℤ/ℓ` of the root of unity (a primitive `q₁`-th root of unity mod `ℓ`). -/
structure CharModel.FinPlace where
  ℓ : ℕ
  prime : ℓ.Prime
  sqrtNegD : ZMod ℓ
  sqrtNegD_sq : sqrtNegD ^ 2 = -(P.d : ZMod ℓ)
  zeta : ZMod ℓ
  isPrimitiveRoot : IsPrimitiveRoot zeta (P.q₁ s)

variable {P s}

namespace CharModel.FinPlace

/-- The norm `q = ℓ` of the place. -/
abbrev q (w : FinPlace P s) : ℕ := w.ℓ
/-- The residue field `ℤ/ℓ`. -/
abbrev ResField (w : FinPlace P s) : Type := ZMod w.ℓ

/-- Complex conjugation on places. -/
def star (w : FinPlace P s) : FinPlace P s where
  ℓ := w.ℓ
  prime := w.prime
  sqrtNegD := -w.sqrtNegD
  sqrtNegD_sq := by rw [neg_sq]; exact w.sqrtNegD_sq
  zeta := w.zeta⁻¹
  isPrimitiveRoot := by
    haveI : Fact w.ℓ.Prime := ⟨w.prime⟩
    exact w.isPrimitiveRoot.inv

end CharModel.FinPlace

open CharModel in
/-- Automorphic characters of `U(1)` of `E`, as (weight at each infinite place, Dirichlet character
at each finite place): the pointwise group. -/
abbrev CharModel.AutChar (P : Parameters) (s : ℕ) : Type :=
  (P.Φ s → ℤ) × ((w : FinPlace P s) → MulChar (ZMod w.ℓ) ℂ)

namespace CharModel.AutChar

variable (μ : AutChar P s)

abbrev weight : P.Φ s → ℤ := μ.1
abbrev tame : (w : FinPlace P s) → MulChar (ZMod w.ℓ) ℂ := μ.2

/-- `μ` has weight `e` and tame part `ψ`. -/
def HasWeight (e : P.Φ s → ℤ) (ψ : (w : FinPlace P s) → MulChar (ZMod w.ℓ) ℂ) : Prop :=
  μ.1 = e ∧ μ.2 = ψ

/-- Global automorphy (trivial on the global norm-one units `ζᵏ`):
`∏_v (Φ_v ζᵏ)^{e v} · ∏_w ψ_w(ζ_w ᵏ) = 1`. -/
def IsAutomorphic : Prop :=
  ∀ k : ℕ, (∏ v : P.Φ s, (P.ζ s ^ (k * (v : ZMod (P.q₁ s)).val)) ^ μ.1 v) *
    ∏ᶠ w : FinPlace P s, μ.2 w (w.zeta ^ k) = 1

lemma HasWeight.mul {μ ν : AutChar P s} {e e' ψ ψ'} (h : μ.HasWeight e ψ) (h' : ν.HasWeight e' ψ') :
    (μ * ν).HasWeight (e + e') (ψ * ψ') := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  exact ⟨by simp [h1, h3], by simp [h2, h4]⟩

lemma HasWeight.zpow {μ : AutChar P s} {e ψ} (h : μ.HasWeight e ψ) (n : ℤ) :
    (μ ^ n).HasWeight (n • e) (ψ ^ n) := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨by ext v; simp [h1], by simp [h2]⟩

lemma hasWeight_one : (1 : AutChar P s).HasWeight 0 1 := ⟨rfl, rfl⟩

end CharModel.AutChar

end New

/-! ## Bounds for the weights κ and κ_j -/

namespace New.Data

variable {P : New.Parameters} (D : Data P) {j : ℕ} (σ : D.Φ)

lemma x_le_x₁ : D.x ≤ D.x₁ := Real.exp_le_exp.2 (by linarith [D.logX_le_logX₁, D.logX_pos])

/-- `a/x₁ ≤ κ ≤ a/x`. -/
lemma weight_mem_Icc : (D.weight σ : ℝ) ∈ Icc (D.a / D.x₁) (D.a / D.x) := by
  have hle : (D.a : ℝ) / D.x₁ ≤ D.a / D.x :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.exp_pos _) D.x_le_x₁
  rw [weight_eq_ite]
  split_ifs
  · rw [cast_natB, cast_a, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']
    exact ⟨hle.trans_eq (by rw [cast_a, mul_div_cancel_left₀ _ (Real.exp_pos _).ne']), le_rfl⟩
  · rw [cast_offWeight]; exact ⟨le_rfl, hle⟩

lemma weight_le_b : (D.weight σ : ℝ) ≤ D.b :=
  (D.weight_mem_Icc σ).2.trans_eq (by rw [cast_a, mul_div_cancel_left₀ _ (Real.exp_pos _).ne'])

lemma weight_ge_one : (1 : ℝ) ≤ D.weight σ := by
  sorry -- `κ ≥ a/x₁ ≥ x⁹⁹⁹ ≥ 1` (`a_div_x₁_mem_Icc`)

/-- Size of the weight: `b/x₁ ⪅ κ ⪅ b`. -/
lemma sandwich_weight : D.Sandwich (D.weight σ) (Expo.cB + (-1 : ℝ) • Expo.cX₁) Expo.cB := by
  sorry -- `Sandwich.of_Icc` with `sandwich_offWeight` (lower) and `sandwich_natB` (upper)

lemma weight_add_x_pow_le_two_mul_b : (D.weight σ : ℝ) + D.x ^ 42 ≤ 2 * D.b := by
  have h : D.x ^ 42 ≤ D.b := by
    show Real.exp D.logX ^ 42 ≤ Real.exp D.logB
    rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast
    linarith [D.logX_le_logX₁, D.logX₁_le_logB, D.logX_pos]
  linarith [D.weight_le_b σ]

lemma weight_le_liftWeight_sub (j : ℕ) (σ : D.Φ) :
    (D.weight σ : ℝ) ≤ D.liftWeight j σ - D.halfGap := by
  rw [liftWeight_eq]; push_cast
  have : (0 : ℝ) ≤ j * D.gap := by positivity
  linarith

lemma shiftedWeight_mem_Icc {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    (D.shiftedWeight i σ : ℝ) ∈ Icc (D.weight σ : ℝ) (D.weight σ + D.x ^ 42) := by
  have h_gap : ((4 * D.m + 1) * D.halfGap : ℝ) ≤ D.x ^ 42 := by
    sorry -- `(4m+1) ≤ 9√x`, `halfGap = r⁸ ≤ 3⁸ x⁴⁰`: `sandwich_m`, `sandwich_halfGap`, `x² ≥ 9·3⁸√x`
  have hi' : (i : ℝ) ≤ 4 * D.m := by exact_mod_cast hi
  unfold shiftedWeight; push_cast
  refine ⟨le_add_of_nonneg_right (by positivity), ?_⟩
  have : ((i : ℝ) + 1) * D.halfGap ≤ (4 * D.m + 1) * D.halfGap := by gcongr; linarith
  linarith

lemma log_shiftedWeight_le {i : ℕ} (hi : i ≤ 4 * D.m) (σ : D.Φ) :
    Real.log (D.shiftedWeight i σ) ≤ Real.log (D.weight σ) + D.x⁻¹ := by
  sorry -- `κ + x⁴² ≤ κ (1 + 1/x) ≤ κ e^{1/x}` since `κ ≥ x⁴³`

lemma liftWeight_le_weight_add {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ D.weight σ + D.x ^ 42 :=
  (D.shiftedWeight_mem_Icc (by omega) σ).2

lemma liftWeight_le_two_mul_b {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    (D.liftWeight j σ : ℝ) ≤ 2 * D.b :=
  (D.liftWeight_le_weight_add hj σ).trans (D.weight_add_x_pow_le_two_mul_b σ)

lemma log_liftWeight_le {j : ℕ} (hj : j ≤ 2 * D.m) (σ : D.Φ) :
    Real.log (D.liftWeight j σ) ≤ Real.log (D.weight σ) + D.x⁻¹ :=
  D.log_shiftedWeight_le (by omega) σ

/-! ## The row parameter, `Ω`, the level `N` -/

/-- `(k/2-1, k/2-2, …; -κ_{1/2}, -κ_{3/2}, …)` at the place `v`. -/
def targetParameter (v : D.Φ) (i : ℕ) : ℤ :=
  if i + 1 < D.k then D.k / 2 - 1 - i else -D.shiftedWeight (2 * (i + 1 - D.k) + 1) v

lemma targetParameter_eq (v : D.Φ) (i : ℕ) :
    D.targetParameter v i =
      if i + 1 < D.k then (D.k / 2 - 1 - i : ℤ) else D.halfGap - D.liftWeight (i + 2 - D.k) v := by
  unfold targetParameter
  split_ifs with hi
  · rfl
  · rw [liftWeight, shiftedWeight, shiftedWeight, show i + 2 - D.k = i + 1 - D.k + 1 by omega]
    push_cast; ring

open Expo in
/-- `x⁻¹³ ⪅ Ω ⪅ 1` for `Ω = exp(γ - Re L'/L(1,χ_K)) · 2π/rd_E`. -/
lemma sandwich_bigOmega : D.Sandwich (P.bigOmega D.towerExp) ((-13 : ℝ) • cX) (const 0) := by
  sorry -- `x¹⁰ ≤ rd_E ≤ x¹²` (`sandwich_rootDisc`), `|chowlaSelbergConst| + 6 ≤ log x`

open Expo in
/-- `x¹⁰ ⪅ rd_E ⪅ x¹²`: conductor–discriminant on `E ⊂ ℚ(ζ_{q₁ d})` (cf. `rootDisc_le_conductor`). -/
lemma sandwich_rootDisc : D.Sandwich D.rootDisc ((10 : ℝ) • cX) ((12 : ℝ) • cX) := by
  sorry -- upper: `rd_E ≤ q₁ d ≤ x¹²` ; lower: Minkowski / `rd ≥ √(q₁)^{...}`

/-- `log N₋` for the data. -/
def logLevelTarget : ℝ :=
  D.m * ((∑ v : D.Φ, Real.log (D.weight v)) / D.f) +
    (D.m - 1) * Real.log (D.M * D.rootDisc / (2 * Real.pi)) - 15 / 2 * D.logB

lemma logLevelTarget_eq_logLevelMin :
    D.logLevelTarget = P.logLevelMin D.towerExp D.m D.weight D.M D.logB := rfl

lemma conductor_le_b : ((D.q₁ * P.d : ℕ) : ℝ) ≤ D.b := by
  sorry -- `q₁ ≤ x¹²`, `d ≤ constantBound ≤ log log b`: `q₁ d ≤ x¹³ ≤ b`

lemma logLevelTarget_mem_Icc : D.logLevelTarget ∈ Icc (D.m * D.logB) (24 * D.m * D.logB) := by
  have h2 : 2 ≤ D.m := by linarith [D.ten_thousand_le_m]
  rw [logLevelTarget_eq_logLevelMin]
  exact P.logLevelMin_mem_Icc h2 (by linarith [D.logX_big, D.logX₁_le_logB, D.logX_le_logX₁])
    (fun τ => ⟨D.weight_ge_one τ, D.weight_le_b τ⟩) D.M_mem_Icc D.conductor_le_b

/-- `N ≡ 1 mod q₁ d`. -/
lemma N_modEq_one : D.N ≡ 1 [MOD D.cyclotomicConductor] :=
  D.N_modEq_one_q₂_sq.of_dvd (by sorry) -- `q₁ d ∣ q₂ ∣ q₂²` (`q₁_mul_d_dvd_q₂`)

lemma log_N_mem_Icc_logLevelTarget :
    Real.log D.N ∈ Icc D.logLevelTarget (D.logLevelTarget + √D.logB) := by
  have := D.log_N_mem; rw [logLevelTarget_eq_logLevelMin]; exact this

lemma log_N_mem_Icc : Real.log D.N ∈ Icc (D.m * D.logB) (30 * D.m * D.logB) := by
  have h_sqrt : √D.logB ≤ 6 * D.m * D.logB := by
    have : (1 : ℝ) ≤ D.m := by exact_mod_cast (by linarith [D.ten_thousand_le_m] : 1 ≤ D.m)
    have hb := D.logB_pos
    calc √D.logB ≤ D.logB := Real.sqrt_le_self (by linarith) |>.trans' le_rfl
      _ ≤ 6 * D.m * D.logB := by nlinarith
  obtain ⟨a1, a2⟩ := D.logLevelTarget_mem_Icc
  obtain ⟨b1, b2⟩ := D.log_N_mem_Icc_logLevelTarget
  constructor <;> linarith

open Expo in
lemma sandwich_logN : D.Sandwich (Real.log D.N) ((1/2 : ℝ) • cX + cLB) ((1/2 : ℝ) • cX + cLB + const 32) := by
  sorry -- `Sandwich.of_Icc` from `log_N_mem_Icc` and `sandwich_m`: `exp(½ log x)·log b ≤ m log b`

instance : Fact D.N.Prime := ⟨D.N_prime⟩

/-! ## Tame characters and twists -/

open New.CharModel

/-- Characters furnished by the choice of places (`ChosenPlaces`): the Hecke character `χ₀` of weight
`-κ₀` with trivial tame part, and `χ_M` of weight `0` with tame part `ω = chiMLocal`. -/
structure ChosenChars (D : Data P) where
  chiZero : AutChar P D.towerExp
  chiM : AutChar P D.towerExp
  chiMLocal : (w : FinPlace P D.towerExp) → MulChar (ZMod w.ℓ) ℂ
  chiZero_hasWeight : chiZero.HasWeight (fun v => -(D.liftWeight 0 v : ℤ)) 1
  chiM_hasWeight : chiM.HasWeight 0 chiMLocal

/-- The weight-`1` character `υ` with trivial tame part (`z ↦ z` at every infinite place). -/
def upsilonU1 : AutChar P D.towerExp := (fun _ => 1, 1)

lemma hasWeight_upsilonU1_zpow (n : ℤ) :
    ((upsilonU1 D) ^ n).HasWeight (fun _ => n) 1 := by
  refine ⟨?_, ?_⟩ <;> simp [upsilonU1]

/-- A character of weight `0`, automorphic, with tame part supported on a finite set `Q` of places;
`Q` is disjoint from its conjugate and the norms of its places are prime to `M N`. -/
structure TameChar where
  toAutChar : AutChar P D.towerExp
  Q : Finset (FinPlace P D.towerExp)
  weight_zero : toAutChar.1 = 0
  automorphic : toAutChar.IsAutomorphic
  tamePart_eq_one : ∀ w ∉ Q, toAutChar.2 w = 1
  star_notMem : ∀ w ∈ Q, w.star ∉ Q
  coprime : (D.M * D.N).Coprime (∏ w ∈ Q, w.ℓ)

/-- The tame part `ψ = (ψ_w)_w`. -/
abbrev TameChar.tamePart (ϑ : D.TameChar) : (w : FinPlace P D.towerExp) → MulChar (ZMod w.ℓ) ℂ :=
  ϑ.toAutChar.2

abbrev TameChar.normQ {D : Data P} (ϑ : D.TameChar) : ℕ := ∏ w ∈ ϑ.Q, w.ℓ

/-- A twist: tame part nontrivial at each place of `Q`. -/
structure Twist extends D.TameChar where
  tamePart_ne_one : ∀ w ∈ Q, toAutChar.2 w ≠ 1

instance : One D.Twist where
  one :=
    { toAutChar := 1, Q := ∅
      weight_zero := rfl
      automorphic := by
        intro k; simp
      tamePart_eq_one := by simp
      star_notMem := by simp
      coprime := by simp
      tamePart_ne_one := by simp }

instance : Coe D.Twist D.TameChar := ⟨Twist.toTameChar⟩
abbrev TameChar.one {D : Data P} : D.TameChar := Twist.toTameChar 1

/-! ## Characters of the lifts -/

/-- `μ_j⁰ = χ₀ (υ^{-Δ} χ_M)^j`. -/
def untwistedLiftChar (C : ChosenChars D) (j : ℕ) : AutChar P D.towerExp :=
  C.chiZero * (upsilonU1 D ^ (-D.gap : ℤ) * C.chiM) ^ j

lemma untwistedLiftChar_hasWeight (C : ChosenChars D) (j : ℕ) :
    (D.untwistedLiftChar C j).HasWeight (fun v => -(D.liftWeight j v : ℤ)) (C.chiMLocal ^ (j : ℤ)) := by
  have h_step : (upsilonU1 D ^ (-D.gap : ℤ) * C.chiM).HasWeight (fun _ => -(D.gap : ℤ)) C.chiMLocal := by
    have := (hasWeight_upsilonU1_zpow D (-D.gap : ℤ)).mul C.chiM_hasWeight
    simpa using this
  have h := C.chiZero_hasWeight.mul ((h_step.zpow (j : ℤ)))
  unfold untwistedLiftChar
  rw [← zpow_natCast]
  convert h using 2
  · ext v; simp [liftWeight_eq]; ring
  · simp

/-- `μ_j⁰ ϑ`. -/
def liftChar (C : ChosenChars D) (ϑ : D.TameChar) (j : ℕ) : AutChar P D.towerExp :=
  D.untwistedLiftChar C j * ϑ.toAutChar

/-- Tame part of `μ_j⁰ ϑ`: `ω^j ψ`. -/
def liftTamePart (C : ChosenChars D) (ϑ : D.TameChar) (j : ℕ) :
    (w : FinPlace P D.towerExp) → MulChar (ZMod w.ℓ) ℂ := C.chiMLocal ^ (j : ℤ) * ϑ.tamePart

lemma hasWeight_liftChar (C : ChosenChars D) {ϑ : D.TameChar} {j : ℕ} :
    (D.liftChar C ϑ j).HasWeight (fun v => -(D.liftWeight j v : ℤ)) (D.liftTamePart C ϑ j) := by
  have := (D.untwistedLiftChar_hasWeight C j).mul (show ϑ.toAutChar.HasWeight 0 ϑ.tamePart from
    ⟨ϑ.weight_zero, rfl⟩)
  simpa [liftChar, liftTamePart] using this

/-- The lift indices `1 ≤ j ≤ m`. -/
abbrev LiftIndex : Set ℕ := Icc 1 D.m

/-- Powers `ϑⁿ` of a tame character: weights and tame part raised to the `n`-th power (powers of a
twist act on angles `θ ↦ nθ`). -/
def TameChar.pow {D : Data P} (ϑ : D.TameChar) (n : ℕ) : D.TameChar where
  toAutChar := ϑ.toAutChar ^ n
  Q := ϑ.Q
  weight_zero := by simp [ϑ.weight_zero]
  automorphic := by sorry -- `IsAutomorphic` is multiplicative in the character: `∏` and `∏ᶠ` commute with `^ n`
  tamePart_eq_one w hw := by simp [ϑ.tamePart_eq_one w hw]
  star_notMem := ϑ.star_notMem
  coprime := ϑ.coprime

/-- An m-fold twist: `ψ_wⁿ ≠ 1` on `Q` for all `1 ≤ n ≤ m`. -/
structure MFoldTwist extends D.Twist where
  pow_ne_one : ∀ n ∈ D.LiftIndex, ∀ w ∈ Q, toAutChar.2 w ^ n ≠ 1

/-- The character `μ_j⁰ ϑ^j` of lift `j` of a chain. -/
abbrev chainChar (C : ChosenChars D) (ϑ : D.TameChar) (j : ℕ) : AutChar P D.towerExp :=
  D.liftChar C (ϑ.pow j) j

instance : One D.MFoldTwist := ⟨⟨1, fun _ _ w hw => absurd hw (Finset.notMem_empty w)⟩⟩
instance : Coe D.MFoldTwist D.Twist := ⟨MFoldTwist.toTwist⟩

/-- For `1 ≤ n ≤ m`, the power `ϑⁿ` of an m-fold twist is a twist. -/
def MFoldTwist.powTwist {D : Data P} (ϑ : D.MFoldTwist) (n : LiftIndex D) : D.Twist where
  toTameChar := ϑ.toTameChar.pow n
  tamePart_ne_one w hw := by
    simpa [TameChar.pow] using ϑ.pow_ne_one n n.property w hw

end New.Data
