import Lib.General.Analysis.MeanValueAndTaylor
import Lib.General.NumberTheory.SUnitsAndClassNumber

/-!
# The functions θ, x, y of a CM lattice and the sections of degree m

Model. Everything is explicit: `θ z = exp (-H(t,z)) σ (z + t) / σ t`, and identities between theta
functions are proved by Liouville (`New.eq_smul_sigma_sq`): the difference of the two sides has the
quasi-periods of `σ²` and a double zero at `0`, and one more zero at `t`. The sections of degree `m`
are spanned by monomials `θ^a σ^{2b} G^c` because these vanish to `m` different orders at `0` and the
space has dimension `m`.
-/

noncomputable section

section CurveTheta

open Complex PeriodPair ComplexConjugate Set

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {z : ℂ}

/-! ### The transformation rule of a section -/

lemma exp_nsmul_hermitianForm (n : ℕ) (l z : ℂ) :
    cexp ((n • C.hermitianForm) l z + (n • C.hermitianForm) l l / 2) =
      cexp (C.hermitianForm l z + C.hermitianForm l l / 2) ^ n := by
  rw [← Complex.exp_nat_mul]
  simp only [_root_.smul_apply, nsmul_eq_mul]
  congr 1
  ring

lemma mem_sections_iff {n : ℕ} {F : ℂ → ℂ} :
    F ∈ C.sections n ↔ Differentiable ℂ F ∧
      ∀ l ∈ C.Λ, ∀ z : ℂ, F (z + l) =
        (C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2)) ^ n * F z := by
  show (Differentiable ℂ F ∧ ∀ l ∈ C.Λ, ∀ z : ℂ, F (z + l) = (C.multiplier ^ n) l *
    cexp ((n • C.hermitianForm) l z + (n • C.hermitianForm) l l / 2) * F z) ↔ _
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ forall_congr' fun z ↦ ?_
  rw [Pi.pow_apply, exp_nsmul_hermitianForm, mul_pow]

lemma mul_mem_sections {m n : ℕ} {f g : ℂ → ℂ} (hf : f ∈ C.sections m) (hg : g ∈ C.sections n) :
    f * g ∈ C.sections (m + n) := by
  rw [mem_sections_iff] at hf hg ⊢
  refine ⟨hf.1.mul hg.1, fun l hl z ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hf.2 l hl z, hg.2 l hl z, pow_add]
  ring

lemma pow_mem_sections {m : ℕ} {f : ℂ → ℂ} (hf : f ∈ C.sections m) (k : ℕ) :
    f ^ k ∈ C.sections (m * k) := by
  rw [mem_sections_iff] at hf ⊢
  refine ⟨hf.1.pow k, fun l hl z ↦ ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, hf.2 l hl z, mul_pow, ← pow_mul]

/-! ### The multiplier and the function θ -/

instance isAppellHumbert_multiplier : IsAppellHumbert C.hermitianForm C.multiplier :=
  (isAppellHumbert_hermitianForm (L := C.periodPair)).mul_riemannPhase C.t

lemma multiplier_eq_neg_sigmaSign (hz : z ∈ C.Λ) :
    C.multiplier z = -sigmaSign C.periodPair (C.t + C.t + z) := by
  have h := (isAppellHumbert_hermitianForm (L := C.periodPair)).semicharacter
    (C.t + C.t) C.two_t_mem z hz
  have h_two : sigmaSign C.periodPair (C.t + C.t) = -1 := by
    rw [sigmaSign, if_neg]
    rw [show (C.t + C.t) / 2 = C.t by ring]
    exact C.t_notMem
  have h_phase : (C.hermitianForm.riemannPhase z C.t : ℂ) =
      cexp (Real.pi * I * C.hermitianForm.riemannForm z (C.t + C.t)) := by
    rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, map_add]
    congr 1
    push_cast
    ring
  rw [multiplier, h_phase, h, h_two]
  ring

lemma multiplier_mul_self {l : ℂ} (hl : l ∈ C.Λ) : C.multiplier l * C.multiplier l = 1 := by
  rw [C.multiplier_eq_neg_sigmaSign hl, neg_mul_neg, sigmaSign_mul_self]

lemma sigma_t_ne_zero : C.σ C.t ≠ 0 := mt sigma_eq_zero_iff.1 C.t_notMem

lemma θ_eq (z : ℂ) : C.θ z = cexp (-(C.hermitianForm C.t z)) * C.σ (z + C.t) / C.σ C.t := by
  simp only [θ, twistedTranslate, one_nsmul, thetaShift_apply, map_zero, zero_add]
  rw [neg_add, Complex.exp_add, mul_comm (cexp (-(C.hermitianForm C.t z))), mul_assoc,
    mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

lemma theta_mem : C.θ ∈ C.sections 1 := by
  have h := (isAppellHumbert_hermitianForm (L := C.periodPair)).thetaShift_mem
    sigma_mem_thetaSpace C.t
  have e : C.θ = (C.twistedTranslate 1 C.t C.σ 0)⁻¹ • C.hermitianForm.thetaShift C.t C.σ := by
    funext w
    rw [Pi.smul_apply, smul_eq_mul, θ, twistedTranslate, one_nsmul, div_eq_inv_mul]
  rw [sections, one_nsmul, pow_one, e]
  exact Submodule.smul_mem _ _ h

@[fun_prop]
lemma differentiable_theta : Differentiable ℂ C.θ := C.theta_mem.1

@[simp]
lemma theta_zero : C.θ 0 = 1 := by simp [θ_eq, C.sigma_t_ne_zero]

@[simp]
lemma theta_eq_zero_iff : C.θ z = 0 ↔ z + C.t ∈ C.Λ := by
  rw [θ_eq, div_eq_zero_iff, mul_eq_zero, sigma_eq_zero_iff]
  simp [Complex.exp_ne_zero, C.sigma_t_ne_zero]

lemma deriv_θ_ne_zero (hz : z + C.t ∈ C.Λ) : deriv C.θ z ≠ 0 := by
  have h1 : HasDerivAt (fun w : ℂ ↦ cexp (-(C.hermitianForm C.t w)))
      (cexp (-(C.hermitianForm C.t z)) * -(C.hermitianForm C.t 1)) z :=
    (C.hermitianForm C.t).hasDerivAt.neg.cexp
  have h2 : HasDerivAt (fun w : ℂ ↦ C.σ (w + C.t)) (deriv C.σ (z + C.t)) z :=
    (differentiable_sigma (z + C.t)).hasDerivAt.comp_add_const z C.t
  have key : HasDerivAt C.θ ((cexp (-(C.hermitianForm C.t z)) * -(C.hermitianForm C.t 1) *
      C.σ (z + C.t) + cexp (-(C.hermitianForm C.t z)) * deriv C.σ (z + C.t)) / C.σ C.t) z := by
    rw [funext C.θ_eq]
    exact (h1.mul h2).div_const _
  rw [key.deriv, sigma_eq_zero_iff.2 hz, mul_zero, zero_add]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (deriv_sigma_ne_zero hz))
    C.sigma_t_ne_zero

lemma twistedTranslate_theta_of_mem {l : ℂ} (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 l C.θ = C.multiplier l • C.θ := by
  have := thetaShift_of_mem C.theta_mem hl
  rwa [pow_one] at this

lemma mem_sections_iff_twistedTranslate {n : ℕ} {F : ℂ → ℂ} :
    F ∈ C.sections n ↔
      Differentiable ℂ F ∧
      ∀ l ∈ C.Λ, C.twistedTranslate n l F = C.multiplier l ^ n • F := by
  rw [mem_sections_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun l _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun z ↦ ?_
  rw [twistedTranslate, thetaShift_apply, Complex.exp_neg, exp_nsmul_hermitianForm,
    Pi.smul_apply, smul_eq_mul, mul_pow, inv_mul_eq_iff_eq_mul₀
    (pow_ne_zero n (Complex.exp_ne_zero _))]
  constructor <;> intro h <;> linear_combination h

lemma theta_add_of_mem {l : ℂ} (hl : l ∈ C.Λ) (w : ℂ) :
    C.θ (w + l) =
      C.multiplier l * cexp (C.hermitianForm l w + C.hermitianForm l l / 2) * C.θ w := by
  have := (C.mem_sections_iff.1 C.theta_mem).2 l hl w
  rwa [pow_one] at this

lemma twistedTranslate_theta_eq_neg_iff {l : ℂ} (hl : l ∈ C.Λ) :
    C.twistedTranslate 1 l C.θ = -C.θ ↔ l / 2 - C.t ∈ C.Λ := by
  have h_scalar : C.multiplier l • C.θ = -C.θ ↔ C.multiplier l = -1 := by
    constructor
    · intro h
      simpa using congrFun h 0
    · intro h
      rw [h, neg_one_smul]
  have h_sign (w : ℂ) : sigmaSign C.periodPair w = 1 ↔ w / 2 ∈ C.Λ := by
    unfold sigmaSign
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by norm_num) h
  rw [C.twistedTranslate_theta_of_mem hl, h_scalar, C.multiplier_eq_neg_sigmaSign hl, neg_inj,
    h_sign, show (C.t + C.t + l) / 2 = (l / 2 - C.t) + (C.t + C.t) by ring]
  exact add_mem_cancel_right C.two_t_mem

/-! ### Translation by the point `t` -/

lemma sigma_add_two_t (z : ℂ) :
    C.σ (z + (C.t + C.t)) =
      -cexp (2 * C.hermitianForm C.t z + 2 * C.hermitianForm C.t C.t) * C.σ z := by
  have h_sign : sigmaSign C.periodPair (C.t + C.t) = -1 := by
    rw [sigmaSign, if_neg]
    rw [show (C.t + C.t) / 2 = C.t by ring]
    exact C.t_notMem
  have e : C.hermitianForm (C.t + C.t) z + C.hermitianForm (C.t + C.t) (C.t + C.t) / 2 =
      2 * C.hermitianForm C.t z + 2 * C.hermitianForm C.t C.t := by
    simp only [map_add, _root_.add_apply]
    ring
  rw [sigma_add_of_mem_lattice C.two_t_mem, h_sign, e]
  ring

lemma sigma_add_t (z : ℂ) :
    C.σ (z + C.t) = cexp (C.hermitianForm C.t z) * C.σ C.t * C.θ z := by
  have := C.sigma_t_ne_zero
  rw [θ_eq, Complex.exp_neg]
  field_simp

lemma theta_add_t (z : ℂ) :
    C.σ C.t * C.θ (z + C.t) =
      -(cexp (C.hermitianForm C.t z) * cexp (C.hermitianForm C.t C.t)) * C.σ z := by
  have e : cexp (-(C.hermitianForm C.t z + C.hermitianForm C.t C.t)) *
      cexp (2 * C.hermitianForm C.t z + 2 * C.hermitianForm C.t C.t) =
      cexp (C.hermitianForm C.t z) * cexp (C.hermitianForm C.t C.t) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  rw [θ_eq, show z + C.t + C.t = z + (C.t + C.t) by ring, sigma_add_two_t,
    mul_div_cancel₀ _ C.sigma_t_ne_zero, map_add]
  linear_combination (-C.σ z) * e

@[simp]
lemma theta_neg (z : ℂ) : C.θ (-z) = C.θ z := by
  have e : 2 * C.hermitianForm C.t (z - C.t) + 2 * C.hermitianForm C.t C.t =
      C.hermitianForm C.t z + C.hermitianForm C.t z := by
    rw [map_sub]
    ring
  have hs : C.σ (z + C.t) =
      -(cexp (C.hermitianForm C.t z) * cexp (C.hermitianForm C.t z)) * C.σ (z - C.t) := by
    rw [show z + C.t = (z - C.t) + (C.t + C.t) by ring, sigma_add_two_t, e, Complex.exp_add]
  have hn : C.σ (-z + C.t) = -C.σ (z - C.t) := by
    rw [show -z + C.t = -(z - C.t) by ring]
    exact sigma_neg _
  rw [θ_eq, θ_eq, hs, hn, map_neg, neg_neg, Complex.exp_neg]
  have := Complex.exp_ne_zero (C.hermitianForm C.t z)
  field_simp

lemma theta_sq (hz : z ∉ C.Λ) : C.θ z ^ 2 = (℘[C.periodPair] z - ℘[C.periodPair] C.t) * C.σ z ^
  2 := by
  set p := ℘[C.periodPair] C.t with hp
  set P := C.periodPair.weierstrassPMulSq C.σ with hP
  set N : ℂ → ℂ := fun w ↦ C.θ w ^ 2 - P w + p * C.σ w ^ 2 with hN
  have hPmem : P ∈ (2 • C.hermitianForm).thetaSpace (sigmaSign C.periodPair ^ 2) :=
    weierstrassPMulSq_sigma_mem_thetaSpace
  have Pd : Differentiable ℂ P := hPmem.1
  have Nd : Differentiable ℂ N :=
    ((C.differentiable_theta.pow 2).sub Pd).add ((differentiable_sigma.pow 2).const_mul p)
  have rule (l : ℂ) (hl : l ∈ C.Λ) (w : ℂ) :
      N (w + l) = cexp (C.hermitianForm l w + C.hermitianForm l l / 2) ^ 2 * N w := by
    have hP' : P (w + l) =
        cexp (C.hermitianForm l w + C.hermitianForm l l / 2) ^ 2 * P w := by
      rw [hPmem.2 l hl w, exp_two_hermitianForm, Pi.pow_apply, sq (sigmaSign C.periodPair l),
        sigmaSign_mul_self, one_mul]
    simp only [hN]
    rw [C.theta_add_of_mem hl, hP', sigma_add_of_mem_lattice hl]
    linear_combination (cexp (C.hermitianForm l w + C.hermitianForm l l / 2) ^ 2 * C.θ w ^ 2) *
      C.multiplier_mul_self hl + (p * cexp (C.hermitianForm l w + C.hermitianForm l l / 2) ^ 2 *
      C.σ w ^ 2) * sigmaSign_mul_self C.periodPair l
  have h0 : N 0 = 0 := by
    have : P 0 = 1 := by
      rw [hP, weierstrassPMulSq_of_mem C.periodPair (zero_mem _), deriv_sigma_zero, one_pow]
    simp [hN, this]
  have even (w : ℂ) : N (-w) = N w := by
    have hPn : P (-w) = P w := weierstrassPMulSq_sigma_neg w
    simp only [hN, C.theta_neg, hPn, sigma_neg, neg_sq]
  obtain ⟨k, hk⟩ := eq_smul_sigma_sq Nd rule h0 (deriv_zero_of_even even)
  have hkw (w : ℂ) : N w = k * C.σ w ^ 2 := by rw [hk]; rfl
  have hPw (w : ℂ) (hw : w ∉ C.Λ) : P w = ℘[C.periodPair] w * C.σ w ^ 2 :=
    weierstrassPMulSq_of_notMem C.periodPair hw
  have hθt : C.θ C.t = 0 := C.theta_eq_zero_iff.2 C.two_t_mem
  have hk0 : k = 0 := by
    have := hkw C.t
    simp only [hN, hθt, hPw C.t C.t_notMem, ← hp] at this
    have hk' : k * C.σ C.t ^ 2 = 0 := by linear_combination -this
    exact (mul_eq_zero.1 hk').resolve_right (pow_ne_zero 2 C.sigma_t_ne_zero)
  have := hkw z
  simp only [hN, hk0, zero_mul, hPw z hz] at this
  linear_combination this

/-! ### The equation of the curve -/

lemma g₃_eq : C.g₃ = 4 * ℘[C.periodPair] C.t ^ 3 - C.g₂ * ℘[C.periodPair] C.t := by
  have h := C.periodPair.derivWeierstrassP_sq C.t C.t_notMem
  rw [(derivWeierstrassP_eq_zero_iff C.periodPair C.t_notMem).2 C.two_t_mem] at h
  linear_combination h

lemma disc_eq : C.g₂ ^ 3 - 27 * C.g₃ ^ 2 = C.a₁ ^ 4 - 64 := by
  rw [C.g₃_eq, C.g₂_eq]
  linear_combination -(C.a₁ ^ 2 + 12 * ℘[C.periodPair] C.t) * C.a₁_sq

lemma translatedX_add_of_mem (z : ℂ) {l : ℂ} (hl : l ∈ C.Λ) :
    C.translatedX (z + l) = C.translatedX z := by
  have h : ℘[C.periodPair] (z + C.t + l) = ℘[C.periodPair] (z + C.t) :=
    C.periodPair.weierstrassP_add_coe (z + C.t) ⟨l, hl⟩
  rw [translatedX, translatedX, add_right_comm, h]

lemma translatedX_neg (z : ℂ) : C.translatedX (-z) = C.translatedX z := by
  have h : ℘[C.periodPair] (-(z + C.t) + (C.t + C.t)) = ℘[C.periodPair] (-(z + C.t)) :=
    C.periodPair.weierstrassP_add_coe _ ⟨_, C.two_t_mem⟩
  rw [translatedX, translatedX, show -z + C.t = -(z + C.t) + (C.t + C.t) by ring, h,
    weierstrassP_neg]

@[simp]
lemma deriv_translatedX (z : ℂ) :
    deriv C.translatedX z = 2 * C.translatedY z + C.a₁ * C.translatedX z := by
  have e : C.translatedX = fun w ↦ ℘[C.periodPair] (w + C.t) - ℘[C.periodPair] C.t := rfl
  have h : deriv C.translatedX z = ℘'[C.periodPair] (z + C.t) := by
    rw [e, deriv_sub_const, deriv_comp_add_const, PeriodPair.deriv_weierstrassP]
  rw [h, translatedY]
  ring

lemma hasDerivAt_translatedX (hz : z + C.t ∉ C.Λ) :
    HasDerivAt C.translatedX (2 * C.translatedY z + C.a₁ * C.translatedX z) z := by
  have h : DifferentiableAt ℂ C.translatedX z :=
    (((analyticAt_weierstrassP C.periodPair hz).differentiableAt.hasDerivAt.comp_add_const z
      C.t).sub_const _).differentiableAt
  rw [← C.deriv_translatedX]
  exact h.hasDerivAt

lemma deriv_translatedY_eq (hz : z + C.t ∉ C.Λ) :
    deriv C.translatedY z = 1 + 3 * C.translatedX z ^ 2 - C.a₁ * C.translatedY z := by
  have h1 : HasDerivAt (fun w ↦ ℘'[C.periodPair] (w + C.t))
      (deriv ℘'[C.periodPair] (z + C.t)) z :=
    (analyticAt_derivWeierstrassP C.periodPair hz).differentiableAt.hasDerivAt.comp_add_const z C.t
  have key : HasDerivAt C.translatedY ((deriv ℘'[C.periodPair] (z + C.t) -
      C.a₁ * (2 * C.translatedY z + C.a₁ * C.translatedX z)) / 2) z :=
    (h1.sub ((C.hasDerivAt_translatedX hz).const_mul C.a₁)).div_const 2
  have hx : ℘[C.periodPair] (z + C.t) = C.translatedX z + ℘[C.periodPair] C.t := by
    simp [translatedX]
  rw [key.deriv, deriv_derivWeierstrassP C.periodPair hz, C.g₂_eq, hx]
  linear_combination (-(C.translatedX z) / 2) * C.a₁_sq

lemma weierstrass_equation (hz : z + C.t ∉ C.Λ) :
    C.translatedY z ^ 2 + C.a₁ * C.translatedX z * C.translatedY z =
      C.translatedX z ^ 3 + C.translatedX z := by
  have h := C.periodPair.derivWeierstrassP_sq (z + C.t) hz
  have hy : ℘'[C.periodPair] (z + C.t) = 2 * C.translatedY z + C.a₁ * C.translatedX z := by
    rw [translatedY]
    ring
  have hx : ℘[C.periodPair] (z + C.t) = C.translatedX z + ℘[C.periodPair] C.t := by
    simp [translatedX]
  rw [hy, hx, C.g₃_eq, C.g₂_eq] at h
  linear_combination (1 / 4 : ℂ) * h - (C.translatedX z ^ 2 / 4) * C.a₁_sq

lemma deriv_translatedX_sq (hz : z + C.t ∉ C.Λ) :
    deriv C.translatedX z ^ 2 =
      C.translatedX z * (4 * C.translatedX z ^ 2 + C.a₁ ^ 2 * C.translatedX z + 4) := by
  rw [deriv_translatedX]
  linear_combination 4 * C.weierstrass_equation hz

/-! ### σ, θ and x -/

/-- `σ(t)⁴ = exp (2 H(t,t))`, from the duplication formula differentiated at `t`. -/
lemma sigma_t_pow_four : C.σ C.t ^ 4 = cexp (2 * C.hermitianForm C.t C.t) := by
  have h_eq : deriv (fun w : ℂ ↦ C.σ (2 * w)) C.t =
      deriv (fun w : ℂ ↦ -℘'[C.periodPair] w * C.σ w ^ 4) C.t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [C.periodPair.isClosed_lattice.isOpen_compl.mem_nhds C.t_notMem] with w hw
    exact sigma_two_mul C.periodPair hw
  have hL : HasDerivAt (fun w : ℂ ↦ C.σ (2 * w)) (deriv C.σ (2 * C.t) * 2) C.t :=
    (differentiable_sigma (2 * C.t)).hasDerivAt.comp C.t
      (by simpa using (hasDerivAt_id C.t).const_mul (2 : ℂ))
  have hR : HasDerivAt (fun w : ℂ ↦ -℘'[C.periodPair] w * C.σ w ^ 4)
      (-(deriv ℘'[C.periodPair] C.t) * C.σ C.t ^ 4 +
        -℘'[C.periodPair] C.t * (((4 : ℕ) : ℂ) * C.σ C.t ^ (4 - 1) * deriv C.σ C.t)) C.t :=
    (analyticAt_derivWeierstrassP C.periodPair C.t_notMem).differentiableAt.hasDerivAt.neg.mul
      ((differentiable_sigma C.t).hasDerivAt.pow 4)
  have h_two : deriv C.σ (C.t + C.t) = -cexp (2 * C.hermitianForm C.t C.t) := by
    have e : HasDerivAt
        (fun w : ℂ ↦ -cexp (2 * C.hermitianForm C.t w + 2 * C.hermitianForm C.t C.t))
        (-(cexp (2 * C.hermitianForm C.t 0 + 2 * C.hermitianForm C.t C.t) *
          (2 * C.hermitianForm C.t 1))) 0 :=
      (((C.hermitianForm C.t).hasDerivAt.const_mul 2).add_const _).cexp.neg
    have h : deriv (fun w : ℂ ↦ C.σ (w + (C.t + C.t))) 0 = _ := by
      rw [funext C.sigma_add_two_t]
      exact (e.mul (differentiable_sigma (L := C.periodPair) 0).hasDerivAt).deriv
    rw [deriv_comp_add_const, zero_add] at h
    rw [h]
    simp
  have hP : deriv ℘'[C.periodPair] C.t = 2 := by
    rw [deriv_derivWeierstrassP C.periodPair C.t_notMem, C.g₂_eq]
    ring
  rw [hL.deriv, hR.deriv, (derivWeierstrassP_eq_zero_iff C.periodPair C.t_notMem).2 C.two_t_mem,
    neg_zero, zero_mul, add_zero, hP, two_mul C.t, h_two] at h_eq
  linear_combination (1 / 2 : ℂ) * h_eq

lemma sigma_sq_eq_translatedX_mul_theta_sq {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 := by
  have h : C.θ (z + C.t) ^ 2 = C.translatedX z * C.σ (z + C.t) ^ 2 := C.theta_sq hz
  have h4 : C.σ C.t ^ 4 = cexp (C.hermitianForm C.t C.t) ^ 2 := by
    rw [C.sigma_t_pow_four, two_mul, Complex.exp_add, sq]
  set e := cexp (C.hermitianForm C.t z) with he
  set f := cexp (C.hermitianForm C.t C.t) with hf
  refine mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (Complex.exp_ne_zero
    (C.hermitianForm C.t z)) (Complex.exp_ne_zero (C.hermitianForm C.t C.t)))) ?_
  rw [← he, ← hf]
  calc (e * f) ^ 2 * C.σ z ^ 2 = (C.σ C.t * C.θ (z + C.t)) ^ 2 := by
        rw [C.theta_add_t, ← he, ← hf]
        ring
    _ = C.σ C.t ^ 2 * (C.translatedX z * C.σ (z + C.t) ^ 2) := by rw [mul_pow, h]
    _ = C.translatedX z * e ^ 2 * C.θ z ^ 2 * C.σ C.t ^ 4 := by
        rw [C.sigma_add_t, ← he]
        ring
    _ = (e * f) ^ 2 * (C.translatedX z * C.θ z ^ 2) := by
        rw [h4]
        ring

lemma exists_mul_sigma_sq_eq_translatedX_mul_theta_sq :
    ∃ K : ℂ, ∀ z : ℂ, z + C.t ∉ C.Λ → K * C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 :=
  ⟨1, fun _ hz ↦ by rw [one_mul, C.sigma_sq_eq_translatedX_mul_theta_sq hz]⟩

lemma isOpen_setOf_add_t_notMem : IsOpen {w : ℂ | w + C.t ∉ C.Λ} :=
  C.periodPair.isClosed_lattice.isOpen_compl.preimage (continuous_add_const C.t)

lemma mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq {K : ℂ}
    (hK : ∀ w : ℂ, w + C.t ∉ C.Λ → K * C.σ w ^ 2 = C.translatedX w * C.θ w ^ 2)
    {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    K * (2 * C.σ z * deriv C.σ z) =
      (2 * C.translatedY z + C.a₁ * C.translatedX z) * C.θ z ^ 2 +
        C.translatedX z * (2 * C.θ z * deriv C.θ z) := by
  have h_eq : deriv (fun w ↦ K * C.σ w ^ 2) z =
      deriv (fun w ↦ C.translatedX w * C.θ w ^ 2) z := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [C.isOpen_setOf_add_t_notMem.mem_nhds hz] with w hw
    exact hK w hw
  have hL : HasDerivAt (fun w ↦ K * C.σ w ^ 2)
      (K * (((2 : ℕ) : ℂ) * C.σ z ^ (2 - 1) * deriv C.σ z)) z :=
    ((differentiable_sigma z).hasDerivAt.pow 2).const_mul K
  have hR : HasDerivAt (fun w ↦ C.translatedX w * C.θ w ^ 2)
      ((2 * C.translatedY z + C.a₁ * C.translatedX z) * C.θ z ^ 2 +
        C.translatedX z * (((2 : ℕ) : ℂ) * C.θ z ^ (2 - 1) * deriv C.θ z)) z :=
    (C.hasDerivAt_translatedX hz).mul ((C.differentiable_theta z).hasDerivAt.pow 2)
  rw [hL.deriv, hR.deriv] at h_eq
  simpa using h_eq

lemma translatedX_mul_translatedX_add_t {z : ℂ} (hz : z ∉ C.Λ) (hzt : z + C.t ∉ C.Λ) :
    C.translatedX z * C.translatedX (z + C.t) = 1 := by
  have a := C.sigma_sq_eq_translatedX_mul_theta_sq hzt
  have b : C.σ (z + C.t) ^ 2 = C.translatedX (z + C.t) * C.θ (z + C.t) ^ 2 := by
    refine C.sigma_sq_eq_translatedX_mul_theta_sq ?_
    rw [add_assoc]
    exact mt (add_mem_cancel_right C.two_t_mem).1 hz
  have h4 : C.σ C.t ^ 4 = cexp (C.hermitianForm C.t C.t) ^ 2 := by
    rw [C.sigma_t_pow_four, two_mul, Complex.exp_add, sq]
  have hθ : C.θ z ≠ 0 := mt C.theta_eq_zero_iff.1 hzt
  set e := cexp (C.hermitianForm C.t z) with he
  set f := cexp (C.hermitianForm C.t C.t) with hf
  have h_ne : (e * f) ^ 2 * C.θ z ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))
      (pow_ne_zero 2 hθ)
  refine mul_left_cancel₀ h_ne ?_
  rw [mul_one]
  calc (e * f) ^ 2 * C.θ z ^ 2 * (C.translatedX z * C.translatedX (z + C.t))
      = C.translatedX (z + C.t) * (e * f) ^ 2 * (C.translatedX z * C.θ z ^ 2) := by ring
    _ = C.translatedX (z + C.t) * (C.σ C.t * C.θ (z + C.t)) ^ 2 := by
        rw [← a, C.theta_add_t, ← he, ← hf]
        ring
    _ = C.σ C.t ^ 2 * (C.translatedX (z + C.t) * C.θ (z + C.t) ^ 2) := by ring
    _ = e ^ 2 * C.θ z ^ 2 * C.σ C.t ^ 4 := by
        rw [← b, C.sigma_add_t, ← he]
        ring
    _ = (e * f) ^ 2 * C.θ z ^ 2 := by
        rw [h4]
        ring

/-! ### The entire function `G = y θ³` -/

lemma translatedYThetaCube_eq_translatedY_mul_theta_cube {z : ℂ} (hz : z + C.t ∉ C.Λ) :
    C.translatedYThetaCube z = C.translatedY z * C.θ z ^ 3 := by
  have h := C.mul_sigma_mul_deriv_sigma_eq_of_mul_sigma_sq_eq (K := 1)
    (fun w hw ↦ by rw [one_mul, C.sigma_sq_eq_translatedX_mul_theta_sq hw]) hz
  have hs := C.sigma_sq_eq_translatedX_mul_theta_sq hz
  simp only [translatedYThetaCube, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  linear_combination (C.θ z / 2) * h -
    (deriv C.θ z + C.a₁ / 2 * C.θ z) * hs

lemma sigma_sq_eq_and_translatedYThetaCube_eq (z : ℂ) (hz : z + C.t ∉ C.Λ) :
    C.σ z ^ 2 = C.translatedX z * C.θ z ^ 2 ∧
      C.translatedYThetaCube z = C.translatedY z * C.θ z ^ 3 :=
  ⟨C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    C.translatedYThetaCube_eq_translatedY_mul_theta_cube hz⟩

lemma differentiable_deriv_of_entire {F : ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (deriv F) :=
  fun z ↦ (hF.analyticAt z).deriv.differentiableAt

@[fun_prop]
lemma differentiable_translatedYThetaCube : Differentiable ℂ C.translatedYThetaCube := by
  have hσ : Differentiable ℂ C.σ := differentiable_sigma
  have hθ := C.differentiable_theta
  exact hσ.mul (((differentiable_deriv_of_entire hσ).mul hθ).sub
    (hσ.mul ((differentiable_deriv_of_entire hθ).add (hθ.const_smul (C.a₁ / 2)))))

lemma translatedYThetaCube_sq_add (z : ℂ) :
    C.translatedYThetaCube z ^ 2 + C.a₁ * C.σ z ^ 2 * C.θ z * C.translatedYThetaCube z =
      C.σ z ^ 6 + C.σ z ^ 2 * C.θ z ^ 4 := by
  have hσ : Differentiable ℂ C.σ := differentiable_sigma
  have hG := C.differentiable_translatedYThetaCube
  have hθ := C.differentiable_theta
  refine C.periodPair.eq_of_eq_off_lattice C.t
    (f := fun w ↦ C.translatedYThetaCube w ^ 2 +
      C.a₁ * C.σ w ^ 2 * C.θ w * C.translatedYThetaCube w)
    (g := fun w ↦ C.σ w ^ 6 + C.σ w ^ 2 * C.θ w ^ 4)
    (by fun_prop) (by fun_prop) (fun w hw ↦ ?_) z
  simp only [C.translatedYThetaCube_eq_translatedY_mul_theta_cube hw]
  have hs := C.sigma_sq_eq_translatedX_mul_theta_sq hw
  rw [show C.σ w ^ 6 = (C.σ w ^ 2) ^ 3 by ring, hs]
  linear_combination C.θ w ^ 6 * C.weierstrass_equation hw

/-! ### The addition formula for θ -/

lemma theta_add_mul_theta_sub (hz : z + C.t ∉ C.Λ) (w : ℂ) :
    C.θ (z + w) * C.θ (z - w) = C.θ z ^ 2 * (C.θ w ^ 2 - C.translatedX z * C.σ w ^ 2) := by
  set x := C.translatedX z with hx
  set N : ℂ → ℂ := fun w ↦ C.θ (z + w) * C.θ (z - w) - C.θ z ^ 2 * C.θ w ^ 2 +
    C.θ z ^ 2 * x * C.σ w ^ 2 with hN
  have hθ := C.differentiable_theta
  have hσ : Differentiable ℂ C.σ := differentiable_sigma
  have Nd : Differentiable ℂ N := by
    rw [hN]
    fun_prop
  have hsub (u : ℂ) : C.θ (z - u) = C.θ (u - z) := by
    rw [← C.theta_neg (u - z), neg_sub]
  have rule (l : ℂ) (hl : l ∈ C.Λ) (u : ℂ) :
      N (u + l) = cexp (C.hermitianForm l u + C.hermitianForm l l / 2) ^ 2 * N u := by
    have e : cexp (C.hermitianForm l (z + u) + C.hermitianForm l l / 2) *
        cexp (C.hermitianForm l (u - z) + C.hermitianForm l l / 2) =
        cexp (C.hermitianForm l u + C.hermitianForm l l / 2) ^ 2 := by
      rw [sq, ← Complex.exp_add, ← Complex.exp_add, map_add, map_sub]
      congr 1
      ring
    have h1 : C.θ (z + (u + l)) = C.multiplier l *
        cexp (C.hermitianForm l (z + u) + C.hermitianForm l l / 2) * C.θ (z + u) := by
      rw [← add_assoc, C.theta_add_of_mem hl]
    have h2 : C.θ (z - (u + l)) = C.multiplier l *
        cexp (C.hermitianForm l (u - z) + C.hermitianForm l l / 2) * C.θ (z - u) := by
      rw [hsub, hsub u, show u + l - z = u - z + l by ring, C.theta_add_of_mem hl]
    simp only [hN]
    rw [h1, h2, C.theta_add_of_mem hl, sigma_add_of_mem_lattice hl]
    linear_combination (C.θ (z + u) * C.θ (z - u) * C.multiplier l ^ 2) * e +
      (cexp (C.hermitianForm l u + C.hermitianForm l l / 2) ^ 2 *
        (C.θ (z + u) * C.θ (z - u) - C.θ z ^ 2 * C.θ u ^ 2)) * C.multiplier_mul_self hl +
      (C.θ z ^ 2 * x * cexp (C.hermitianForm l u + C.hermitianForm l l / 2) ^ 2 * C.σ u ^ 2) *
        sigmaSign_mul_self C.periodPair l
  have h0 : N 0 = 0 := by
    simp [hN, sq]
  have even (u : ℂ) : N (-u) = N u := by
    simp only [hN, sub_neg_eq_add, ← sub_eq_add_neg, C.theta_neg, sigma_neg, neg_sq,
      mul_comm (C.θ (z - u))]
  obtain ⟨k, hk⟩ := eq_smul_sigma_sq Nd rule h0 (deriv_zero_of_even even)
  have hkw (u : ℂ) : N u = k * C.σ u ^ 2 := by rw [hk]; rfl
  have hk0 : k = 0 := by
    have hθt : C.θ C.t = 0 := C.theta_eq_zero_iff.2 C.two_t_mem
    have p1 : C.σ C.t * C.θ (z + C.t) =
        -(cexp (C.hermitianForm C.t z) * cexp (C.hermitianForm C.t C.t)) * C.σ z :=
      C.theta_add_t z
    have p2 : C.σ C.t * C.θ (z - C.t) =
        (cexp (C.hermitianForm C.t z))⁻¹ * cexp (C.hermitianForm C.t C.t) * C.σ z := by
      rw [hsub, show C.t - z = -z + C.t by ring, C.theta_add_t, map_neg, Complex.exp_neg,
        sigma_neg]
      ring
    have h4 : C.σ C.t ^ 4 = cexp (C.hermitianForm C.t C.t) ^ 2 := by
      rw [C.sigma_t_pow_four, two_mul, Complex.exp_add, sq]
    have hs : C.σ z ^ 2 = x * C.θ z ^ 2 := C.sigma_sq_eq_translatedX_mul_theta_sq hz
    have prod : C.σ C.t ^ 2 * (C.θ (z + C.t) * C.θ (z - C.t)) =
        -cexp (C.hermitianForm C.t C.t) ^ 2 * C.σ z ^ 2 := by
      have := Complex.exp_ne_zero (C.hermitianForm C.t z)
      calc C.σ C.t ^ 2 * (C.θ (z + C.t) * C.θ (z - C.t))
          = (C.σ C.t * C.θ (z + C.t)) * (C.σ C.t * C.θ (z - C.t)) := by ring
        _ = _ := by
          rw [p1, p2]
          field_simp
          all_goals ring
    have hNt : N C.t = 0 := by
      refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 C.sigma_t_ne_zero)
      simp only [hN, hθt]
      linear_combination prod - (C.σ C.t ^ 4) * hs + (C.σ z ^ 2) * h4
    rw [hkw] at hNt
    exact (mul_eq_zero.1 hNt).resolve_right (pow_ne_zero 2 C.sigma_t_ne_zero)
  have := hkw w
  simp only [hN, hk0, zero_mul] at this
  linear_combination this

/-! ### Behaviour at `0` -/

@[fun_prop]
lemma analyticAt_translatedX_zero : AnalyticAt ℂ C.translatedX 0 := by
  have h : AnalyticAt ℂ (fun w ↦ ℘[C.periodPair] (w + C.t)) 0 :=
    (analyticAt_weierstrassP C.periodPair C.t_notMem).comp_of_eq
      (analyticAt_id.add analyticAt_const) (zero_add _)
  exact h.sub analyticAt_const

@[fun_prop]
lemma analyticAt_translatedY_zero : AnalyticAt ℂ C.translatedY 0 := by
  have h : AnalyticAt ℂ (fun w ↦ ℘'[C.periodPair] (w + C.t)) 0 :=
    (analyticAt_derivWeierstrassP C.periodPair C.t_notMem).comp_of_eq
      (analyticAt_id.add analyticAt_const) (zero_add _)
  exact (h.sub (analyticAt_const.mul C.analyticAt_translatedX_zero)).div analyticAt_const
    two_ne_zero

@[simp]
lemma deriv_translatedY_zero : deriv C.translatedY 0 = 1 := by
  have h0 : (0 : ℂ) + C.t ∉ C.Λ := by simpa using C.t_notMem
  have hx : C.translatedX 0 = 0 := by simp [translatedX]
  rw [C.deriv_translatedY_eq h0, hx, C.translatedY_zero]
  ring

/-! ### Isogenies -/

lemma hermitianForm_mul_of_isIsogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (u v : ℂ) :
    C'.hermitianForm (a * u) (a * v) = N * C.hermitianForm u v := by
  have hA : (C.area : ℂ) ≠ 0 := by exact_mod_cast (area_pos C.periodPair).ne'
  have hA' : (C'.area : ℂ) ≠ 0 := by exact_mod_cast (area_pos C'.periodPair).ne'
  have key : a * conj a / C'.area = N / C.area := by
    rw [div_eq_div_iff hA' hA]
    exact h_isog.2
  rw [hermitianForm_apply, hermitianForm_apply, map_mul]
  calc Real.pi / (C'.area : ℂ) * (a * v * (conj a * conj u))
      = Real.pi * (v * conj u) * (a * conj a / C'.area) := by ring
    _ = Real.pi * (v * conj u) * (N / C.area) := by rw [key]
    _ = N * (Real.pi / C.area * (v * conj u)) := by ring

lemma riemannForm_mul_of_isIsogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (u v : ℂ) :
    C'.hermitianForm.riemannForm (a * u) (a * v) = N * C.hermitianForm.riemannForm u v := by
  rw [riemannForm_def, riemannForm_def, C.hermitianForm_mul_of_isIsogeny h_isog,
    C.hermitianForm_mul_of_isIsogeny h_isog, ← mul_sub, ← Complex.ofReal_natCast,
    Complex.im_ofReal_mul, mul_div_assoc]

lemma twistedTranslate_comp_isogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) (n : ℕ) (G : ℂ → ℂ) (u : ℂ) :
    C.twistedTranslate (n * N) u (fun z : ℂ ↦ G (a * z)) =
      fun z : ℂ ↦ C'.twistedTranslate n (a * u) G (a * z) := by
  funext w
  simp only [twistedTranslate, thetaShift_apply, _root_.smul_apply, nsmul_eq_mul,
    C.hermitianForm_mul_of_isIsogeny h_isog]
  rw [mul_add a w u]
  congr 2
  push_cast
  ring

/-! ### Primes `d ≡ 7 mod 8` -/

variable [PrimeSevenModEight d]

/-- For `a = ω` or `ω̄`: `a` and `ā = 1 - a` are integers of the field and `a ā` is even. -/
lemma quadGen_choice {a : ℂ} (ha : a = quadGen d ∨ a = conj (quadGen d)) :
    a ∈ quadInt d ∧ conj a ∈ quadInt d ∧ a * conj a = 2 * ((d / 8 + 1 : ℕ) : ℂ) := by
  have hsq : (I * (√(d : ℝ) : ℂ)) ^ 2 = -(d : ℂ) := by
    rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg d), neg_one_mul,
      ofReal_natCast]
  have hd : d + 1 = 8 * (d / 8 + 1) := by
    have := PrimeSevenModEight.mod_eight (d := d)
    omega
  have hdC : (d : ℂ) + 1 = 8 * ((d / 8 + 1 : ℕ) : ℂ) := by exact_mod_cast hd
  have hnorm : quadGen d * conj (quadGen d) = 2 * ((d / 8 + 1 : ℕ) : ℂ) := by
    have e : quadGen d * (1 - quadGen d) = (1 - (I * (√(d : ℝ) : ℂ)) ^ 2) / 4 := by
      rw [quadGen]
      ring
    rw [conj_quadGen, e, hsq]
    linear_combination (1 / 4 : ℂ) * hdC
  have hω : quadGen d ∈ quadInt d := quadGen_mem_quadInt
  rcases ha with rfl | rfl
  · exact ⟨hω, conj_mem_quadInt hω, hnorm⟩
  · refine ⟨conj_mem_quadInt hω, ?_, ?_⟩
    · rwa [Complex.conj_conj]
    · rw [Complex.conj_conj, mul_comm]
      exact hnorm

lemma conj_mul_t_notMem {a : ℂ} (ha : a = quadGen d ∨ a = conj (quadGen d)) :
    conj a * C.t ∉ C.Λ := by
  rcases ha with rfl | rfl
  · exact C.quadGen_mul_t_notMem.2
  · rw [Complex.conj_conj]
    exact C.quadGen_mul_t_notMem.1

lemma multiplier_quadGen_mul {a : ℂ} (ha : a = quadGen d ∨ a = conj (quadGen d)) (hz : z ∈ C.Λ) :
    C.multiplier (a * z) = 1 := by
  obtain ⟨hint, hint', hnorm⟩ := quadGen_choice ha
  have haz : a * z ∈ C.Λ := C.mul_mem_of_quadInt hint hz
  have h_notMem : (C.t + C.t + a * z) / 2 ∉ C.lattice := by
    intro h
    refine C.conj_mul_t_notMem ha ?_
    have e : conj a * C.t =
        conj a * ((C.t + C.t + a * z) / 2) - (d / 8 + 1 : ℕ) • z := by
      rw [nsmul_eq_mul]
      linear_combination (-z / 2) * hnorm
    rw [e]
    exact sub_mem (C.mul_mem_of_quadInt hint' h) (nsmul_mem hz _)
  rw [C.multiplier_eq_neg_sigmaSign haz, sigmaSign, if_neg h_notMem, neg_neg]

/-- Of the classes of order two modulo the lattice, if `p` and `q` are nonzero and distinct then
every nonzero class `t` is `p`, `q` or `p + q`. -/
lemma two_torsion_cases (L : PeriodPair) {p q t : ℂ} (hp : p + p ∈ L.lattice)
    (hq : q + q ∈ L.lattice) (ht : t + t ∈ L.lattice) (hp0 : p ∉ L.lattice)
    (hq0 : q ∉ L.lattice) (hpq : p - q ∉ L.lattice) (ht0 : t ∉ L.lattice) :
    t - p ∈ L.lattice ∨ t - q ∈ L.lattice ∨ t - p - q ∈ L.lattice := by
  have coords (u : ℂ) (hu : u + u ∈ L.lattice) :
      ∃ m n : ℤ, u = (m * L.ω₁ + n * L.ω₂) / 2 := by
    obtain ⟨m, n, h⟩ := L.mem_lattice.1 hu
    exact ⟨m, n, by linear_combination (-1 / 2 : ℂ) * h⟩
  obtain ⟨m1, n1, rfl⟩ := coords p hp
  obtain ⟨m2, n2, rfl⟩ := coords q hq
  obtain ⟨m3, n3, rfl⟩ := coords t ht
  have e (a b c e : ℤ) : ((a : ℂ) * L.ω₁ + b * L.ω₂) / 2 - (c * L.ω₁ + e * L.ω₂) / 2 =
      (((a - c : ℤ) : ℂ) * L.ω₁ + ((b - e : ℤ) : ℂ) * L.ω₂) / 2 := by
    push_cast
    ring
  simp only [e, half_mem_lattice_iff_even L, Int.even_sub] at hp0 hq0 hpq ht0 ⊢
  by_cases h1 : Even m1 <;> by_cases h2 : Even n1 <;> by_cases h3 : Even m2 <;>
    by_cases h4 : Even n2 <;> by_cases h5 : Even m3 <;> by_cases h6 : Even n3 <;>
    simp_all

lemma mul_mem_or_mul_sub_t_mem (hz_quadGen : z = quadGen d ∨ z = conj (quadGen d)) (x : ℂ)
    (hx : x + x ∈ C.Λ) : z * x ∈ C.Λ ∨ z * (x - C.t) ∈ C.Λ := by
  obtain ⟨hint, hint', hnorm⟩ := quadGen_choice hz_quadGen
  have hzt : z * C.t ∉ C.Λ := by
    rcases hz_quadGen with rfl | rfl
    · exact C.quadGen_mul_t_notMem.1
    · exact C.quadGen_mul_t_notMem.2
  by_contra! ⟨hzx, hzxt⟩
  have two (y : ℂ) (hy : y + y ∈ C.Λ) : z * y + z * y ∈ C.Λ := by
    rw [← mul_add]
    exact C.mul_mem_of_quadInt hint hy
  have back (y : ℂ) (hy : y + y ∈ C.Λ) : conj z * (z * y) ∈ C.Λ := by
    have e : conj z * (z * y) = (d / 8 + 1 : ℕ) • (y + y) := by
      rw [nsmul_eq_mul]
      linear_combination y * hnorm
    rw [e]
    exact nsmul_mem hy _
  have stable (u : ℂ) (hu : u ∈ C.Λ) : conj z * u ∈ C.Λ := C.mul_mem_of_quadInt hint' hu
  refine C.conj_mul_t_notMem hz_quadGen ?_
  rcases two_torsion_cases C.periodPair (two x hx) (two C.t C.two_t_mem) C.two_t_mem hzx hzt
    (by rwa [← mul_sub]) C.t_notMem with h | h | h
  · have := add_mem (stable _ h) (back x hx)
    rwa [← mul_add, sub_add_cancel] at this
  · have := add_mem (stable _ h) (back C.t C.two_t_mem)
    rwa [← mul_add, sub_add_cancel] at this
  · have := add_mem (add_mem (stable _ h) (back x hx)) (back C.t C.two_t_mem)
    rwa [← mul_add, ← mul_add,
      show C.t - z * x - z * C.t + z * x + z * C.t = C.t by ring] at this

lemma multiplier_eq_canonicalMultiplier (hz : z ∈ C.Λ) :
    C.multiplier z = ThetaTori.canonicalMultiplier C.hermitianForm (conj (quadGen d) • 1) z := by
  have hbar : conj (quadGen d) * z ∈ C.Λ :=
    C.mul_mem_of_quadInt (conj_mem_quadInt quadGen_mem_quadInt) hz
  have h := C.isAppellHumbert_multiplier.semicharacter z hz _ (neg_mem hbar)
  have e1 : z + -(conj (quadGen d) * z) = quadGen d * z := by
    rw [conj_quadGen]
    ring
  have e2 : -(conj (quadGen d) * z) = conj (quadGen d) * -z := by ring
  have h1 : C.multiplier (quadGen d * z) = 1 := C.multiplier_quadGen_mul (.inl rfl) hz
  have h2 : C.multiplier (conj (quadGen d) * -z) = 1 :=
    C.multiplier_quadGen_mul (.inr rfl) (neg_mem hz)
  have e3 : C.hermitianForm.riemannForm (-(conj (quadGen d) * z)) z =
      -C.hermitianForm.riemannForm (conj (quadGen d) * z) z := by
    rw [map_neg, LinearMap.neg_apply]
  rw [e1, h1, e3, e2, h2, mul_one, ofReal_neg, mul_neg, Complex.exp_neg,
    eq_mul_inv_iff_mul_eq₀ (Complex.exp_ne_zero _), one_mul] at h
  rw [← h]
  rfl

theorem exists_int_twistedTranslate_theta_eq_neg_one_zpow {l : ℂ} (hl : l ∈ C.Λ) :
    ∃ n : ℤ, (n : ℝ) = ‖l‖ ^ 2 * √(d : ℝ) / (2 * C.area) ∧
      C.twistedTranslate 1 l C.θ = (-1 : ℂ) ^ n • C.θ := by
  have hbar : conj (quadGen d) * l ∈ C.Λ :=
    C.mul_mem_of_quadInt (conj_mem_quadInt quadGen_mem_quadInt) hl
  obtain ⟨n, hn⟩ :=
    (isAppellHumbert_hermitianForm (L := C.periodPair)).le_dualLattice hbar l hl
  have hval : C.hermitianForm.riemannForm (conj (quadGen d) * l) l =
      ‖l‖ ^ 2 * √(d : ℝ) / (2 * C.area) := by
    have e : conj (conj (quadGen d) * l) * l = quadGen d * ((‖l‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, Complex.conj_conj, mul_assoc, Complex.conj_mul', ofReal_pow]
    have him : (quadGen d).im = √(d : ℝ) / 2 := by simp [quadGen]
    rw [riemannForm_hermitianForm C.periodPair, e, Complex.im_mul_ofReal, him]
    ring
  refine ⟨n, hn.symm.trans hval, ?_⟩
  have h_mult : C.multiplier l = (-1 : ℂ) ^ n := by
    rw [C.multiplier_eq_canonicalMultiplier hl]
    show cexp (Real.pi * I * C.hermitianForm.riemannForm (conj (quadGen d) * l) l) = _
    rw [hn, ofReal_intCast, mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [C.twistedTranslate_theta_of_mem hl, h_mult]

lemma multiplier_mul_of_isIsogeny {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) {l : ℂ} (hl : l ∈ C.Λ) :
    C'.multiplier (a * l) = C.multiplier l ^ N := by
  rw [C'.multiplier_eq_canonicalMultiplier (h_isog.1 l hl),
    C.multiplier_eq_canonicalMultiplier hl]
  show cexp (Real.pi * I * C'.hermitianForm.riemannForm (conj (quadGen d) * (a * l)) (a * l)) =
    cexp (Real.pi * I * C.hermitianForm.riemannForm (conj (quadGen d) * l) l) ^ N
  rw [mul_left_comm (conj (quadGen d)) a l, C.riemannForm_mul_of_isIsogeny h_isog,
    ← Complex.exp_nat_mul, ofReal_mul, ofReal_natCast, mul_left_comm]

lemma comp_mul_mem_sections {C' : CMLattice d} {a : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C'.periodPair a N) {k : ℕ} {g : ℂ → ℂ} (hg : g ∈ C'.sections k) :
    (fun z : ℂ ↦ g (a * z)) ∈ C.sections (k * N) := by
  rw [mem_sections_iff] at hg ⊢
  have hgd := hg.1
  refine ⟨by fun_prop, fun l hl w ↦ ?_⟩
  have e : cexp (C'.hermitianForm (a * l) (a * w) + C'.hermitianForm (a * l) (a * l) / 2) =
      cexp (C.hermitianForm l w + C.hermitianForm l l / 2) ^ N := by
    rw [C.hermitianForm_mul_of_isIsogeny h_isog, C.hermitianForm_mul_of_isIsogeny h_isog,
      ← Complex.exp_nat_mul]
    congr 1
    ring
  rw [mul_add, hg.2 _ (h_isog.1 l hl), C.multiplier_mul_of_isIsogeny h_isog hl, e, ← mul_pow,
    ← pow_mul, mul_comm N k]

end New.CMLattice

end CurveTheta

namespace New.CMLattice

open Submodule Complex ComplexConjugate Function IsAppellHumbert

variable {d : ℕ} (C : CMLattice d)

lemma deriv_add_of_mem_sections {n : ℕ} {F : ℂ → ℂ} (hF : F ∈ C.sections n) {l z : ℂ}
    (hl : l ∈ C.Λ) (hz : F z = 0) :
    deriv F (z + l) =
      (C.multiplier l * cexp (C.hermitianForm l z + C.hermitianForm l l / 2)) ^ n * deriv F z := by
  rw [mem_sections_iff] at hF
  have h : DifferentiableAt ℂ (fun w : ℂ ↦
      (C.multiplier l * cexp (C.hermitianForm l w + C.hermitianForm l l / 2)) ^ n) z :=
    (((((C.hermitianForm l).differentiableAt.add_const _).cexp).const_mul _).pow n)
  rw [← deriv_comp_add_const, funext (hF.2 l hl), deriv_fun_mul h (hF.1 z), hz, mul_zero,
    zero_add]

@[simp]
abbrev monomialDeg (x : ℕ × ℕ × ℕ) : ℕ := x.1 + x.2.1 * 2 + x.2.2 * 3

/-- The monomial θ^a·(σ²)^b·G^c of a triple of exponents (a, b, c).
Here σ is the sigma function of the lattice and G = `New.CMLattice.translatedYThetaCube` is the
entire function equal to yθ³ off t + Λ. The factors θ, σ², G are sections of degree 1, 2, 3. -/
@[local simp]
noncomputable def monomialSection (x : ℕ × ℕ × ℕ) : ℂ → ℂ :=
  C.θ ^ x.1 * ((C.σ ^ 2) ^ x.2.1 * C.translatedYThetaCube ^ x.2.2)

@[fun_prop]
lemma differentiable_monomialSection (e : ℕ × ℕ × ℕ) : Differentiable ℂ (C.monomialSection e) := by
  have hσ : Differentiable ℂ C.σ := differentiable_sigma
  exact (C.differentiable_theta.pow _).mul
    (((hσ.pow 2).pow _).mul (C.differentiable_translatedYThetaCube.pow _))

lemma monomialSection_eq (e : ℕ × ℕ × ℕ) (z : ℂ) (hz : z + C.t ∉ C.Λ) :
    C.monomialSection e z =
      C.θ z ^ monomialDeg e * (C.translatedX z ^ e.2.1 * C.translatedY z ^ e.2.2) := by
  simp only [monomialSection, monomialDeg, Pi.mul_apply, Pi.pow_apply]
  rw [C.sigma_sq_eq_translatedX_mul_theta_sq hz,
    C.translatedYThetaCube_eq_translatedY_mul_theta_cube hz]
  ring

lemma sigma_sq_mem_sections : C.σ ^ 2 ∈ C.sections 2 := by
  rw [mem_sections_iff]
  have hσ : Differentiable ℂ C.σ := differentiable_sigma
  refine ⟨hσ.pow 2, fun l hl z ↦ ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, sigma_add_of_mem_lattice hl]
  linear_combination (cexp (C.hermitianForm l z + C.hermitianForm l l / 2) ^ 2 * C.σ z ^ 2) *
    (sigmaSign_mul_self C.periodPair l - C.multiplier_mul_self hl)

lemma translatedYThetaCube_mem_sections : C.translatedYThetaCube ∈ C.sections 3 := by
  rw [mem_sections_iff]
  have hG := C.differentiable_translatedYThetaCube
  refine ⟨hG, fun l hl z ↦ ?_⟩
  refine C.periodPair.eq_of_eq_off_lattice C.t
    (f := fun w ↦ C.translatedYThetaCube (w + l))
    (g := fun w ↦ (C.multiplier l * cexp (C.hermitianForm l w + C.hermitianForm l l / 2)) ^ 3 *
      C.translatedYThetaCube w)
    (by fun_prop) (by fun_prop) (fun w hw ↦ ?_) z
  have hwl : w + l + C.t ∉ C.Λ := by
    rw [add_right_comm]
    exact mt (add_mem_cancel_right hl).1 hw
  have hy : C.translatedY (w + l) = C.translatedY w := by
    have h : ℘'[C.periodPair] (w + C.t + l) = ℘'[C.periodPair] (w + C.t) :=
      C.periodPair.derivWeierstrassP_add_coe (w + C.t) ⟨l, hl⟩
    rw [translatedY, translatedY, C.translatedX_add_of_mem w hl, add_right_comm, h]
  rw [C.translatedYThetaCube_eq_translatedY_mul_theta_cube hwl,
    C.translatedYThetaCube_eq_translatedY_mul_theta_cube hw, hy, C.theta_add_of_mem hl]
  ring

lemma monomialSection_mem (e : ℕ × ℕ × ℕ) : C.monomialSection e ∈ C.sections (monomialDeg e) := by
  have h := C.mul_mem_sections (C.pow_mem_sections C.theta_mem e.1)
    (C.mul_mem_sections (C.pow_mem_sections C.sigma_sq_mem_sections e.2.1)
      (C.pow_mem_sections C.translatedYThetaCube_mem_sections e.2.2))
  have hdeg : monomialDeg e = 1 * e.1 + (2 * e.2.1 + 3 * e.2.2) := by
    simp only [monomialDeg]
    omega
  rw [hdeg]
  exact h

lemma sections_zero_le_const : C.sections 0 ≤ 1 := by
  intro F hF
  rw [mem_sections_iff] at hF
  have per (w : ℂ) (l : ℂ) (hl : l ∈ C.lattice) : F (w + l) = F w := by
    rw [hF.2 l hl w, pow_zero, one_mul]
  exact Submodule.mem_one.2
    ⟨F 0, funext fun w ↦ (C.periodPair.eq_apply_zero_of_periodic F hF.1 per w).symm⟩

lemma deriv_twistedTranslate_theta_comp_mul_ne_zero (u : ℂ) {a z : ℂ} (ha : a ≠ 0)
    (hz : C.twistedTranslate 1 u C.θ (a * z) = 0) :
    deriv (fun w : ℂ ↦ C.twistedTranslate 1 u C.θ (a * w)) z ≠ 0 := by
  have h0 : C.θ (a * z + u) = 0 := by
    rw [twistedTranslate, thetaShift_apply] at hz
    exact (mul_eq_zero.1 hz).resolve_left (Complex.exp_ne_zero _)
  set E : ℂ → ℂ := fun w ↦ cexp (-((1 • C.hermitianForm) u (a * w) +
    (1 • C.hermitianForm) u u / 2)) with hE
  have hEd : DifferentiableAt ℂ E z := by
    rw [hE]
    fun_prop
  have hin : HasDerivAt (fun w : ℂ ↦ a * w + u) a z := by
    simpa using ((hasDerivAt_id z).const_mul a).add_const u
  have hθ : HasDerivAt (fun w : ℂ ↦ C.θ (a * w + u)) (deriv C.θ (a * z + u) * a) z :=
    (C.differentiable_theta _).hasDerivAt.comp z hin
  have key : HasDerivAt (fun w : ℂ ↦ C.twistedTranslate 1 u C.θ (a * w))
      (deriv E z * C.θ (a * z + u) + E z * (deriv C.θ (a * z + u) * a)) z :=
    hEd.hasDerivAt.mul hθ
  rw [key.deriv, h0, mul_zero, zero_add]
  exact mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (C.deriv_θ_ne_zero (C.theta_eq_zero_iff.1 h0)) ha)

lemma differentiable_ite_deriv_div_deriv {f g : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hg : Differentiable ℂ g) (h_simple : ∀ z : ℂ, g z = 0 → deriv g z ≠ 0)
    (h_zero : ∀ z : ℂ, g z = 0 → f z = 0) :
    Differentiable ℂ fun z : ℂ ↦ if g z = 0 then deriv f z / deriv g z else f z / g z := by
  set Q : ℂ → ℂ := fun z ↦ if g z = 0 then deriv f z / deriv g z else f z / g z with hQ
  have off (w : ℂ) (hw : g w ≠ 0) : DifferentiableAt ℂ Q w := by
    refine ((hf w).div (hg w) hw).congr_of_eventuallyEq ?_
    filter_upwards [(hg w).continuousAt.eventually_ne hw] with x hx
    simp [hQ, hx]
  intro z
  by_cases hz : g z = 0
  swap
  · exact off z hz
  have punct : ∀ᶠ w in nhdsWithin z {z}ᶜ, g w ≠ 0 :=
    (hg z).hasDerivAt.eventually_ne (h_simple z hz)
  refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    (punct.mono off) (continuousWithinAt_compl_self.1 ?_)).differentiableAt
  show Filter.Tendsto Q (nhdsWithin z {z}ᶜ) (nhds (Q z))
  have hQz : Q z = deriv f z / deriv g z := by simp [hQ, hz]
  have h := (hasDerivAt_iff_tendsto_slope.1 (hf z).hasDerivAt).div
    (hasDerivAt_iff_tendsto_slope.1 (hg z).hasDerivAt) (h_simple z hz)
  rw [hQz]
  refine h.congr' ?_
  filter_upwards [punct, self_mem_nhdsWithin] with w hw hne
  have hwz : w - z ≠ 0 := sub_ne_zero.2 hne
  simp only [hQ, Pi.div_apply, slope_def_field, hz, h_zero z hz, sub_zero, if_neg hw]
  rw [div_div_div_cancel_right₀ hwz]

lemma exists_mul_eq_of_mem_sections {e : ℕ} (D : CMLattice e) (u : ℂ) {m k : ℕ}
    {S : Submodule ℂ (ℂ → ℂ)} {f g : ℂ → ℂ} {a : ℂ} (hS : C.sections k ≤ S) (hg : g ∈ C.sections m)
    (hf : f ∈ C.sections (m + k)) (ha : a ≠ 0)
    (hg_eq : g = fun z : ℂ ↦ D.twistedTranslate 1 u D.θ (a * z))
    (h_zero : ∀ z : ℂ, g z = 0 → f z = 0) : ∃ c ∈ S, c * g = f := by
  rw [mem_sections_iff] at hg hf
  have h_simple (z : ℂ) (hz : g z = 0) : deriv g z ≠ 0 := by
    subst hg_eq
    exact D.deriv_twistedTranslate_theta_comp_mul_ne_zero u ha hz
  set c : ℂ → ℂ := fun z ↦ if g z = 0 then deriv f z / deriv g z else f z / g z with hc
  have hcd : Differentiable ℂ c :=
    differentiable_ite_deriv_div_deriv hf.1 hg.1 h_simple h_zero
  have hcg : c * g = f := by
    funext z
    by_cases hz : g z = 0
    · rw [Pi.mul_apply, hz, mul_zero, h_zero z hz]
    · rw [Pi.mul_apply, hc]
      simp only [if_neg hz]
      exact div_mul_cancel₀ _ hz
  have hmul (z : ℂ) : c z * g z = f z := congrFun hcg z
  -- the zeros of `g` form a countable set
  have h_count : {z : ℂ | g z = 0}.Countable := by
    have : Countable D.periodPair.lattice := D.periodPair.latticeEquivProd.toEquiv.injective.countable
    have h_inj : Injective fun z : ℂ ↦ a * z + u + D.t :=
      (add_left_injective D.t).comp ((add_left_injective u).comp (mul_right_injective₀ ha))
    refine ((Set.to_countable (D.periodPair.lattice : Set ℂ)).preimage h_inj).mono fun z hz ↦ ?_
    have h0 : D.twistedTranslate 1 u D.θ (a * z) = 0 := by
      rw [hg_eq] at hz
      exact hz
    rw [twistedTranslate, thetaShift_apply] at h0
    exact D.theta_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (Complex.exp_ne_zero _))
  refine ⟨c, hS (C.mem_sections_iff.2 ⟨hcd, fun l hl z ↦ ?_⟩), hcg⟩
  have hgd := hg.1
  refine congrFun (Continuous.ext_on (h_count.dense_compl ℝ)
    (f := fun w ↦ c (w + l))
    (g := fun w ↦ (C.multiplier l * cexp (C.hermitianForm l w + C.hermitianForm l l / 2)) ^ k *
      c w) (hcd.continuous.comp (continuous_add_const l))
    (by
      have := hcd.continuous
      fun_prop) fun w hw ↦ ?_) z
  set j := C.multiplier l * cexp (C.hermitianForm l w + C.hermitianForm l l / 2) with hj
  have hj0 : j ≠ 0 :=
    mul_ne_zero (C.isAppellHumbert_multiplier.ne_zero hl) (Complex.exp_ne_zero _)
  have hgw : g w ≠ 0 := hw
  have hgl : g (w + l) = j ^ m * g w := hg.2 l hl w
  have hfl : f (w + l) = j ^ (m + k) * f w := hf.2 l hl w
  refine mul_right_cancel₀ (b := g (w + l)) ?_ ?_
  · rw [hgl]
    exact mul_ne_zero (pow_ne_zero m hj0) hgw
  · show c (w + l) * g (w + l) = j ^ k * c w * g (w + l)
    rw [hmul, hfl, hgl, ← hmul w, pow_add]
    ring

lemma monomialSection_neg_t_ne_zero (b c : ℕ) : C.monomialSection (0, b, c) (-C.t) ≠ 0 := by
  have hσ : C.σ (-C.t) ≠ 0 := by
    rw [sigma_neg]
    exact neg_ne_zero.2 C.sigma_t_ne_zero
  have hmem : -C.t + C.t ∈ C.Λ := by simp
  have hθ : C.θ (-C.t) = 0 := C.theta_eq_zero_iff.2 hmem
  have hG : C.translatedYThetaCube (-C.t) ≠ 0 := by
    have e : C.translatedYThetaCube (-C.t) = -(C.σ (-C.t) * C.σ (-C.t) * deriv C.θ (-C.t)) := by
      simp only [translatedYThetaCube, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, hθ]
      ring
    rw [e]
    exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hσ hσ) (C.deriv_θ_ne_zero hmem))
  simp only [monomialSection, Pi.mul_apply, Pi.pow_apply, pow_zero, one_mul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hσ)) (pow_ne_zero _ hG)

def spanningExponents (m : ℕ) : Set (ℕ × ℕ × ℕ) := {e : ℕ × ℕ × ℕ | e.2.2 ≤ 1 ∧ monomialDeg e = m}

@[simp]
lemma mk_mem_spanningExponents {a b c m : ℕ} :
    (a, b, c) ∈ spanningExponents m ↔ c ≤ 1 ∧ monomialDeg (a, b, c) = m := Iff.rfl

/-- Multiplication by θ takes the span of the monomials θ^a σ^{2b} G^c with c ≤ 1 and
a + 2b + 3c = m into the span of those with c ≤ 1 and a + 2b + 3c = m + 1. -/
lemma mul_theta_mem_span_monomialSection {m : ℕ} {q : ℂ → ℂ}
    (hq : q ∈ span ℂ (C.monomialSection '' spanningExponents m)) :
    q * C.θ ∈ span ℂ (C.monomialSection '' spanningExponents (m + 1)) := by
  induction hq using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨a, b, c⟩, h, rfl⟩ := hf
    have hdeg : a + b * 2 + c * 3 = m := h.2
    refine subset_span ⟨(a + 1, b, c), ⟨h.1, ?_⟩, ?_⟩
    · show a + 1 + b * 2 + c * 3 = m + 1
      omega
    · funext z
      simp only [monomialSection, Pi.mul_apply, Pi.pow_apply]
      ring
  | zero => simp
  | add f g _ _ hf hg =>
    rw [add_mul]
    exact add_mem hf hg
  | smul r f _ hf =>
    rw [smul_mul_assoc]
    exact smul_mem _ r hf

/-- Entire functions vanishing at `0` to distinct exact orders are linearly independent. -/
lemma linearIndependent_of_distinct_orders {n : ℕ} (F H : Fin n → ℂ → ℂ) (o : Fin n → ℕ)
    (ho : Injective o) (hH : ∀ i, Continuous (H i)) (h0 : ∀ i, H i 0 ≠ 0)
    (hF : ∀ i z, F i z = z ^ o i * H i z) : LinearIndependent ℂ F := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  by_contra! h
  obtain ⟨j, hj⟩ := h
  obtain ⟨i0, hi0, hmin⟩ := (Finset.univ.filter fun i ↦ c i ≠ 0).exists_min_image o
    ⟨j, by simpa using hj⟩
  have hci0 : c i0 ≠ 0 := (Finset.mem_filter.1 hi0).2
  have hle (i : Fin n) (hi : c i ≠ 0) : o i0 ≤ o i := hmin i (by simpa using hi)
  set G : ℂ → ℂ := fun z ↦ ∑ i, c i * (z ^ (o i - o i0) * H i z) with hG
  have hGc : Continuous G :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul ((continuous_id.pow _).mul (hH i))
  have hG0 : G = fun _ ↦ 0 := by
    refine hGc.ext_on (dense_compl_singleton (0 : ℂ)) continuous_const fun z hz ↦ ?_
    have hz0 : z ^ o i0 ≠ 0 := pow_ne_zero _ hz
    refine (mul_eq_zero.1 ?_).resolve_left hz0
    have hsum : ∑ i, c i * F i z = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using congrFun hc z
    rw [hG, ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : c i = 0
    · simp [hi]
    have e : z ^ o i0 * z ^ (o i - o i0) = z ^ o i := by
      rw [← pow_add, Nat.add_sub_cancel' (hle i hi)]
    rw [hF, ← e]
    ring
  have hval : G 0 = c i0 * H i0 0 := by
    refine (Finset.sum_eq_single i0 (fun i _ hi ↦ ?_) (fun hn ↦ absurd (Finset.mem_univ _) hn)).trans
      (by rw [Nat.sub_self, pow_zero, one_mul])
    by_cases hci : c i = 0
    · simp [hci]
    have hlt : o i0 < o i := lt_of_le_of_ne (hle i hci) fun e ↦ hi (ho e).symm
    rw [zero_pow (Nat.sub_ne_zero_of_lt hlt), zero_mul, mul_zero]
  rw [hG0] at hval
  exact mul_ne_zero hci0 (h0 i0) hval.symm

/-- Sections of degree `m` are spanned by the monomials θ^a σ^{2b} G^c with `c ≤ 1`, here stated
and proved for the lattice of `C` only, as spanning by explicit monomials. -/
lemma sections_le_span_monomialSection (m : ℕ) :
    C.sections m ≤ span ℂ (C.monomialSection '' spanningExponents m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine C.sections_zero_le_const.trans ?_
    rw [Submodule.one_eq_span, span_le, Set.singleton_subset_iff]
    refine subset_span ⟨(0, 0, 0), ⟨zero_le_one, rfl⟩, ?_⟩
    funext z
    simp [monomialSection]
  have : NeZero m := ⟨hm.ne'⟩
  -- the `m` monomials with orders `0, 1, …, m - 2` and then `m - 1` or `m` at the point `0`
  set o : Fin m → ℕ := fun i ↦ if (i : ℕ) + 1 = m ∧ m % 2 = 0 then m else i with ho
  set ex : Fin m → ℕ × ℕ × ℕ := fun i ↦ (m - o i - 2 * (o i % 2), o i / 2, o i % 2) with hex
  have hbound (i : Fin m) : o i + 2 * (o i % 2) ≤ m := by
    have := i.isLt
    simp only [ho]
    split_ifs <;> omega
  have hoinj : Injective o := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    simp only [ho] at h
    apply Fin.ext
    split_ifs at h <;> omega
  have hdeg (i : Fin m) : monomialDeg (ex i) = m := by
    have := hbound i
    simp only [hex, monomialDeg]
    omega
  have hmemS (i : Fin m) : C.monomialSection (ex i) ∈ C.sections m := by
    have := C.monomialSection_mem (ex i)
    rwa [hdeg i] at this
  -- factor out the zero at the origin
  have hσ : Differentiable ℂ C.σ := differentiable_sigma
  set S := dslope C.σ 0 with hS
  have hSd : Differentiable ℂ S :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 hσ.differentiableOn)
  have σS (z : ℂ) : C.σ z = z * S z := by
    have := sub_smul_dslope C.σ 0 z
    rw [sub_zero, sigma_apply_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have hS0 : S 0 = 1 := by rw [hS, dslope_same, deriv_sigma_zero]
  set K : ℂ → ℂ := deriv C.σ * C.θ - C.σ * (deriv C.θ + (C.a₁ / 2) • C.θ) with hK
  have hKd : Differentiable ℂ K := by
    have hθ := C.differentiable_theta
    exact ((differentiable_deriv_of_entire hσ).mul hθ).sub
      (hσ.mul ((differentiable_deriv_of_entire hθ).add (hθ.const_smul (C.a₁ / 2))))
  have hK0 : K 0 = 1 := by simp [hK]
  set H : Fin m → ℂ → ℂ := fun i z ↦
    C.θ z ^ (ex i).1 * (S z ^ (2 * (ex i).2.1) * (S z * K z) ^ (ex i).2.2) with hH
  have hind : LinearIndependent ℂ fun i ↦ C.monomialSection (ex i) := by
    refine linearIndependent_of_distinct_orders _ H o hoinj (fun i ↦ ?_) (fun i ↦ ?_)
      (fun i z ↦ ?_)
    · have hθc := C.differentiable_theta.continuous
      have hSc := hSd.continuous
      have hKc := hKd.continuous
      simp only [hH]
      fun_prop
    · simp [hH, hS0, hK0]
    · have hG : C.translatedYThetaCube z = z * S z * K z := by
        rw [← σS]
        rfl
      have hord : o i = 2 * (ex i).2.1 + (ex i).2.2 := by
        simp only [hex]
        omega
      simp only [hH, monomialSection, Pi.mul_apply, Pi.pow_apply, hG, σS z]
      rw [hord]
      ring
  have hdim : Module.finrank ℂ (C.sections m) = m :=
    IsAppellHumbert.finrank_thetaSpace_nsmul (L := C.periodPair) (χ := C.multiplier) (m := m)
  have : FiniteDimensional ℂ (C.sections m) :=
    FiniteDimensional.of_finrank_pos (by rw [hdim]; exact hm)
  have heq : span ℂ (Set.range fun i ↦ C.monomialSection (ex i)) = C.sections m := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [span_le]
      rintro _ ⟨i, rfl⟩
      exact hmemS i
    · rw [finrank_span_eq_card hind, Fintype.card_fin, hdim]
  rw [← heq, span_le]
  rintro _ ⟨i, rfl⟩
  refine subset_span ⟨ex i, ⟨?_, hdeg i⟩, rfl⟩
  show o i % 2 ≤ 1
  omega

lemma twistedTranslate_comp_mem [PrimeSevenModEight d] {δ u : ℂ} {N : ℕ}
    (h_isog : C.IsIsogeny C.periodPair (conj δ) N) (hu : δ * u ∈ C.Λ) :
    (fun z : ℂ ↦ C.twistedTranslate 1 u C.θ (conj δ * z)) ∈ C.sections N := by
  have hθ : C.θ ∈ C.hermitianForm.thetaSpace C.multiplier := by
    have := C.theta_mem
    rwa [sections, one_nsmul, pow_one] at this
  have hT := C.isAppellHumbert_multiplier.thetaShift_mem hθ u
  have e : C.twistedTranslate 1 u C.θ = C.hermitianForm.thetaShift u C.θ := by
    rw [twistedTranslate, one_nsmul]
  rw [mem_sections_iff, e]
  have hTd := hT.1
  refine ⟨by fun_prop, fun l hl z ↦ ?_⟩
  have hm : conj δ * l ∈ C.Λ := h_isog.1 l hl
  have h_exp : cexp (C.hermitianForm (conj δ * l) (conj δ * z) +
      C.hermitianForm (conj δ * l) (conj δ * l) / 2) =
      cexp (C.hermitianForm l z + C.hermitianForm l l / 2) ^ N := by
    rw [C.hermitianForm_mul_of_isIsogeny h_isog, C.hermitianForm_mul_of_isIsogeny h_isog,
      ← Complex.exp_nat_mul]
    congr 1
    ring
  have h_adj (x y : ℂ) : C.hermitianForm (conj δ * x) y = C.hermitianForm x (δ * y) := by
    rw [hermitianForm_apply, hermitianForm_apply, map_mul, map_mul, Complex.conj_conj]
    ring
  have h_adj' (x y : ℂ) : C.hermitianForm y (conj δ * x) = C.hermitianForm (δ * y) x := by
    rw [hermitianForm_apply, hermitianForm_apply, map_mul, map_mul, Complex.conj_conj]
    ring
  have h_phase : (C.hermitianForm.riemannPhase (conj δ * l) u : ℂ) = 1 := by
    obtain ⟨n, hn⟩ :=
      (isAppellHumbert_hermitianForm (L := C.periodPair)).le_dualLattice hl (δ * u) hu
    have h_form : C.hermitianForm.riemannForm (conj δ * l) u = n := by
      rw [← hn, riemannForm_def, riemannForm_def, h_adj, h_adj']
    rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, h_form, ofReal_intCast, mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I n
  rw [mul_add, hT.2 _ hm, h_phase, mul_one, C.multiplier_mul_of_isIsogeny h_isog hl, h_exp,
    ← mul_pow]

end New.CMLattice

section FormalCurve

open PowerSeries

namespace New.CMLattice

variable {d : ℕ} (C : CMLattice d) {K : Type*} [Field K] (ι : ℂ →+* K)

@[simp ↓]
lemma constantCoeff_taylorVia (f : ℂ → ℂ) : constantCoeff (taylorVia ι f) = ι (f 0) := by
  simp [taylorVia]

lemma derivative_taylorVia [CharZero K]
    (f : ℂ → ℂ) : d⁄dX (taylorVia ι f) = taylorVia ι (deriv f) := by
  ext n
  have h : iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ) * ((n : ℂ) + 1) =
      iteratedDeriv n (deriv f) 0 / (n.factorial : ℂ) := by
    have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
    have h2 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
    rw [iteratedDeriv_succ', Nat.factorial_succ]
    push_cast
    field_simp
  rw [PowerSeries.coeff_derivative, coeff_map, coeff_map, coeff_taylorAtZero, coeff_taylorAtZero,
    ← h, map_mul, map_add, map_natCast, map_one]

lemma taylorAtZero_congr {f g : ℂ → ℂ} (hfg : ∀ z : ℂ, z + C.t ∉ C.Λ → f z = g z) :
    taylorAtZero f = taylorAtZero g := by
  have h0 : (0 : ℂ) + C.t ∉ C.Λ := by simpa using C.t_notMem
  have h : f =ᶠ[nhds 0] g := by
    filter_upwards [C.isOpen_setOf_add_t_notMem.mem_nhds h0] with w hw using hfg w hw
  ext n
  rw [coeff_taylorAtZero, coeff_taylorAtZero, h.iteratedDeriv_eq]

lemma taylorAtZero_monomialSection_eq (e : ℕ × ℕ × ℕ) :
    taylorAtZero (C.monomialSection e) = taylorAtZero C.θ ^ monomialDeg e *
      (taylorAtZero C.translatedX ^ e.2.1 * taylorAtZero C.translatedY ^ e.2.2) := by
  have hθ : AnalyticAt ℂ C.θ 0 := C.differentiable_theta.analyticAt 0
  have hx := C.analyticAt_translatedX_zero
  have hy := C.analyticAt_translatedY_zero
  refine (C.taylorAtZero_congr (g := fun z ↦ C.θ z ^ monomialDeg e *
    (C.translatedX z ^ e.2.1 * C.translatedY z ^ e.2.2)) (C.monomialSection_eq e)).trans ?_
  rw [taylorAtZero_mul (hθ.fun_pow _) ((hx.fun_pow _).fun_mul (hy.fun_pow _)),
    taylorAtZero_pow hθ, taylorAtZero_mul (hx.fun_pow _) (hy.fun_pow _), taylorAtZero_pow hx,
    taylorAtZero_pow hy]

lemma taylorVia_curve_eq :
    taylorVia ι C.translatedY ^ 2 +
        PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedX * taylorVia ι C.translatedY =
      taylorVia ι C.translatedX ^ 3 + taylorVia ι C.translatedX := by
  have hx := C.analyticAt_translatedX_zero
  have hy := C.analyticAt_translatedY_zero
  have ha : AnalyticAt ℂ (fun _ : ℂ ↦ C.a₁) 0 := analyticAt_const
  have h := C.taylorAtZero_congr
    (f := fun z ↦ C.translatedY z ^ 2 + C.a₁ * C.translatedX z * C.translatedY z)
    (g := fun z ↦ C.translatedX z ^ 3 + C.translatedX z) (fun z hz ↦ C.weierstrass_equation hz)
  rw [taylorAtZero_add (hy.fun_pow 2) ((ha.fun_mul hx).fun_mul hy), taylorAtZero_pow hy,
    taylorAtZero_mul (ha.fun_mul hx) hy, taylorAtZero_mul ha hx, taylorAtZero_const,
    taylorAtZero_add (hx.fun_pow 3) hx, taylorAtZero_pow hx] at h
  simpa [taylorVia] using congrArg (PowerSeries.map ι) h

variable [CharZero K]

@[simp]
lemma derivative_taylorVia_translatedX :
    d⁄dX (taylorVia ι C.translatedX) =
      2 * taylorVia ι C.translatedY + PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedX := by
  have hx := C.analyticAt_translatedX_zero
  have hy := C.analyticAt_translatedY_zero
  have h2 : AnalyticAt ℂ (fun _ : ℂ ↦ (2 : ℂ)) 0 := analyticAt_const
  have ha : AnalyticAt ℂ (fun _ : ℂ ↦ C.a₁) 0 := analyticAt_const
  have e : deriv C.translatedX = fun z ↦ 2 * C.translatedY z + C.a₁ * C.translatedX z :=
    funext C.deriv_translatedX
  rw [derivative_taylorVia, e, taylorVia, taylorAtZero_add (h2.fun_mul hy) (ha.fun_mul hx),
    taylorAtZero_mul h2 hy, taylorAtZero_mul ha hx, taylorAtZero_const, taylorAtZero_const]
  simp [taylorVia, map_ofNat]

@[simp]
lemma derivative_taylorVia_translatedY :
    d⁄dX (taylorVia ι C.translatedY) =
      1 + 3 * taylorVia ι C.translatedX ^ 2 -
        PowerSeries.C (ι C.a₁) * taylorVia ι C.translatedY := by
  have hx := C.analyticAt_translatedX_zero
  have hy := C.analyticAt_translatedY_zero
  have h1 : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
  have h3 : AnalyticAt ℂ (fun _ : ℂ ↦ (3 : ℂ)) 0 := analyticAt_const
  have ha : AnalyticAt ℂ (fun _ : ℂ ↦ -C.a₁) 0 := analyticAt_const
  have e := C.taylorAtZero_congr (f := deriv C.translatedY)
    (g := fun z ↦ 1 + 3 * C.translatedX z ^ 2 + -C.a₁ * C.translatedY z) (fun z hz ↦ by
      rw [C.deriv_translatedY_eq hz]
      ring)
  rw [derivative_taylorVia, taylorVia, e,
    taylorAtZero_add (h1.fun_add (h3.fun_mul (hx.fun_pow 2))) (ha.fun_mul hy),
    taylorAtZero_add h1 (h3.fun_mul (hx.fun_pow 2)), taylorAtZero_mul h3 (hx.fun_pow 2),
    taylorAtZero_pow hx, taylorAtZero_mul ha hy, taylorAtZero_const, taylorAtZero_const,
    taylorAtZero_const]
  simp [taylorVia, map_ofNat, sub_eq_add_neg]

end New.CMLattice

end FormalCurve

end
