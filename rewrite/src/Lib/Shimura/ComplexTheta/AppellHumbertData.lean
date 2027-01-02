import Lib.Adelic.Adeles.AdditiveCharacter
import Lib.General.Analysis.FourierTransforms
import Lib.General.Topology

/-!
# Entire functions with an exponential quasi-period rule

Model. `V` is `ℂⁿ` up to a choice of basis, `L ⊂ V` a lattice of real rank `2n`. A form `B(u,v)`,
real-linear in `u` and complex-linear in `v`, fixes the rule

  `f (z + l) = χ l * exp (B l z + B l l / 2) * f z`  (`l ∈ L`)

for an entire `f`. Its alternating part `E(u,v) = Im (B u v - B v u) / 2π` is a real bilinear form.
Everything is a computation with exponents; the theta functions without zeros are found with
Liouville's theorem on complex lines. Below `𝐞 t = exp (2πit)`.
-/

noncomputable section

namespace New

open Complex LinearMap Submodule FourierTransform
open scoped Real

instance : SMulCommClass ℂ ℝ ℂ := inferInstance

instance : ContinuousAdd ℂ := inferInstance

@[simp]
lemma coe_fourierChar_eq_exp (t : ℝ) : 𝐞 t = exp (2 * π * I * t) := by
  rw [Real.fourierChar_apply]
  congr 1
  push_cast
  ring

/-- A finite-dimensional complex normed space. -/
class FinComplexSpace (V : Type*) extends NormedAddCommGroup V, NormedSpace ℂ V, Module.Finite ℂ V

-- The projections rank low, so that direct instances (on `ℂ`, for example) are found first.
attribute [instance 100] FinComplexSpace.toNormedAddCommGroup FinComplexSpace.toNormedSpace

instance : FinComplexSpace ℂ where

instance {ι V : Type*} [Fintype ι] [FinComplexSpace V] : FinComplexSpace (ι → V) where

/-- The continuous forms `B(u, v)`, real-linear in `u` and complex-linear in `v`. -/
abbrev RealComplexForm (V : Type*) [FinComplexSpace V] : Type _ := V →L[ℝ] V →L[ℂ] ℂ

instance {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] : FinComplexSpace (V × V') where

/-- `L` is discrete and spans `V` over the reals. -/
class abbrev IsFullRankLattice {V : Type*} [FinComplexSpace V] (L : Submodule ℤ V) :=
  DiscreteTopology L, IsZLattice ℝ L

/-- A function on a finite-dimensional real space, homogeneous of degree two and positive away from
`0`, is bounded below by a multiple of `‖x‖²` (minimum over the unit sphere). -/
lemma exists_mul_norm_sq_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (Q : W → ℝ) (hQ : Continuous Q)
    (h_hom : ∀ (r : ℝ) (x : W), Q (r • x) = r ^ 2 * Q x) (h_pos : ∀ x ≠ (0 : W), 0 < Q x) :
    ∃ c > (0 : ℝ), ∀ x : W, c * ‖x‖ ^ 2 ≤ Q x := by
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  have hQ0 : Q 0 = 0 := by simpa using h_hom 0 0
  rcases subsingleton_or_nontrivial W with h | h
  · exact ⟨1, one_pos, fun x ↦ by rw [Subsingleton.elim x 0, hQ0, norm_zero]; norm_num⟩
  obtain ⟨x₀, hx₀, h_min⟩ := (isCompact_sphere (0 : W) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hQ.continuousOn
  refine ⟨Q x₀, h_pos x₀ (ne_zero_of_mem_unit_sphere ⟨x₀, hx₀⟩), fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp [hQ0]
  have h1 : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : W) 1 := by simp [norm_smul, hx]
  have h2 : Q x₀ ≤ Q (‖x‖⁻¹ • x) := h_min h1
  rw [h_hom, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h2
  exact h2

variable {V V' : Type*} [FinComplexSpace V] [FinComplexSpace V'] {L : Submodule ℤ V}
  (φ : V' →L[ℂ] V) (B : RealComplexForm V) (χ : V → ℂ) (u v : V)

/-- `RealComplexForm V` tagged with a lattice `L`, which `thetaSpace` and `dualLattice` read from
the type. No condition is imposed. -/
abbrev ThetaTori.LatticeForm (_ : Submodule ℤ V) : Type _ := RealComplexForm V

/-! ### Definitions -/

/-- The pull-back `(u, v) ↦ B(φu, φv)` along a complex-linear map. -/
def RealComplexForm.pullForm : V' →L[ℝ] V' →L[ℂ] ℂ :=
  (φ.precomp ℂ).restrictScalars ℝ ∘L B ∘L φ.restrictScalars ℝ

@[simp]
lemma RealComplexForm.pullForm_apply_apply (u v : V') : B.pullForm φ u v = B (φ u) (φ v) := rfl

/-- Entire `f` with `f (z + l) = χ l * exp (B l z + B l l / 2) * f z` for `l ∈ L`. -/
def RealComplexForm.thetaSpace (B : ThetaTori.LatticeForm L) : Submodule ℂ (V → ℂ) where
  carrier := {f | Differentiable ℂ f ∧
    ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * Complex.exp (B l z + B l l / 2) * f z}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun l hl z ↦ by
    simp only [Pi.add_apply, hf.2 l hl z, hg.2 l hl z]
    ring⟩
  zero_mem' := ⟨differentiable_const 0, fun l _ z ↦ by simp⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun l hl z ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, hf.2 l hl z]
    ring⟩

/-- The alternating real form `E(u, v) = Im (B(u,v) − B(v,u)) / 2π`, additive in `B`. -/
def RealComplexForm.riemannForm : RealComplexForm V →+ LinearMap.BilinForm ℝ V :=
  AddMonoidHom.mk'
    (fun B ↦ LinearMap.mk₂ ℝ (fun u v ↦ (B u v - B v u).im / (2 * π))
      (fun u u' v ↦ by
        simp only [map_add, _root_.add_apply, Complex.sub_im, Complex.add_im]
        ring)
      (fun c u v ↦ by
        simp only [map_smul, _root_.smul_apply, (B v).map_smul_of_tower, Complex.sub_im,
          Complex.smul_im, smul_eq_mul]
        ring)
      (fun u v v' ↦ by
        simp only [map_add, _root_.add_apply, Complex.sub_im, Complex.add_im]
        ring)
      (fun c u v ↦ by
        simp only [map_smul, _root_.smul_apply, (B u).map_smul_of_tower, Complex.sub_im,
          Complex.smul_im, smul_eq_mul]
        ring))
    (fun B B' ↦ by
      refine LinearMap.ext₂ fun u v ↦ ?_
      simp only [LinearMap.mk₂_apply, LinearMap.add_apply, _root_.add_apply, Complex.sub_im,
        Complex.add_im]
      ring)

/-- The phase `𝐞(E(u, v))`. -/
abbrev RealComplexForm.riemannPhase : ℂ := 𝐞 (B.riemannForm u v)

lemma riemannForm_def : B.riemannForm u v = (B u v - B v u).im / (2 * π) := rfl

/-- `|E(u, v)| ≤ ‖B‖ ‖u‖ ‖v‖ / π`. -/
lemma abs_riemannForm_le : |B.riemannForm u v| ≤ ‖B‖ * ‖u‖ * ‖v‖ / π := by
  have h (x y : V) : ‖B x y‖ ≤ ‖B‖ * ‖x‖ * ‖y‖ :=
    ((B x).le_opNorm y).trans (mul_le_mul_of_nonneg_right (B.le_opNorm x) (norm_nonneg y))
  have h_im : |(B u v - B v u).im| ≤ 2 * (‖B‖ * ‖u‖ * ‖v‖) := by
    refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
    have h_swap : ‖B‖ * ‖v‖ * ‖u‖ = ‖B‖ * ‖u‖ * ‖v‖ := by ring
    linarith [h u v, h v u]
  rw [riemannForm_def, abs_div, abs_of_pos Real.two_pi_pos,
    div_le_div_iff₀ Real.two_pi_pos Real.pi_pos]
  nlinarith [mul_le_mul_of_nonneg_right h_im Real.pi_pos.le]

/-- Appell–Humbert data: `Re B` is symmetric, and on `L` one has `|χ| = 1` and
`χ(l + m) = χ(l) χ(m) exp(πi E(m, l))`. -/
@[mk_iff]
class IsAppellHumbert (B : ThetaTori.LatticeForm L) (χ : V → ℂ) where
  /-- The real part of B is symmetric. -/
  re_symm (u v : V) : (B u v).re = (B v u).re
  /-- The multiplier χ has absolute value 1 on L. -/
  norm_eq_one : ∀ l ∈ L, ‖χ l‖ = 1
  /-- χ is a semicharacter of L for the Riemann form E of B. -/
  semicharacter : ∀ᵉ (l ∈ L) (m ∈ L), χ (l + m) = χ l * χ m * exp (π * I * B.riemannForm m l)

/-- The Riemann form is positive: `E(u, iu) > 0` for `u ≠ 0`. -/
@[mk_iff pr_iff]
class IsPosRiemann : Prop where
  /-- E(u, iu) > 0 for every u ≠ 0. -/
  riemannForm_pos : ∀ u ≠ (0 : V), 0 < B.riemannForm u (I • u)

/-- Twisted translation `f ↦ (z ↦ exp (-(B a z + B a a / 2)) * f (z + a))`, on all functions. -/
def RealComplexForm.thetaShift (a : V) : (V → ℂ) →ₗ[ℂ] V → ℂ where
  toFun f z := Complex.exp (-(B a z + B a a / 2)) * f (z + a)
  map_add' f g := by
    funext z
    simp only [Pi.add_apply]
    ring
  map_smul' c f := by
    funext z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma RealComplexForm.thetaShift_apply (a : V) (f : V → ℂ) (z : V) :
    B.thetaShift a f z = Complex.exp (-(B a z + B a a / 2)) * f (z + a) := rfl

/-- The dual lattice: the `v` with `E(v, l) ∈ ℤ` for all `l ∈ L`. -/
def RealComplexForm.dualLattice (B : ThetaTori.LatticeForm L) : Submodule ℤ V where
  carrier := {v | ∀ l ∈ L, ∃ n : ℤ, B.riemannForm v l = n}
  add_mem' ha hb l hl := by
    obtain ⟨m, hm⟩ := ha l hl
    obtain ⟨n, hn⟩ := hb l hl
    exact ⟨m + n, by simp [hm, hn]⟩
  zero_mem' l _ := ⟨0, by simp⟩
  smul_mem' k v hv l hl := by
    obtain ⟨n, hn⟩ := hv l hl
    exact ⟨k * n, by simp [hn]⟩

/-- `dualLattice` is Mathlib's dual of `L` for the bilinear form `E`. -/
lemma RealComplexForm.dualLattice_eq_dualSubmodule (B : ThetaTori.LatticeForm L) :
    B.dualLattice = B.riemannForm.dualSubmodule L := by
  ext v
  rw [LinearMap.BilinForm.mem_dualSubmodule]
  refine forall₂_congr fun l _ ↦ ?_
  rw [Submodule.mem_one]
  exact exists_congr fun n ↦ by simp [eq_comm]

export RealComplexForm (pullForm pullForm_apply_apply riemannForm thetaShift thetaShift_apply
  thetaSpace)

/-- A symmetric form is complex linear in both arguments, hence holomorphic: expand the second
argument in a basis and swap. -/
@[fun_prop]
lemma differentiable_of_symm (h_symm : ∀ u v : V, B u v = B v u) : Differentiable ℂ B := by
  let b := Module.finBasis ℂ V
  have h_eq : (⇑B : V → V →L[ℂ] ℂ) =
      fun z ↦ ∑ i, B (b i) z • LinearMap.toContinuousLinearMap (b.coord i) := by
    funext z
    ext v
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, _root_.sum_apply, _root_.smul_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [h_symm z (b i), mul_comm]
  rw [h_eq]
  fun_prop

@[fun_prop, local simp]
lemma differentiable_thetaShift {f : V → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (B.thetaShift u f) := by
  show Differentiable ℂ fun z ↦ Complex.exp (-(B u z + B u u / 2)) * f (z + u)
  fun_prop

lemma riemannForm_pullForm (u v : V') :
    riemannForm (B.pullForm φ) u v = B.riemannForm (φ u) (φ v) :=
  rfl

variable {B} {B' : RealComplexForm V} {f g : V → ℂ} (n : ℕ)

lemma riemannForm_swap : B.riemannForm v u = -B.riemannForm u v := by
  rw [riemannForm_def, riemannForm_def, ← neg_div, ← Complex.neg_im, neg_sub]

@[simp] lemma riemannForm_self : B.riemannForm u u = 0 := by
  rw [riemannForm_def, sub_self]
  simp

lemma thetaShift_apply_apply (a z : V) :
    B.thetaShift a f z = exp (-(B a z + B a a / 2)) * f (z + a) :=
  rfl

/-- A real linear form `φ` with `𝐞(φ x) = 1` for all `x` is zero: else it takes the value `1/2`. -/
lemma eq_zero_of_forall_fourierChar_eq_one {W : Type*} [AddCommGroup W] [Module ℝ W] (φ : W →ₗ[ℝ] ℝ)
    (h_exp : ∀ x : W, (𝐞 (φ x) : ℂ) = 1) :
    φ = 0 := by
  ext x
  by_contra hx
  simp only [LinearMap.zero_apply] at hx
  have h_half : 𝐞 (φ ((2 * φ x)⁻¹ • x)) = 1 := Circle.coe_eq_one.mp (h_exp _)
  rw [map_smul, smul_eq_mul, show (2 * φ x)⁻¹ * φ x = 2⁻¹ by field_simp] at h_half
  obtain ⟨k, hk⟩ := fourierChar_eq_one_iff.mp h_half
  have h_two : (2 : ℤ) * k = 1 := by
    have h_real : (2 : ℝ) * k = 1 := by rw [← hk]; norm_num
    exact_mod_cast h_real
  omega

@[simp]
lemma thetaShift_zero : B.thetaShift 0 f = f := by
  funext z
  simp [thetaShift_apply]

@[simp]
lemma thetaShift_mul : (B + B').thetaShift u (f * g) = B.thetaShift u f * B'.thetaShift u g := by
  funext z
  simp only [thetaShift_apply, Pi.mul_apply, _root_.add_apply]
  rw [mul_mul_mul_comm, ← exp_add]
  congr 2
  ring

@[simp]
lemma thetaShift_pow : (n • B).thetaShift u (f ^ n) = B.thetaShift u f ^ n := by
  funext z
  simp only [thetaShift_apply, Pi.pow_apply, _root_.smul_apply, nsmul_eq_mul]
  rw [mul_pow, ← exp_nat_mul]
  congr 2
  ring

/-- `2π E(u, iu) = Re B(u,u) + Re B(iu,iu)`. -/
lemma two_pi_mul_riemannForm_I_smul :
    2 * π * B.riemannForm u (I • u) = (B u u).re + (B (I • u) (I • u)).re := by
  have h1 : B u (I • u) = I * B u u := by rw [map_smul, smul_eq_mul]
  have h2 : B (I • u) (I • u) = I * B (I • u) u := by rw [map_smul (B (I • u)), smul_eq_mul]
  have h3 : (B u (I • u) - B (I • u) u).im = (B u u).re + (B (I • u) (I • u)).re := by
    rw [h1, h2]
    simp [Complex.sub_im, Complex.mul_im, Complex.mul_re, sub_eq_add_neg]
  rw [riemannForm_def, h3]
  field_simp

/-- If `Re B(u, u) > 0` for `u ≠ 0`, the Riemann form is positive. -/
lemma isPosRiemann_of_re_pos (h_re_pos : ∀ u ≠ (0 : V), 0 < (B u u).re) : IsPosRiemann B := by
  refine ⟨fun u hu ↦ ?_⟩
  have h : 0 < 2 * π * B.riemannForm u (I • u) := by
    rw [two_pi_mul_riemannForm_I_smul]
    exact add_pos (h_re_pos u hu) (h_re_pos _ (smul_ne_zero I_ne_zero hu))
  exact (mul_pos_iff_of_pos_left Real.two_pi_pos).mp h

lemma IsPosRiemann.nsmul (h_pos : IsPosRiemann B) {n : ℕ} (hn : n ≠ 0) : IsPosRiemann (n • B) := by
  refine ⟨fun u hu ↦ ?_⟩
  simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
  exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (h_pos.riemannForm_pos u hu)

instance [h : IsPosRiemann B] [NeZero n] : IsPosRiemann (n • B) := h.nsmul NeZero.out

/-- Two twisted translations compose to a multiple of a third, for every form `B`. -/
lemma thetaShift_thetaShift_general (u v : V) :
    B.thetaShift u (B.thetaShift v f) =
      exp ((B u v - B v u) / 2) • B.thetaShift (u + v) f := by
  funext z
  simp only [Pi.smul_apply, smul_eq_mul, thetaShift_apply, ← mul_assoc, ← exp_add, add_assoc z u v]
  congr 2
  simp only [map_add, _root_.add_apply]
  ring

variable {B B' : ThetaTori.LatticeForm L} {χ} {χ' : V → ℂ} {l : V} {m : ℕ}
  {a : V} [hB : IsAppellHumbert B χ]

/-- The term `exp(B(x, y − x + l) − B(l,y) − B(l,l)/2)/χ(l)` of the Poincaré series. -/
def IsAppellHumbert.poincareTerm (_ : IsAppellHumbert B χ) (x y : V) (l : L) : ℂ :=
  Complex.exp (B x (y - x + l) - B l y - B l l / 2) / χ l

/-- The Poincaré series `K(x, y) = ∑_{l ∈ L} poincareTerm x y l`. -/
def IsAppellHumbert.poincareSeries (x y : V) : ℂ := tsum (hB.poincareTerm x y)

omit hB in
/-- Membership in the space of theta functions of type `(B, χ)`, written out. -/
lemma mem_thetaSpace_iff :
    f ∈ B.thetaSpace χ ↔
      Differentiable ℂ f ∧ ∀ l ∈ L, ∀ z : V, f (z + l) = χ l * exp (B l z + B l l / 2) * f z :=
  Iff.rfl

omit hB in
lemma differentiable_of_mem_thetaSpace (hf : f ∈ B.thetaSpace χ) : Differentiable ℂ f :=
  hf.1

omit hB in
/-- The automorphy law of a theta function at `z + l`. -/
lemma apply_add_of_mem_thetaSpace (hf : f ∈ B.thetaSpace χ) (hl : l ∈ L) (z : V) :
    f (z + l) = χ l * exp (B l z + B l l / 2) * f z :=
  hf.2 l hl z

lemma ThetaTori.mem_dualLattice_nsmul : a ∈ (m • B).dualLattice ↔ m • a ∈ B.dualLattice := by
  have h (l : V) : (m • B).riemannForm a l = B.riemannForm (m • a) l := by
    simp only [map_nsmul, LinearMap.smul_apply]
  exact forall₂_congr fun l _ ↦ by rw [h]

include hB

/-! ### Consequences of the Appell–Humbert conditions -/

/-- `B u v - B v u = 2πi E(u, v)`: the difference has real part zero. -/
lemma IsAppellHumbert.sub_eq_riemannForm : B u v - B v u = 2 * π * I * B.riemannForm u v := by
  have h_re : (B u v - B v u).re = 0 := by rw [Complex.sub_re, hB.re_symm u v, sub_self]
  have h_im : (B u v - B v u).im = 2 * π * B.riemannForm u v := by
    rw [riemannForm_def]
    field_simp
  calc B u v - B v u = ((B u v - B v u).re : ℂ) + (B u v - B v u).im * I := (re_add_im _).symm
    _ = 2 * π * I * B.riemannForm u v := by
      rw [h_re, h_im]
      push_cast
      ring

/-- `T_u T_v = exp (πi E(u, v)) T_{u+v}`. -/
lemma IsAppellHumbert.thetaShift_thetaShift (u v : V) :
    B.thetaShift u (B.thetaShift v f) =
      exp (π * I * B.riemannForm u v) • B.thetaShift (u + v) f := by
  rw [thetaShift_thetaShift_general]
  congr 2
  linear_combination (hB.sub_eq_riemannForm u v) / 2

/-- Data add: forms add and multipliers multiply. -/
lemma IsAppellHumbert.add (hB' : IsAppellHumbert B' χ') : IsAppellHumbert (B + B') (χ * χ') where
  re_symm u v := by
    simp only [_root_.add_apply, Complex.add_re, hB.re_symm u v, hB'.re_symm u v]
  norm_eq_one l hl := by
    rw [Pi.mul_apply, norm_mul, hB.norm_eq_one l hl, hB'.norm_eq_one l hl, one_mul]
  semicharacter l hl m hm := by
    have h : exp (π * I * (B + B').riemannForm m l) =
        exp (π * I * B.riemannForm m l) * exp (π * I * B'.riemannForm m l) := by
      rw [map_add, ← exp_add]
      congr 1
      rw [LinearMap.add_apply, LinearMap.add_apply]
      push_cast
      ring
    simp only [Pi.mul_apply, hB.semicharacter l hl m hm, hB'.semicharacter l hl m hm, h]
    ring

/-- The opposite data `(-B, χ⁻¹)`. -/
lemma IsAppellHumbert.neg : IsAppellHumbert (-B) χ⁻¹ where
  re_symm u v := by simp only [_root_.neg_apply, Complex.neg_re, hB.re_symm u v]
  norm_eq_one l hl := by rw [Pi.inv_apply, norm_inv, hB.norm_eq_one l hl, inv_one]
  semicharacter l hl m hm := by
    have h : exp (π * I * (-B).riemannForm m l) = (exp (π * I * B.riemannForm m l))⁻¹ := by
      rw [← exp_neg, map_neg]
      congr 1
      rw [LinearMap.neg_apply, LinearMap.neg_apply]
      push_cast
      ring
    simp only [Pi.inv_apply, hB.semicharacter l hl m hm, h, mul_inv]

/-- `(n • B, χ ^ n)`, by induction from `add`. -/
instance IsAppellHumbert.nsmul : IsAppellHumbert (n • B) (χ ^ n) := by
  induction n with
  | zero =>
    rw [zero_nsmul, pow_zero]
    exact ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  | succ k ih =>
    rw [succ_nsmul, pow_succ]
    exact ih.add hB

/-- Multiplying `χ` by the unitary character `l ↦ 𝐞(E(l, a))` (`E` from any form `C`) keeps the
conditions. -/
instance IsAppellHumbert.mul_riemannPhase (a : V) (C : RealComplexForm V := B) :
    IsAppellHumbert B fun l : V ↦ χ l * C.riemannPhase l a where
  re_symm := hB.re_symm
  norm_eq_one l hl := by
    rw [norm_mul, hB.norm_eq_one l hl, one_mul, RealComplexForm.riemannPhase, Circle.norm_coe]
  semicharacter l hl m hm := by
    have h : C.riemannPhase (l + m) a = C.riemannPhase l a * C.riemannPhase m a := by
      simp only [RealComplexForm.riemannPhase, map_add, LinearMap.add_apply,
        AddChar.map_add_eq_mul, Circle.coe_mul]
    rw [hB.semicharacter l hl m hm, h]
    ring

/-- Two twisted translations commute up to the phase `𝐞(E(u, v))`. -/
lemma IsAppellHumbert.thetaShift_comm (u v : V) :
    B.thetaShift u (B.thetaShift v f) = B.riemannPhase u v • B.thetaShift v (B.thetaShift u f) := by
  rw [thetaShift_thetaShift_general u v, thetaShift_thetaShift_general v u, smul_smul,
    add_comm v u]
  congr 1
  rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← exp_add]
  congr 1
  linear_combination hB.sub_eq_riemannForm u v

lemma IsAppellHumbert.ne_zero (hl : l ∈ L) : χ l ≠ 0 := by
  intro h
  have h1 := hB.norm_eq_one l hl
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- `E` is integral on `L`: compare `χ (l + m)` with `χ (m + l)`. -/
lemma IsAppellHumbert.le_dualLattice : L ≤ B.dualLattice := by
  intro l hl m hm
  have h1 := hB.semicharacter l hl m hm
  have h2 := hB.semicharacter m hm l hl
  rw [add_comm m l, h1, mul_comm (χ m) (χ l)] at h2
  have h3 := mul_left_cancel₀ (mul_ne_zero (hB.ne_zero hl) (hB.ne_zero hm)) h2
  have h4 : (𝐞 (B.riemannForm l m) : ℂ) = 1 := by
    have h_exp : (2 * π * I * B.riemannForm l m : ℂ) =
        π * I * B.riemannForm l m - π * I * B.riemannForm m l := by
      rw [riemannForm_swap m l]
      push_cast
      ring
    rw [coe_fourierChar_eq_exp, h_exp, exp_sub, h3, div_self (exp_ne_zero _)]
  exact fourierChar_eq_one_iff.mp (Circle.coe_eq_one.mp h4)

/-- If `n • a, m • b ∈ L`, then `exp(πi E(a, b))` is a root of unity of order dividing `2nm`. -/
lemma IsAppellHumbert.exp_riemannForm_pow_eq_one {n m : ℕ} {b : V} (hna : n • a ∈ L)
    (hmb : m • b ∈ L) :
    exp (π * I * B.riemannForm a b) ^ (2 * n * m) = 1 := by
  obtain ⟨k, hk⟩ := hB.le_dualLattice hna (m • b) hmb
  have h_int : (n : ℝ) * m * B.riemannForm a b = k := by
    rw [← hk]
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    ring
  have h_exp : ((2 * n * m : ℕ) : ℂ) * (π * I * B.riemannForm a b) = k * (2 * π * I) := by
    have h := congrArg (fun t : ℝ ↦ (t : ℂ)) h_int
    push_cast at h ⊢
    linear_combination (2 * π * I) * h
  rw [← exp_nat_mul, h_exp, exp_int_mul_two_pi_mul_I]

/-- Same `E` and same `χ` on `L`: the gauge factor `exp ((B' z z - B z z) / 2)` carries theta
functions of the first type to the second. -/
lemma IsAppellHumbert.exp_mul_mem_thetaSpace (hB' : IsAppellHumbert B' χ')
    (h_riem : B.riemannForm = B'.riemannForm) (hχ : ∀ l ∈ L, χ l = χ' l) (hf : f ∈ B.thetaSpace χ) :
    (fun z : V ↦ Complex.exp ((B' z z - B z z) / 2) * f z) ∈ B'.thetaSpace χ' := by
  have h_symm (u v : V) : (B' - B) u v = (B' - B) v u := by
    have h1 := hB.sub_eq_riemannForm u v
    have h2 := hB'.sub_eq_riemannForm u v
    rw [h_riem] at h1
    simp only [_root_.sub_apply]
    linear_combination h2 - h1
  have h_quad : Differentiable ℂ fun z : V ↦ (B' z z - B z z) / 2 := by
    have h := ((differentiable_of_symm (B' - B) h_symm).clm_apply differentiable_id).mul_const
      ((2 : ℂ)⁻¹)
    simpa only [_root_.sub_apply, id_eq, div_eq_mul_inv] using h
  refine ⟨h_quad.cexp.mul hf.1, fun l hl z ↦ ?_⟩
  have h_exp : exp ((B' (z + l) (z + l) - B (z + l) (z + l)) / 2) * exp (B l z + B l l / 2) =
      exp (B' l z + B' l l / 2) * exp ((B' z z - B z z) / 2) := by
    rw [← exp_add, ← exp_add]
    congr 1
    have h := h_symm z l
    simp only [_root_.sub_apply] at h
    simp only [map_add, _root_.add_apply]
    linear_combination h / 2
  beta_reduce
  rw [hf.2 l hl z, ← hχ l hl]
  linear_combination (χ l * f z) * h_exp

omit hB in
lemma thetaShift_of_mem (hf : f ∈ B.thetaSpace χ) (hl : l ∈ L) : B.thetaShift l f = χ l • f := by
  funext z
  rw [thetaShift_apply, hf.2 l hl z, Pi.smul_apply, smul_eq_mul]
  have h : exp (-(B l z + B l l / 2)) * exp (B l z + B l l / 2) = 1 := by
    rw [← exp_add, neg_add_cancel, exp_zero]
  linear_combination (χ l * f z) * h

/-! ### Translates, products and powers of a theta function -/

/-- On a theta function, adding `l ∈ L` to `u` changes `T_u` only by a scalar. -/
lemma IsAppellHumbert.thetaShift_add_eq_smul_of_mem (hf : f ∈ B.thetaSpace χ) (u : V) (hl : l ∈ L) :
    B.thetaShift (u + l) f = (exp (-(π * I * B.riemannForm u l)) * χ l) • B.thetaShift u f := by
  funext z
  rw [Pi.smul_apply, smul_eq_mul, thetaShift_apply, thetaShift_apply, ← add_assoc,
    hf.2 l hl (z + u)]
  have h : exp (-(B (u + l) z + B (u + l) (u + l) / 2)) * exp (B l (z + u) + B l l / 2) =
      exp (-(π * I * B.riemannForm u l)) * exp (-(B u z + B u u / 2)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    simp only [map_add, _root_.add_apply]
    linear_combination (-1 / 2 : ℂ) * hB.sub_eq_riemannForm u l
  linear_combination (χ l * f (z + u)) * h

/-- The translate by `a` of a theta function is one for the multiplier `χ l * 𝐞(E(l, a))`. -/
lemma IsAppellHumbert.thetaShift_mem (hf : f ∈ B.thetaSpace χ) (a : V) :
    B.thetaShift a f ∈ B.thetaSpace fun l : V ↦ χ l * B.riemannPhase l a := by
  refine ⟨differentiable_thetaShift B a hf.1, fun l hl z ↦ ?_⟩
  have h : exp (-(B a (z + l) + B a a / 2)) * exp (B l (z + a) + B l l / 2) =
      B.riemannPhase l a * exp (B l z + B l l / 2) * exp (-(B a z + B a a / 2)) := by
    rw [RealComplexForm.riemannPhase, coe_fourierChar_eq_exp, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    simp only [map_add]
    linear_combination hB.sub_eq_riemannForm l a
  dsimp only
  rw [thetaShift_apply, thetaShift_apply, add_right_comm z l a, hf.2 l hl (z + a)]
  linear_combination (χ l * f (z + a)) * h

/-- Translations by the dual lattice preserve the type. -/
lemma IsAppellHumbert.thetaShift_mem_of_mem_dualLattice (ha : a ∈ B.dualLattice)
    (hf : f ∈ B.thetaSpace χ) :
    B.thetaShift a f ∈ B.thetaSpace χ := by
  have h_mem := hB.thetaShift_mem hf a
  refine ⟨h_mem.1, fun l hl z ↦ ?_⟩
  obtain ⟨k, hk⟩ := ha l hl
  have h_one : B.riemannPhase l a = 1 := by
    rw [RealComplexForm.riemannPhase, Circle.coe_eq_one, fourierChar_eq_one_iff]
    exact ⟨-k, by rw [riemannForm_swap a l, hk, Int.cast_neg]⟩
  have h := h_mem.2 l hl z
  dsimp only at h
  rwa [h_one, mul_one] at h

/-- `T_a`, `a` in the dual lattice, as an endomorphism of the theta functions of type `(B, χ)`. -/
abbrev IsAppellHumbert.thetaShiftEnd (a : B.dualLattice) : B.thetaSpace χ →ₗ[ℂ] B.thetaSpace χ :=
  (B.thetaShift a).restrict fun _ ↦ hB.thetaShift_mem_of_mem_dualLattice a.prop

omit hB

/-- Theta functions multiply, and the types add. -/
lemma thetaSpace.mul (hf : f ∈ B.thetaSpace χ) (hg : g ∈ B'.thetaSpace χ') :
    f * g ∈ (B + B').thetaSpace (χ * χ') := by
  refine ⟨hf.1.mul hg.1, fun l hl z ↦ ?_⟩
  have h : exp ((B + B') l z + (B + B') l l / 2) =
      exp (B l z + B l l / 2) * exp (B' l z + B' l l / 2) := by
    rw [← exp_add]
    congr 1
    simp only [_root_.add_apply]
    ring
  simp only [Pi.mul_apply, hf.2 l hl z, hg.2 l hl z, h]
  ring

/-- The `n`-th power of a theta function of type `(B, χ)` is one of type `(n • B, χ ^ n)`. -/
lemma thetaSpace.pow (hf : f ∈ B.thetaSpace χ) (n : ℕ) : f ^ n ∈ (n • B).thetaSpace (χ ^ n) := by
  induction n with
  | zero =>
    rw [zero_nsmul, pow_zero, pow_zero]
    exact ⟨differentiable_const 1, fun _ _ _ ↦ by simp⟩
  | succ k ih =>
    rw [succ_nsmul, pow_succ, pow_succ]
    exact thetaSpace.mul ih hf

end New

/-! ## Factors of automorphy, the dual lattice and theta functions without zeros -/

namespace New

open FourierTransform Complex Module MeasureTheory QuotientAddGroup
  LinearMap.BilinForm Submodule ComplexConjugate
open scoped Real

variable {V : Type} [FinComplexSpace V]
  {L : Submodule ℤ V} [IsFullRankLattice L] {B : ThetaTori.LatticeForm L}
  {χ f : V → ℂ} [hB : IsAppellHumbert B χ] [hp : IsPosRiemann B] (hf : f ∈ B.thetaSpace χ)

/-- `Re B` as a real bilinear form. -/
private def reForm (C : RealComplexForm V) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ (C u v).re)
    (fun u u' v ↦ by simp only [map_add, _root_.add_apply, Complex.add_re])
    (fun c u v ↦ by simp only [map_smul, _root_.smul_apply, Complex.smul_re])
    (fun u v v' ↦ by simp only [map_add, Complex.add_re])
    (fun c u v ↦ by rw [(C u).map_smul_of_tower, Complex.smul_re])

/-- A complex linear form `φ` with `exp ∘ φ = 1` vanishes: else it takes the value `πi`. -/
private lemma eq_zero_of_forall_cexp_eq_one (φ : V →L[ℂ] ℂ) (h : ∀ z, exp (φ z) = 1) : φ = 0 := by
  ext z
  by_contra hz
  have h1 := h ((π * I / φ z) • z)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz, exp_pi_mul_I] at h1
  norm_num at h1

/-- Let `f` have no zero and let every quotient `w ↦ f(l + w)/f(w)`, `l ∈ L`, have a constant
logarithmic derivative. Then `f(z + l) = f(z) exp(B(l, z)) f(l)/f(0)` for a form `B` with symmetric
real part. -/
lemma exists_factor_of_automorphy (hf_ne : ∀ z : V, f z ≠ 0)
    (h_logDeriv : ∀ l : L, ∃ a : V →L[ℂ] ℂ, ∀ z : V,
      HasFDerivAt (fun w ↦ f (l + w) / f w) ((f (l + z) / f z) • a) z) :
    ∃ B : RealComplexForm V,
      -- (a)
      (∀ l ∈ L, ∀ z : V, f (z + l) = f z * exp (B l z) * f l / f 0) ∧
      -- (b)
      ∀ u v : V, (B u v).re = (B v u).re := by
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  choose a ha using h_logDeriv
  -- integrate the logarithmic derivative
  have quot (l : L) (z : V) : f (l + z) / f z = f l / f 0 * exp (a l z) := by
    have h_deriv (w : V) :
        HasFDerivAt (fun w : V ↦ f (l + w) / f w * exp (-(a l w))) (0 : V →L[ℂ] ℂ) w := by
      have h := (ha l w).mul ((a l).hasFDerivAt (x := w)).neg.cexp
      refine h.congr_fderiv ?_
      ext v
      simp only [_root_.add_apply, _root_.smul_apply, _root_.neg_apply, _root_.zero_apply,
        smul_eq_mul]
      ring
    have h_const := is_const_of_fderiv_eq_zero (fun w ↦ (h_deriv w).differentiableAt)
      (fun w ↦ (h_deriv w).fderiv) z 0
    simp only [add_zero, map_zero, neg_zero, exp_zero, mul_one] at h_const
    rw [← h_const, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  -- `f (l + m + z) / f z` in two steps
  have cocycle (l m : L) (z : V) : f ((l + m : L) : V) / f 0 * exp (a (l + m) z) =
      (f l / f 0 * exp (a l (m + z))) * (f m / f 0 * exp (a m z)) := by
    rw [← quot, ← quot, ← quot, Submodule.coe_add, add_assoc, div_mul_div_cancel₀ (hf_ne _)]
  have at_zero (l m : L) : f ((l + m : L) : V) / f 0 =
      (f l / f 0 * exp (a l m)) * (f m / f 0) := by
    have h := cocycle l m 0
    simpa only [map_zero, exp_zero, mul_one, add_zero] using h
  have a_add (l m : L) : a (l + m) = a l + a m := by
    refine sub_eq_zero.mp (eq_zero_of_forall_cexp_eq_one _ fun z ↦ ?_)
    have hz := cocycle l m z
    rw [at_zero l m, map_add (a l), exp_add] at hz
    have hne : f l / f 0 * exp (a l m) * (f m / f 0) ≠ 0 := by simp [hf_ne]
    have h1 : exp (a (l + m) z) = exp (a l z) * exp (a m z) :=
      mul_left_cancel₀ hne (hz.trans (by ring))
    rw [_root_.sub_apply, _root_.add_apply, exp_sub, h1, exp_add,
      div_self (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _))]
  -- extend `l ↦ a l` to a real-linear map, through a `ℤ`-basis of `L`
  let b := Module.Free.chooseBasis ℤ L
  let br := b.ofZLatticeBasis ℝ L
  have hbr (i) : br i = (b i : V) := by simp [br]
  let B₀ : RealComplexForm V := LinearMap.toContinuousLinearMap (br.constr ℝ fun i ↦ a (b i))
  have h_ext (l : L) : B₀ l = a l := by
    have h : (B₀.toLinearMap.toAddMonoidHom.comp L.subtype.toAddMonoidHom).toIntLinearMap =
        (AddMonoidHom.mk' a a_add).toIntLinearMap := by
      refine b.ext fun i ↦ ?_
      change B₀ (b i : V) = a (b i)
      rw [← hbr i]
      simp [B₀]
    exact LinearMap.congr_fun h l
  have re_symm (l m : L) : (B₀ l m).re = (B₀ m l).re := by
    rw [h_ext, h_ext]
    have h1 := at_zero l m
    have h2 := at_zero m l
    rw [add_comm m l] at h2
    have h3 : exp (a l m) = exp (a m l) := by
      have hne : f l / f 0 * (f m / f 0) ≠ 0 := by simp [hf_ne]
      refine mul_left_cancel₀ hne ?_
      linear_combination h2 - h1
    have h4 := congrArg (‖·‖) h3
    simpa only [norm_exp, Real.exp_eq_exp] using h4
  have h_symm : reForm B₀ = (reForm B₀).flip := by
    refine br.ext fun i ↦ br.ext fun j ↦ ?_
    change (B₀ (br i) (br j)).re = (B₀ (br j) (br i)).re
    rw [hbr i, hbr j]
    exact re_symm (b i) (b j)
  refine ⟨B₀, fun l hl z ↦ ?_, fun u v ↦ LinearMap.congr_fun₂ h_symm u v⟩
  have h := (div_eq_iff (hf_ne z)).mp (quot ⟨l, hl⟩ z)
  rw [add_comm, h, h_ext ⟨l, hl⟩]
  ring

/-- The torus `V ⧸ L` is compact: it is the image of the box `[0,1]^{2n}` of coordinates. -/
instance : CompactSpace (V ⧸ L.toAddSubgroup) where
  isCompact_univ := by
    have := ZLattice.module_free ℝ L
    have := ZLattice.module_finite ℝ L
    let b := Module.Free.chooseBasis ℤ L
    let br := b.ofZLatticeBasis ℝ L
    have hbr (i) : br i = (b i : V) := by simp [br]
    let box : Set (Module.Free.ChooseBasisIndex ℤ L → ℝ) := Set.univ.pi fun _ ↦ Set.Icc 0 1
    let φ : (Module.Free.ChooseBasisIndex ℤ L → ℝ) → V ⧸ L.toAddSubgroup :=
      fun t ↦ QuotientAddGroup.mk (∑ i, t i • br i)
    have h_cont : Continuous φ := continuous_quotient_mk'.comp (by fun_prop)
    have h_onto : Set.univ ⊆ φ '' box := by
      intro q _
      obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective q
      refine ⟨fun i ↦ Int.fract (br.repr u i),
        fun i _ ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, QuotientAddGroup.eq.2 ?_⟩
      have h : -(∑ i, Int.fract (br.repr u i) • br i) + u = ∑ i, ⌊br.repr u i⌋ • (b i : V) := by
        calc -(∑ i, Int.fract (br.repr u i) • br i) + u
            = -(∑ i, Int.fract (br.repr u i) • br i) + ∑ i, br.repr u i • br i := by
              rw [br.sum_repr u]
          _ = ∑ i, ⌊br.repr u i⌋ • (b i : V) := by
              rw [neg_add_eq_sub, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← sub_smul, Int.self_sub_fract, Int.cast_smul_eq_zsmul, hbr]
      rw [h]
      exact L.toAddSubgroup.sum_mem fun i _ ↦ L.toAddSubgroup.zsmul_mem (b i).2 _
    exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image h_cont).of_isClosed_subset
      isClosed_univ h_onto

/-! ### Positive Riemann forms and the dual lattice -/

omit [IsFullRankLattice L] in
/-- A positive Riemann form is nondegenerate. -/
lemma IsPosRiemann.nondegenerate : B.riemannForm.Nondegenerate := by
  refine .ofSeparatingLeft fun u h ↦ ?_
  by_contra hu
  have h1 := hp.riemannForm_pos u hu
  rw [h] at h1
  exact lt_irrefl _ h1

omit [IsFullRankLattice L] in
/-- Positivity of the Riemann form is open in `B`. -/
lemma IsPosRiemann.eventually_add_neg :
    ∀ᶠ A : ThetaTori.LatticeForm L in nhds 0, IsPosRiemann (B + -A) := by
  have h_cont : Continuous fun u : V ↦ B.riemannForm u (I • u) := by
    simp only [riemannForm_def]
    fun_prop
  have h_hom (r : ℝ) (x : V) :
      B.riemannForm (r • x) (I • (r • x)) = r ^ 2 * B.riemannForm x (I • x) := by
    rw [smul_comm I r x]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  obtain ⟨c, hc, h_le⟩ := exists_mul_norm_sq_le _ h_cont h_hom hp.riemannForm_pos
  filter_upwards [Metric.ball_mem_nhds (0 : RealComplexForm V) (mul_pos Real.pi_pos hc)] with A hA
  refine ⟨fun u hu ↦ ?_⟩
  have h_norm : ‖A‖ < π * c := mem_ball_zero_iff.mp hA
  have hu2 : 0 < ‖u‖ ^ 2 := by positivity
  have hI : ‖I • u‖ = ‖u‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have h_A : A.riemannForm u (I • u) < c * ‖u‖ ^ 2 := by
    refine (le_abs_self _).trans_lt ((abs_riemannForm_le A u (I • u)).trans_lt ?_)
    rw [hI, div_lt_iff₀ Real.pi_pos]
    nlinarith [mul_lt_mul_of_pos_right h_norm hu2]
  simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
  linarith [h_le u]

/-- The coordinates of `v` in a basis `b` are its pairings with the dual basis. -/
private lemma riemannForm_dualBasis {ι : Type*} [Finite ι] [DecidableEq ι] (b : Basis ι ℝ V)
    (v : V) (i : ι) :
    B.riemannForm (B.riemannForm.dualBasis hp.nondegenerate b i) v = b.repr v i := by
  have := Fintype.ofFinite ι
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The dual lattice is a full lattice: it is the `ℤ`-span of the dual basis. -/
scoped instance IsAppellHumbert.isFullRankLattice_dualLattice :
    IsFullRankLattice B.dualLattice := by
  classical
  have := ZLattice.module_free ℝ L
  have := ZLattice.module_finite ℝ L
  let br := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  have h_eq : B.dualLattice =
      span ℤ (Set.range (B.riemannForm.dualBasis hp.nondegenerate br)) := by
    rw [B.dualLattice_eq_dualSubmodule, ← dualSubmodule_span_of_basis]
    congr 1
    exact ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ).symm
  rw [h_eq]
  exact {}

/-- The characters `x ↦ 𝐞(E(x, a))`, `a` in the dual lattice, are a separating family on `V ⧸ L`. -/
lemma IsPosRiemann.isDualFamily :
    IsDualFamily L.toAddSubgroup fun (a : B.dualLattice) (x : V) ↦ 𝐞 (B.riemannForm x a) where
  periodic a := by
    have h_lin : Continuous fun x : V ↦ B.riemannForm x a :=
      (B.riemannForm.flip (a : V)).continuous_of_finiteDimensional
    refine ⟨continuous_subtype_val.comp (Real.continuous_fourierChar.comp h_lin),
      fun l hl x ↦ ?_⟩
    obtain ⟨n, hn⟩ := a.2 l hl
    have h_one : 𝐞 (B.riemannForm l a) = 1 :=
      fourierChar_eq_one_iff.2 ⟨-n, by rw [riemannForm_swap (a : V) l, hn, Int.cast_neg]⟩
    dsimp only
    simp only [map_add, LinearMap.add_apply, AddChar.map_add_eq_mul, h_one, one_mul]
  add_left a a' x := by
    rw [Submodule.coe_add, map_add (B.riemannForm x), AddChar.map_add_eq_mul, Circle.coe_mul]
  add_right a x y := by
    simp only [map_add, LinearMap.add_apply, AddChar.map_add_eq_mul, Circle.coe_mul]
  norm_eq_one a x := Circle.norm_coe _
  mem_of_forall_eq_one x hx := by
    classical
    have := ZLattice.module_free ℝ L
    have := ZLattice.module_finite ℝ L
    let b := Module.Free.chooseBasis ℤ L
    let br := b.ofZLatticeBasis ℝ L
    have hbr (i) : br i = (b i : V) := by simp [br]
    have h_coord (i) : ∃ n : ℤ, br.repr x i = n := by
      let d := B.riemannForm.dualBasis hp.nondegenerate br i
      have hd : d ∈ B.dualLattice := fun l hl ↦ ⟨b.repr ⟨l, hl⟩ i, by
        rw [riemannForm_dualBasis br l i]
        exact_mod_cast b.ofZLatticeBasis_repr_apply ℝ L ⟨l, hl⟩ i⟩
      have h1 : (𝐞 (B.riemannForm x d) : ℂ) = 1 := hx ⟨d, hd⟩
      obtain ⟨n, hn⟩ := fourierChar_eq_one_iff.1 (Circle.coe_eq_one.1 h1)
      refine ⟨-n, ?_⟩
      rw [riemannForm_swap d x, riemannForm_dualBasis br x i] at hn
      push_cast
      linarith
    choose n hn using h_coord
    have h_sum : x = ∑ i, n i • (b i : V) := by
      conv_lhs => rw [← br.sum_repr x]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hn i, Int.cast_smul_eq_zsmul, hbr]
    rw [h_sum]
    exact L.toAddSubgroup.sum_mem fun i _ ↦ L.toAddSubgroup.zsmul_mem (b i).2 _
  eq_zero_of_forall_eq_one a ha := by
    have h := eq_zero_of_forall_fourierChar_eq_one (B.riemannForm.flip (a : V)) ha
    by_contra h_ne
    have hv : (a : V) ≠ 0 := fun h0 ↦ h_ne (Subtype.ext h0)
    have h0 : B.riemannForm (I • (a : V)) a = 0 := LinearMap.congr_fun h _
    have h1 := hp.riemannForm_pos _ hv
    rw [riemannForm_swap (I • (a : V)) a, h0, neg_zero] at h1
    exact lt_irrefl _ h1

include hB hf

omit hp

/-! ### Theta functions on complex lines -/

/-- The values `‖T_u f (0)‖ = |exp(−B(u,u)/2) f(u)|` form a compact set. -/
lemma IsAppellHumbert.isCompact_range_norm_thetaShift :
    IsCompact (Set.range fun u : V ↦ ‖B.thetaShift u f 0‖) := by
  have hf_cont : Continuous f := hf.1.continuous
  refine IsZLattice.isCompact_range_of_periodic L _ ?_ fun u l hl ↦ ?_
  · simp only [thetaShift_apply]
    fun_prop
  · have h_unit : ‖exp (-((π : ℂ) * I * B.riemannForm u l)) * χ l‖ = 1 := by
      simp [norm_exp, hB.norm_eq_one l hl]
    rw [hB.thetaShift_add_eq_smul_of_mem hf u hl, Pi.smul_apply, smul_eq_mul, norm_mul, h_unit,
      one_mul]

/-- If `E(u, iu) ≤ 0`, then `f(tu) = exp(t² B(u,u)/2) f(0)`: Liouville on the line `ℂu`. -/
lemma IsAppellHumbert.apply_smul_of_nonpos (u : V) (h_nonpos : B.riemannForm u (I • u) ≤ 0)
    (t : ℂ) :
    f (t • u) = exp (t * t * B u u / 2) * f 0 := by
  have h_i : B u (I • u) = I * B u u := by rw [map_smul, smul_eq_mul]
  have h_ii : B (I • u) (I • u) = I * B (I • u) u := by rw [map_smul (B (I • u)), smul_eq_mul]
  have h_cross : (B (I • u) u).re = -(B u u).im := by rw [hB.re_symm, h_i, Complex.I_mul_re]
  have h_im : (B u u).re ≤ (B (I • u) u).im := by
    rw [riemannForm_def, h_i, div_le_iff₀ Real.two_pi_pos, zero_mul, Complex.sub_im,
      Complex.I_mul_im] at h_nonpos
    linarith
  have re_le (s : ℂ) : (B (s • u) (s • u)).re ≤ (s * s * B u u).re := by
    have h_split : s • u = s.re • u + s.im • (I • u) := by
      conv_lhs => rw [← re_add_im s]
      rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    have h_lhs : (B (s • u) (s • u)).re = s.re ^ 2 * (B u u).re
        + s.re * s.im * ((B u (I • u)).re + (B (I • u) u).re)
        + s.im ^ 2 * (B (I • u) (I • u)).re := by
      change reForm B (s • u) (s • u) = s.re ^ 2 * reForm B u u
        + s.re * s.im * (reForm B u (I • u) + reForm B (I • u) u)
        + s.im ^ 2 * reForm B (I • u) (I • u)
      rw [h_split]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    have h_rhs : (s * s * B u u).re
        = (s.re ^ 2 - s.im ^ 2) * (B u u).re - 2 * s.re * s.im * (B u u).im := by
      simp only [Complex.mul_re, Complex.mul_im]
      ring
    rw [h_lhs, h_rhs, h_ii, h_cross, h_i, Complex.I_mul_re, Complex.I_mul_re]
    nlinarith [mul_nonneg (sq_nonneg s.im) (sub_nonneg.2 h_im)]
  let g (s : ℂ) : ℂ := exp (-(s * s * B u u / 2)) * f (s • u)
  have g_diff : Differentiable ℂ g := by
    have f_diff := hf.1
    fun_prop
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C ∈ upperBounds (Set.range fun v : V ↦ ‖B.thetaShift v f 0‖) :=
    (hB.isCompact_range_norm_thetaShift hf).bddAbove
  have h_norm (v : V) : ‖B.thetaShift v f 0‖ = Real.exp (-((B v v).re / 2)) * ‖f v‖ := by
    rw [thetaShift_apply, map_zero, zero_add, zero_add, norm_mul, norm_exp, Complex.neg_re,
      Complex.div_ofNat_re]
  have g_le (s : ℂ) : ‖g s‖ ≤ C := by
    refine le_trans ?_ (hC ⟨s • u, rfl⟩)
    change ‖g s‖ ≤ ‖B.thetaShift (s • u) f 0‖
    rw [h_norm, norm_mul, norm_exp, Complex.neg_re, Complex.div_ofNat_re]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    linarith [re_le s]
  have g_const : g t = g 0 := g_diff.apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr ⟨C, Set.forall_mem_range.mpr g_le⟩) t 0
  have g_zero : g 0 = f 0 := by simp [g]
  rw [g_zero] at g_const
  have g_t : g t = exp (-(t * t * B u u / 2)) * f (t • u) := rfl
  rw [← g_const, g_t, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

omit hf in
/-- `E(iu, iv) = E(u, v)`. -/
private lemma IsAppellHumbert.riemannForm_I_smul (u v : V) :
    B.riemannForm (I • u) (I • v) = B.riemannForm u v := by
  have h1 (x y : V) : (B x (I • y)).im = (B x y).re := by rw [map_smul, smul_eq_mul, I_mul_im]
  have h2 (x y : V) : (B x (I • y)).re = -(B x y).im := by rw [map_smul, smul_eq_mul, I_mul_re]
  have h3 (x y : V) : (B (I • x) (I • y)).im = -(B y x).im := by
    rw [h1, hB.re_symm, h2]
  rw [riemannForm_def, riemannForm_def, Complex.sub_im, Complex.sub_im, h3, h3]
  ring

/-- A theta function without zeros forces `E = 0`, `χ = 1` on `L` and
`f(z) = f(0) exp(B(z,z)/2)`. -/
lemma IsAppellHumbert.eq_exp_of_ne_zero (hf_ne : ∀ z : V, f z ≠ 0) :
    B.riemannForm = 0 ∧ (∀ l ∈ L, χ l = 1) ∧ ∀ z : V, f z = exp (B z z / 2) * f 0 := by
  -- on every complex line, apply `apply_smul_of_nonpos` to `f` or to `f⁻¹`
  have h_inv : f⁻¹ ∈ (-B).thetaSpace χ⁻¹ := by
    refine ⟨hf.1.inv hf_ne, fun l hl w ↦ ?_⟩
    have h_exp : exp ((-B) l w + (-B) l l / 2) = (exp (B l w + B l l / 2))⁻¹ := by
      rw [← exp_neg]
      congr 1
      simp only [_root_.neg_apply]
      ring
    simp only [Pi.inv_apply, hf.2 l hl w, h_exp, mul_inv]
  have on_line (z : V) (t : ℂ) : f (t • z) = exp (t * t * B z z / 2) * f 0 := by
    rcases le_total (B.riemannForm z (I • z)) 0 with hle | hge
    · exact hB.apply_smul_of_nonpos hf z hle t
    · have h := hB.neg.apply_smul_of_nonpos h_inv z
        (by rw [map_neg, LinearMap.neg_apply, LinearMap.neg_apply]; linarith) t
      simp only [Pi.inv_apply, _root_.neg_apply] at h
      apply inv_injective
      rw [h, mul_inv, ← exp_neg]
      congr 2
      ring
  have h_null (z : V) : B.riemannForm z (I • z) = 0 := by
    have h1 := on_line z I
    have h2 := on_line (I • z) 1
    rw [one_smul, h1] at h2
    have h3 := congrArg (‖·‖) (mul_right_cancel₀ (hf_ne 0) h2)
    simp only [norm_exp, Real.exp_eq_exp, I_mul_I, one_mul, neg_one_mul, Complex.neg_re,
      Complex.div_ofNat_re] at h3
    have h4 : 2 * π * B.riemannForm z (I • z) = 0 := by
      rw [two_pi_mul_riemannForm_I_smul]
      linarith
    exact (mul_eq_zero.mp h4).resolve_left Real.two_pi_pos.ne'
  have h_sym (u v : V) : B.riemannForm u (I • v) = B.riemannForm v (I • u) := by
    rw [riemannForm_swap (I • v) u, ← hB.riemannForm_I_smul (I • v) u, smul_smul, I_mul_I,
      neg_one_smul, map_neg, LinearMap.neg_apply, neg_neg]
  have h_zero (u v : V) : B.riemannForm u (I • v) = 0 := by
    have h := h_null (u + v)
    simp only [smul_add, map_add, LinearMap.add_apply] at h
    linarith [h_null u, h_null v, h_sym u v]
  refine ⟨LinearMap.ext₂ fun u v ↦ ?_, fun l hl ↦ ?_, fun z ↦ by simpa using on_line z 1⟩
  · have hv : v = I • (-(I • v)) := by rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]
    rw [hv]
    exact h_zero u _
  · have h1 := hf.2 l hl 0
    have h2 := on_line l 1
    rw [one_smul, one_mul, one_mul] at h2
    rw [zero_add, map_zero, zero_add, h2] at h1
    refine mul_right_cancel₀ (mul_ne_zero (exp_ne_zero (B l l / 2)) (hf_ne 0)) ?_
    rw [one_mul, ← mul_assoc]
    exact h1.symm

omit hf

end New

end
