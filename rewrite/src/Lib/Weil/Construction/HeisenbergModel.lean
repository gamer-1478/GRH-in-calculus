import Lib.General.Analysis.HolomorphicIntegrals

/-!
# Heisenberg translations, vacua, the integrable reproducing model and Schur's lemma

Model. `W` is an abelian group of points (ℝⁿ × ℝⁿ, or adelic coordinates), `β` an explicit phase,
and `ρ x` the twisted translation `v ↦ (z ↦ β x z · v (z - x))`. A *vacuum* `e` is a function playing
the role of the Gaussian. The model space consists of the integrable functions reproduced by the
kernel `β y x · e (x - y)`, normed by the integral `∫ ‖v‖`; the pairing is `∫ conj v · w`.
Irreducibility is the identity `∫ v y • ρ y w = w 0 • v`, checked on translates of the vacuum by one
integral. The last section gives the form on ℝⁿ: translations, modulations, the Heisenberg group of
triples `(a, b, phase)` and the Gaussian vacuum.
-/

noncomputable section

/-! ## The data -/

section Heisenberg

open MeasureTheory ComplexConjugate

variable (W : Type*) [AddCommGroup W] [TopologicalSpace W]

/-- A continuous phase `β` on `W × W`, multiplicative in each variable and trivial on the
diagonal. -/
structure New.Heisenberg where
  /-- The phase `β x y`. -/
  β : W → W → ℂ
  /-- `β` is multiplicative in its first variable. -/
  add_left (x x' y : W) : β (x + x') y = β x y * β x' y
  /-- `β` is multiplicative in its second variable. -/
  add_right (x y y' : W) : β x (y + y') = β x y * β x y'
  /-- `β` is `1` on the diagonal. -/
  self_eq_one (x : W) : β x x = 1
  /-- The values of `β` have modulus one. -/
  norm_eq_one (x y : W) : ‖β x y‖ = 1
  /-- `β` is jointly continuous. -/
  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace New.Heisenberg

variable {W} [MeasurableSpace W]
  (H : Heisenberg W) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- Isometric operators `ρ x` on `X` with `ρ x ∘ ρ y = β x y • ρ (x + y)`, jointly continuous. -/
structure Rep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator attached to the point `x`. -/
  ρ : W → X →L[ℂ] X
  /-- The composition law. -/
  mul (x y : W) (v : X) : ρ x (ρ y v) = β H x y • ρ (x + y) v
  /-- Each `ρ x` is an isometry. -/
  norm_map (x : W) (v : X) : ‖ρ x v‖ = ‖v‖
  /-- Joint continuity. -/
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

/-- A vacuum for `β` and `μ`: a continuous integrable even real function with `e 0 = 1` whose
twisted self-convolution is `e y * e x`. -/
class IsVacuum where
  /-- `e` is continuous. -/
  cont : Continuous e
  /-- `e 0 = 1`. -/
  apply_zero : e 0 = 1
  /-- `e` is even. -/
  apply_neg (x : W) : e (-x) = e x
  /-- `e` is real-valued. -/
  conj_apply (x : W) : conj (e x) = e x
  /-- The twisted convolution identity. -/
  twisted_conv (y x : W) :
      ∫ z : W, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  /-- `e` is integrable. -/
  integrable : Integrable e μ

/-- A group `G` moving the points of `W` preserving `β` and `μ`, with multipliers `Δ g` turning the
double integral of three vacua into the cocycle `c g h` (by default `1`). -/
structure MultiplierAction (G : Type*) [Group G] [TopologicalSpace G] [DistribMulAction G W]
    (c : G → G → ℂ := 1) where
  /-- The action preserves `β`. -/
  beta_smul (g : G) (x y : W) : β H (g • x) (g • y) = β H x y
  /-- The action preserves `μ`. -/
  measurePreserving (g : G) : MeasurePreserving (g • ·) μ μ
  /-- The multiplier. -/
  Δ : G → ℂ
  /-- The multiplier is continuous. -/
  continuous_delta : Continuous Δ
  /-- The multiplier is `1` at the identity. -/
  Δ_one : Δ 1 = 1
  /-- Inverses give complex conjugates. -/
  Δ_inv (g : G) : Δ g⁻¹ = conj (Δ g)
  /-- The cocycle integral. -/
  cocycle (g h : G) :
      Δ g * Δ h * Δ (g * h)⁻¹ *
        ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * β H x y * e (x + y) ∂μ ∂μ = c g h

end New.Heisenberg

end Heisenberg

/-! ## Phase identities and norms of a vacuum -/

section HeisenbergBasic

open MeasureTheory Complex

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  (R : H.Rep X) (x y : W) (w : X) {mW : MeasurableSpace W} {μ : Measure W} {e : W → ℂ}

attribute [fun_prop] cont Rep.cont

@[simp]
lemma beta_ne_zero : H.β x y ≠ 0 := fun h ↦ by
  have hn := H.norm_eq_one x y
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

@[simp]
lemma beta_zero_left : H.β 0 y = 1 := by
  have h : H.β 0 y * H.β 0 y = H.β 0 y * 1 := by rw [← H.add_left, add_zero, mul_one]
  exact mul_left_cancel₀ (beta_ne_zero 0 y) h

@[simp]
lemma beta_mul_beta : H.β x y * H.β y x = 1 := by
  have h := H.self_eq_one (x + y)
  rw [H.add_left, H.add_right, H.add_right, H.self_eq_one, H.self_eq_one, one_mul, mul_one] at h
  exact h

@[simp]
lemma beta_zero_right : H.β y 0 = 1 := by
  have h := beta_mul_beta (H := H) 0 y
  rwa [beta_zero_left, one_mul] at h

@[simp]
lemma beta_neg_left : H.β (-x) y = H.β y x := by
  have h : H.β x y * H.β (-x) y = H.β x y * H.β y x := by
    rw [← H.add_left, add_neg_cancel, beta_zero_left, beta_mul_beta]
  exact mul_left_cancel₀ (beta_ne_zero x y) h

@[simp]
lemma beta_neg_right : H.β x (-y) = H.β y x := by
  have h : H.β x (-y) * H.β x y = H.β y x * H.β x y := by
    rw [← H.add_right, neg_add_cancel, beta_zero_right, beta_mul_beta]
  exact mul_right_cancel₀ (beta_ne_zero x y) h

@[simp]
lemma conj_beta : starRingEnd ℂ (H.β x y) = H.β y x := by
  -- a number of modulus one times its conjugate is one
  have h : H.β x y * starRingEnd ℂ (H.β x y) = H.β x y * H.β y x := by
    rw [mul_conj', H.norm_eq_one, beta_mul_beta, ofReal_one, one_pow]
  exact mul_left_cancel₀ (beta_ne_zero x y) h

/-- In a Heisenberg representation, `ρ 0` is the identity. -/
@[simp]
lemma Rep.rho_zero_apply : R.ρ 0 w = w := by
  have h : R.ρ 0 (R.ρ 0 w - w) = 0 := by
    rw [map_sub, R.mul, beta_zero_left, one_smul, add_zero, sub_self]
  have hn := R.norm_map 0 (R.ρ 0 w - w)
  rw [h, norm_zero] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp hn.symm)

/-- A vacuum has `L²` norm one: its convolution identity at the origin. -/
lemma IsVacuum.integral_norm_sq_eq_one (he : H.IsVacuum μ e) : ∫ x : W, ‖e x‖ ^ 2 ∂μ = 1 := by
  have h0 := he.twisted_conv 0 0
  have h_point (z : W) :
      e z * (H.β z 0 * (H.β (z + 0) 0 * e (0 - (z + 0)))) = ((‖e z‖ ^ 2 : ℝ) : ℂ) := by
    rw [beta_zero_right, beta_zero_right, one_mul, one_mul, add_zero, zero_sub, he.apply_neg,
      ofReal_pow, ← mul_conj', he.conj_apply]
  rw [integral_congr_ae (.of_forall h_point), integral_complex_ofReal, he.apply_zero,
    mul_one] at h0
  exact_mod_cast h0

/-- A vacuum is bounded by one: put `y = x` in the convolution identity. -/
lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) : ‖e x‖ ≤ 1 := by
  have h_point (z : W) : ‖e z * (H.β z x * (H.β (z + x) x * e (x - (z + x))))‖ = ‖e z‖ ^ 2 := by
    rw [show x - (z + x) = -z by abel, he.apply_neg]
    simp only [norm_mul, H.norm_eq_one, one_mul, sq]
  have h := norm_integral_le_integral_norm (μ := μ)
    fun z ↦ e z * (H.β z x * (H.β (z + x) x * e (x - (z + x))))
  rw [he.twisted_conv, integral_congr_ae (.of_forall h_point), he.integral_norm_sq_eq_one,
    norm_mul, ← sq] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

end New.Heisenberg

end HeisenbergBasic

/-! ## Moving a representation by a group element -/

namespace New.Heisenberg.Rep

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W]
  {μ : MeasureTheory.Measure W} {e : W → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X)
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (A : H.MultiplierAction μ e G c) (g : G)

/-- The representation `x ↦ R.ρ (g • x)`. -/
@[simps]
def moveBy : H.Rep X where
  ρ x := R.ρ (g • x)
  mul x y v := by rw [R.mul, A.beta_smul, smul_add]
  norm_map x v := R.norm_map _ v
  cont := R.cont.comp (((continuous_const_smul g).comp continuous_fst).prodMk continuous_snd)

@[simp]
lemma moveBy_one : R.moveBy A 1 = R := by simp [moveBy]

end New.Heisenberg.Rep

/-! ## The integrable reproducing model -/

section Model

open MeasureTheory ComplexConjugate Subtype LinearMap DFunLike Filter Topology

namespace New.Heisenberg

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  (H : Heisenberg W) [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W}
  {e : W → ℂ} [he : IsVacuum H μ e]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-! ### The space and its norm -/

variable {H} in
omit [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] in
include he in
/-- The reproducing kernel has modulus at most one. -/
lemma IsVacuum.norm_beta_mul_le_one (x y : W) : ‖H.β y x * e (x - y)‖ ≤ 1 := by
  rw [norm_mul, H.norm_eq_one, one_mul]
  exact he.norm_le_one (x - y)

variable {H} in
include he in
omit [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] in
/-- Multiplying by the reproducing kernel does not increase the modulus. -/
lemma IsVacuum.norm_mul_beta_mul_le (x y : W) (a : ℂ) : ‖a * (H.β y x * e (x - y))‖ ≤ ‖a‖ := by
  refine (norm_mul_le _ _).trans ?_
  exact (mul_le_mul_of_nonneg_left (norm_beta_mul_le_one x y) (norm_nonneg a)).trans_eq (mul_one _)

/-- An integrable function times the reproducing kernel is integrable. -/
lemma IsVacuum.integrable_mul_kernel (x : W) {f : W → ℂ} (hf : Integrable f μ) :
    Integrable (fun y : W ↦ f y * (H.β y x * e (x - y))) μ := by
  have h_cont : Continuous e := he.cont
  have h_meas : AEStronglyMeasurable (fun y : W ↦ H.β y x * e (x - y)) μ :=
    (by fun_prop : Continuous fun y : W ↦ H.β y x * e (x - y)).aestronglyMeasurable
  exact hf.norm.mono' (hf.aestronglyMeasurable.mul h_meas)
    (.of_forall fun y ↦ norm_mul_beta_mul_le x y (f y))

/-- The integrable functions with `v x = ∫ v y β(y, x) e(x - y)`. -/
def IsVacuum.modelSubmodule : Submodule ℂ (W → ℂ) where
  carrier := {v : W → ℂ | Integrable v μ ∧ ∀ x : W, ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x}
  add_mem' {v w} hv hw := ⟨hv.1.add hw.1, fun x ↦ by
    simp only [Pi.add_apply, add_mul]
    rw [integral_add (integrable_mul_kernel H x hv.1) (integrable_mul_kernel H x hw.1),
      hv.2, hw.2]⟩
  zero_mem' := ⟨integrable_zero _ _ _, fun x ↦ by
    simp only [Pi.zero_apply, zero_mul, integral_zero]⟩
  smul_mem' a v hv := ⟨hv.1.smul a, fun x ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, hv.2]⟩

/-- The reproducing model as a type. -/
def IsVacuum.Model : Type _ := ↥he.modelSubmodule

deriving instance AddCommGroup, Module ℂ for (he.Model)

instance : CoeFun he.Model fun _ ↦ W → ℂ := ⟨val⟩

/-- The norm of a model function is the integral of its modulus. It vanishes only on `0`, since a
function that vanishes almost everywhere has vanishing reproducing integrals. -/
def IsVacuum.l1Norm : AddGroupNorm he.Model where
  toFun v := ∫ x : W, ‖v.1 x‖ ∂μ
  map_zero' := by
    change ∫ _ : W, ‖(0 : ℂ)‖ ∂μ = 0
    rw [norm_zero, integral_zero]
  add_le' v w := by
    change ∫ x : W, ‖v.1 x + w.1 x‖ ∂μ ≤ (∫ x : W, ‖v.1 x‖ ∂μ) + ∫ x : W, ‖w.1 x‖ ∂μ
    rw [← integral_add v.2.1.norm w.2.1.norm]
    exact integral_mono (v.2.1.add w.2.1).norm (v.2.1.norm.add w.2.1.norm)
      fun x ↦ norm_add_le _ _
  neg' v := by
    change ∫ x : W, ‖-(v.1 x)‖ ∂μ = ∫ x : W, ‖v.1 x‖ ∂μ
    simp only [norm_neg]
  eq_zero_of_map_eq_zero' v hv := by
    have h_ae := (integral_eq_zero_iff_of_nonneg (fun x ↦ norm_nonneg (v.1 x)) v.2.1.norm).1 hv
    refine Subtype.ext (funext fun x ↦ ?_)
    change v.1 x = 0
    rw [← v.2.2 x]
    refine integral_eq_zero_of_ae (h_ae.mono fun y hy ↦ ?_)
    change v.1 y * _ = 0
    rw [norm_eq_zero.mp hy, zero_mul]

instance : NormedAddCommGroup he.Model := (IsVacuum.l1Norm H).toNormedAddCommGroup

instance : NormedSpace ℂ he.Model where
  norm_smul_le a v := le_of_eq <|
    (integral_congr_ae (.of_forall fun x ↦ norm_mul a (v.1 x))).trans (integral_const_mul _ _)

variable [μ.IsAddHaarMeasure]

/-- The class of a model function in `L¹(W, μ)`. -/
def IsVacuum.toL1 : he.Model →ₗ[ℂ] W →₁[μ] ℂ where
  toFun v := v.2.1.toL1
  map_add' v w := Integrable.toL1_add _ _ v.2.1 w.2.1
  map_smul' a v := Integrable.toL1_smul _ v.2.1 a

namespace IsVacuum

variable {H} (x : W) (v w : Model H)

section

omit [μ.IsAddHaarMeasure]

@[simp]
lemma add_apply : (v + w) x = v x + w x := rfl

@[simp]
lemma smul_apply (c : ℂ) : (c • v) x = c * v x := rfl

@[simp]
lemma zero_apply : (0 : Model H) x = 0 := rfl

@[ext]
lemma ext {v w : Model H} : (∀ x : W, v x = w x) → v = w := Subtype.ext ∘ funext

/-- The norm is the `L¹` norm, by definition. -/
lemma norm_eq_integral_norm : ‖v‖ = ∫ x : W, ‖v x‖ ∂μ := rfl

lemma Model.integrable : Integrable (⇑v) μ := And.left v.prop

/-- The reproducing identity. -/
lemma Model.integral_mul_beta_mul_eq : ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ = v x :=
  And.right v.prop x

end

omit [μ.IsAddHaarMeasure] in
/-- A model function is bounded by its integral norm. -/
@[local simp]
lemma norm_apply_le : ‖v x‖ ≤ ‖v‖ := by
  have h := norm_integral_le_of_norm_le (μ := μ) (f := fun y ↦ v y * (H.β y x * e (x - y)))
    v.integrable.norm (.of_forall fun y ↦ norm_mul_beta_mul_le x y (v y))
  rwa [v.integral_mul_beta_mul_eq] at h

section

omit [μ.IsAddHaarMeasure]

/-- Model functions are continuous: dominated convergence in the reproducing integral. -/
@[fun_prop]
lemma continuous : Continuous v := by
  have h_cont : Continuous e := he.cont
  have h_int : Continuous fun x : W ↦ ∫ y : W, v y * (H.β y x * e (x - y)) ∂μ :=
    continuous_of_dominated (bound := fun y ↦ ‖v y‖)
      (fun x ↦ (integrable_mul_kernel H x v.integrable).aestronglyMeasurable)
      (fun x ↦ .of_forall fun y ↦ norm_mul_beta_mul_le x y (v y))
      v.integrable.norm (.of_forall fun y ↦ by fun_prop)
  exact h_int.congr fun x ↦ v.integral_mul_beta_mul_eq x

/-! ### Twisted translations, the vacuum and the pairing -/

end

/-- The twisted translate `x ↦ β(y, x) v(x - y)`; it is again reproduced by the kernel. -/
def twistedShift (y : W) (v : Model H) : Model H :=
  ⟨fun x ↦ H.β y x * v (x - y),
    (v.integrable.comp_sub_right y).bdd_mul (c := 1)
      (by fun_prop : Continuous fun x : W ↦ H.β y x).aestronglyMeasurable
      (.of_forall fun x ↦ (H.norm_eq_one y x).le),
    fun x ↦ by
      dsimp only
      rw [← integral_add_left_eq_self _ y, ← v.integral_mul_beta_mul_eq (x - y),
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      have h1 : H.β y (y + z) = H.β y z := by rw [H.add_right, H.self_eq_one, one_mul]
      have h2 : H.β z (x - y) = H.β z x * H.β y z := by
        rw [sub_eq_add_neg, H.add_right, beta_neg_right]
      dsimp only
      rw [h1, h2, H.add_left, add_sub_cancel_left, sub_add_eq_sub_sub]
      ring⟩

/-- Twisted translation preserves the integral norm. -/
lemma norm_twistedShift (y : W) (v : Model H) : ‖twistedShift y v‖ = ‖v‖ := by
  have h_point (x : W) : ‖H.β y x * v (x - y)‖ = ‖v (x - y)‖ := by
    rw [norm_mul, H.norm_eq_one, one_mul]
  exact (integral_congr_ae (.of_forall h_point)).trans
    (integral_sub_right_eq_self (fun x : W ↦ ‖v x‖) y)

/-- Twisted translation is continuous in the point, in the integral norm (Scheffé: the norms are
constant and the values converge pointwise). -/
lemma continuous_twistedShift (v : Model H) : Continuous fun t : W ↦ twistedShift t v := by
  refine continuous_iff_continuousAt.2 fun a ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  set f : W → W → ℂ := fun t x ↦ twistedShift t v x with hf
  have h_int (t : W) : Integrable (f t) μ := (twistedShift t v).integrable
  have h_sub (t : W) : Integrable (fun x ↦ ‖f t x - f a x‖) μ := ((h_int t).sub (h_int a)).norm
  have h_mass (t : W) : ∫ x : W, ‖f t x‖ ∂μ = ‖v‖ := norm_twistedShift t v
  have h_cont (x : W) : Continuous fun t : W ↦ f t x := by
    have hv : Continuous v := continuous v
    change Continuous fun t : W ↦ H.β t x * v (x - t)
    fun_prop
  -- the defect `‖f t‖ + ‖f a‖ - ‖f t - f a‖` lies between `0` and `2 ‖f a‖`
  have h_lim : Tendsto (fun t ↦ ∫ x : W, (‖f t x‖ + ‖f a x‖ - ‖f t x - f a x‖) ∂μ) (𝓝 a)
      (𝓝 (∫ x : W, 2 * ‖f a x‖ ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ 2 * ‖f a x‖)
      (.of_forall fun t ↦
        (((h_int t).norm.add (h_int a).norm).sub (h_sub t)).aestronglyMeasurable)
      (.of_forall fun t ↦ .of_forall fun x ↦ ?_) ((h_int a).norm.const_mul 2)
      (.of_forall fun x ↦ ?_)
    · have h1 := norm_sub_le (f t x) (f a x)
      have h2 := norm_sub_norm_le (f t x) (f a x)
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
    · have h : Continuous fun t ↦ ‖f t x‖ + ‖f a x‖ - ‖f t x - f a x‖ :=
        ((h_cont x).norm.add continuous_const).sub ((h_cont x).sub continuous_const).norm
      have h' := h.tendsto a
      simp only [sub_self, norm_zero, sub_zero, ← two_mul] at h'
      exact h'
  have h_add (t : W) : Integrable (fun x ↦ ‖f t x‖ + ‖f a x‖) μ :=
    (h_int t).norm.add (h_int a).norm
  have h_value (t : W) : ∫ x : W, (‖f t x‖ + ‖f a x‖ - ‖f t x - f a x‖) ∂μ =
      2 * ‖v‖ - ‖twistedShift t v - twistedShift a v‖ := by
    rw [integral_sub (h_add t) (h_sub t),
      integral_add (h_int t).norm (h_int a).norm, h_mass, h_mass, ← two_mul]
    rfl
  rw [integral_const_mul, h_mass] at h_lim
  have h := (tendsto_const_nhds (x := 2 * ‖v‖)).sub (h_lim.congr h_value)
  simpa only [sub_sub_cancel, sub_self] using h

/-- The Heisenberg representation on the model: `ρ y v = (x ↦ β(y, x) v(x - y))`. -/
def heisenbergRep : H.Rep he.Model :=
  let ρ (y : W) : he.Model →L[ℂ] he.Model :=
    LinearMap.mkContinuous
      { toFun := twistedShift y
        map_add' := fun v w ↦ ext fun x ↦ mul_add (H.β y x) (v (x - y)) (w (x - y))
        map_smul' := fun a v ↦ ext fun x ↦ mul_left_comm (H.β y x) a (v (x - y)) }
      1 fun v ↦ by
        rw [one_mul]
        exact (norm_twistedShift y v).le
  { ρ := ρ
    mul := fun x y v ↦ ext fun z ↦ by
      change H.β x z * (H.β y (z - x) * v (z - x - y)) =
        H.β x y * (H.β (x + y) z * v (z - (x + y)))
      have h : H.β y (z - x) = H.β y z * H.β x y := by
        rw [sub_eq_add_neg, H.add_right, beta_neg_right]
      rw [sub_sub, h, H.add_left]
      ring
    norm_map := fun y v ↦ norm_twistedShift y v
    cont := continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun y ↦ (AddMonoidHomClass.isometry_of_norm (ρ y) (norm_twistedShift y)).lipschitz)
      fun v ↦ continuous_twistedShift v }

/-- The operator `v ↦ (z ↦ β x z · v (z - x))`. -/
abbrev heisenbergOp : Model H →L[ℂ] Model H := heisenbergRep.ρ x

section

omit [μ.IsAddHaarMeasure]

/-- The vacuum as an element of the model. -/
def vacElem : Model H :=
  ⟨e, he.integrable, fun x ↦ by
    simpa only [beta_zero_right, one_mul, add_zero, he.apply_zero] using he.twisted_conv 0 x⟩

/-- Evaluation at `x`, bounded by `norm_apply_le`. -/
def valueAt : Model H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ v x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ (norm_apply_le x v).trans_eq (one_mul _).symm

/-- The integral operator `v ↦ (x ↦ ∫ σ(v y) K(y) x dμ y)` of a bounded family `K`. -/
def kernelIntegral (σ : ℂ →+* ℂ) [RingHomIsometric σ] (K : W → X →L[ℂ] Y)
    (hK : ∀ x : X, Continuous (K · x)) (hC : ∀ (y : W) (x : X), ‖K y x‖ ≤ ‖x‖) :
    he.Model →SL[σ] X →L[ℂ] Y :=
  have h_bound (v : he.Model) (x : X) (y : W) : ‖σ (v y) • K y x‖ ≤ ‖v y‖ * ‖x‖ := by
    rw [norm_smul, RingHomIsometric.norm_map]
    exact mul_le_mul_of_nonneg_left (hC y x) (norm_nonneg _)
  have h_int (v : he.Model) (x : X) : Integrable (fun y : W ↦ σ (v y) • K y x) μ :=
    (v.integrable.norm.mul_const ‖x‖).mono'
      ((σ.isometry.continuous.comp (continuous v)).smul (hK x)).aestronglyMeasurable
      (.of_forall (h_bound v x))
  let op (v : he.Model) : X →L[ℂ] Y :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ ∫ y : W, σ (v y) • K y x ∂μ
        map_add' := fun x x' ↦ by
          simp only [map_add, smul_add]
          exact integral_add (h_int v x) (h_int v x')
        map_smul' := fun a x ↦ by
          simp only [map_smul, RingHom.id_apply, smul_comm _ a]
          exact integral_smul a _ }
      ‖v‖ fun x ↦ (norm_integral_le_of_norm_le (v.integrable.norm.mul_const ‖x‖)
        (.of_forall (h_bound v x))).trans_eq (integral_mul_const _ _)
  LinearMap.mkContinuous
    { toFun := op
      map_add' := fun v w ↦ ContinuousLinearMap.ext fun x ↦ by
        change ∫ y : W, σ (v y + w y) • K y x ∂μ =
          (∫ y : W, σ (v y) • K y x ∂μ) + ∫ y : W, σ (w y) • K y x ∂μ
        simp only [map_add, add_smul]
        exact integral_add (h_int v x) (h_int w x)
      map_smul' := fun a v ↦ ContinuousLinearMap.ext fun x ↦ by
        change ∫ y : W, σ (a * v y) • K y x ∂μ = σ a • ∫ y : W, σ (v y) • K y x ∂μ
        simp only [map_mul, mul_smul]
        exact integral_smul (σ a) _ }
    1 fun v ↦ by
      rw [one_mul]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg v) fun x ↦
        (norm_integral_le_of_norm_le (v.integrable.norm.mul_const ‖x‖)
          (.of_forall (h_bound v x))).trans_eq (integral_mul_const _ _)

/-- The pairing `⟨v, w⟩ = ∫ conj(v) w dμ`, conjugate-linear in `v`. -/
def modelInner : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ :=
  have h_bound (v w : Model H) (x : W) : ‖conj (v x) * w x‖ ≤ ‖v‖ * ‖w x‖ := by
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right (norm_apply_le x v) (norm_nonneg _)
  have h_int (v w : Model H) : Integrable (fun x : W ↦ conj (v x) * w x) μ :=
    (w.integrable.norm.const_mul ‖v‖).mono'
      ((Complex.continuous_conj.comp (continuous v)).mul (continuous w)).aestronglyMeasurable
      (.of_forall (h_bound v w))
  LinearMap.mkContinuous₂
    (LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ ∫ x : W, conj (v x) * w x ∂μ)
      (fun v v' w ↦ by
        simp only [add_apply, map_add, add_mul]
        exact integral_add (h_int v w) (h_int v' w))
      (fun a v w ↦ by
        simp only [smul_apply, map_mul, mul_assoc, smul_eq_mul]
        exact integral_const_mul _ _)
      (fun v w w' ↦ by
        simp only [add_apply, mul_add]
        exact integral_add (h_int v w) (h_int v w'))
      (fun a v w ↦ by
        simp only [smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ a]
        exact integral_const_mul _ _))
    1 fun v w ↦ by
      rw [one_mul]
      exact (norm_integral_le_of_norm_le (w.integrable.norm.const_mul ‖v‖)
        (.of_forall (h_bound v w))).trans_eq (integral_const_mul _ _)

@[simp]
lemma valueAt_apply : valueAt x v = v x := rfl

@[simp]
lemma vacElem_apply : he.vacElem x = e x := rfl

end

@[simp]
lemma heisenbergOp_apply (y : W) : heisenbergOp y v x = H.β y x * v (x - y) := rfl

attribute [irreducible] heisenbergRep

omit [μ.IsAddHaarMeasure] in
/-- Model functions are square integrable, being bounded and integrable. -/
lemma integrable_norm_sq : Integrable (‖v ·‖ ^ 2) μ :=
  (v.integrable.norm.bdd_mul (c := ‖v‖) (continuous v).norm.aestronglyMeasurable
    (.of_forall fun x ↦ (norm_norm (v x)).trans_le (norm_apply_le x v))).congr
    (.of_forall fun x ↦ (sq ‖v x‖).symm)

omit [μ.IsAddHaarMeasure] in
@[local simp]
lemma modelInner_apply : modelInner v w = ∫ x : W, conj (v x) * w x ∂μ := rfl

omit [μ.IsAddHaarMeasure] in
/-- The pairing is Hermitian. -/
lemma conj_modelInner : conj (modelInner v w) = modelInner w v := by
  rw [modelInner_apply, modelInner_apply, ← integral_conj]
  exact integral_congr_ae (.of_forall fun x ↦ by
    simp only [map_mul, starRingEnd_self_apply, mul_comm])

/-- The twisted translations preserve the pairing. -/
lemma modelInner_heisenbergOp :
    modelInner (heisenbergOp x v) (heisenbergOp x w) = modelInner v w := by
  have h_point (y : W) : conj (heisenbergOp x v y) * heisenbergOp x w y =
      conj (v (y - x)) * w (y - x) := by
    rw [heisenbergOp_apply, heisenbergOp_apply, map_mul, conj_beta, mul_mul_mul_comm,
      beta_mul_beta, one_mul]
  rw [modelInner_apply, modelInner_apply, integral_congr_ae (.of_forall h_point)]
  exact integral_sub_right_eq_self (fun y : W ↦ conj (v y) * w y) x

/-- Pairing with a translate of the vacuum evaluates. -/
@[simp]
lemma modelInner_heisenbergOp_vacElem : modelInner (heisenbergOp x vacElem) v = v x := by
  rw [modelInner_apply, ← v.integral_mul_beta_mul_eq x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  have hev : e (y - x) = e (x - y) := by rw [← he.apply_neg, neg_sub]
  dsimp only
  rw [heisenbergOp_apply, vacElem_apply, map_mul, conj_beta, he.conj_apply, hev, mul_comm]

omit [μ.IsAddHaarMeasure] in
lemma modelInner_self : modelInner v v = ∫ x : W, ‖v x‖ ^ 2 ∂μ := by
  simp only [modelInner_apply, Complex.conj_mul']
  norm_cast

/-- The pairing is definite. -/
lemma eq_zero_of_modelInner_self {v : he.Model} (h : he.modelInner v v = 0) : v = 0 := by
  have h0 : ∫ x : W, ‖v x‖ ^ 2 ∂μ = 0 := by exact_mod_cast (modelInner_self v).symm.trans h
  have h_ae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg ‖v x‖)
    (integrable_norm_sq v)).1 h0
  rw [← norm_eq_zero, norm_eq_integral_norm]
  exact integral_eq_zero_of_ae (h_ae.mono fun x hx ↦ pow_eq_zero_iff two_ne_zero |>.1 hx)

end IsVacuum

/-- Completeness: a Cauchy sequence converges uniformly (by `norm_apply_le`) and in `L¹`; the two
limits agree almost everywhere, and the reproducing identity passes to the limit. -/
instance : CompleteSpace he.Model := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_pt (x : W) : CauchySeq fun n ↦ u n x := by
    refine Metric.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
    refine ⟨N, fun m hm n hn ↦ lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact IsVacuum.norm_apply_le x (u m - u n)
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (h_pt x)
  have h_iso : Isometry (IsVacuum.toL1 H (μ := μ) (e := e)) :=
    AddMonoidHomClass.isometry_of_norm _ fun v ↦
      L1.norm_of_fun_eq_integral_norm v.2.1
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete (h_iso.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨φ, hφ, h_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  have h_eq : f =ᵐ[μ] F := by
    filter_upwards [h_ae, ae_all_iff.2 fun n ↦ (u n).2.1.coeFn_toL1] with x hx hn
    exact tendsto_nhds_unique ((hf x).comp hφ.tendsto_atTop) (hx.congr fun n ↦ hn (φ n))
  have h_int : Integrable f μ := (L1.integrable_coeFn F).congr h_eq.symm
  have h_dist : Tendsto (fun n ↦ ∫ y : W, ‖u n y - f y‖ ∂μ) atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.1 hF).congr fun n ↦ ?_
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (IsVacuum.toL1 H (u n)) F, (u n).2.1.coeFn_toL1, h_eq]
      with y h1 h2 h3
    refine congrArg norm (h1.trans ?_)
    rw [Pi.sub_apply, h3]
    exact congrArg (· - F y) h2
  have h_repr (x : W) : ∫ y : W, f y * (H.β y x * e (x - y)) ∂μ = f x := by
    have h1 : Tendsto (fun n ↦ ∫ y : W, u n y * (H.β y x * e (x - y)) ∂μ) atTop
        (𝓝 (∫ y : W, f y * (H.β y x * e (x - y)) ∂μ)) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_dist)
      rw [← integral_sub (IsVacuum.integrable_mul_kernel H x (u n).integrable)
        (IsVacuum.integrable_mul_kernel H x h_int)]
      refine norm_integral_le_of_norm_le ((u n).integrable.sub h_int).norm
        (.of_forall fun y ↦ ?_)
      rw [← sub_mul]
      exact IsVacuum.norm_mul_beta_mul_le x y _
    exact tendsto_nhds_unique (h1.congr fun n ↦ (u n).integral_mul_beta_mul_eq x) (hf x)
  exact ⟨⟨f, h_int, h_repr⟩, tendsto_iff_norm_sub_tendsto_zero.2 h_dist⟩

variable {H} [CompleteSpace X]
  (R : H.Rep X) (T : X →L[ℂ] Y) (x : W) (v w : IsVacuum.Model H) (f : X) [CompleteSpace Y]

/-! ### The integrated action -/

/-- The integrated action `(v, f) ↦ ∫ v(y) R.ρ y f dμ(y)`. -/
def Rep.integrated : he.Model →L[ℂ] X →L[ℂ] X :=
  he.kernelIntegral (RingHom.id ℂ) R.ρ
    (fun f ↦ R.cont.comp (continuous_id.prodMk continuous_const))
    (fun y f ↦ (R.norm_map y f).le)

omit [μ.IsAddHaarMeasure] [CompleteSpace X] in
lemma Rep.integrated_apply : R.integrated v f = ∫ y : W, v y • R.ρ y f ∂μ := rfl

omit [μ.IsAddHaarMeasure] in
/-- A bounded operator passes under the integral. -/
lemma Rep.map_integrated_eq_integral : T (R.integrated v f) = ∫ y : W, v y • T (R.ρ y f) ∂μ := by
  have h_int : Integrable (fun y : W ↦ v y • R.ρ y f) μ :=
    v.integrable.smul_bdd ‖f‖
      (R.cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
      (.of_forall fun y ↦ (R.norm_map y f).le)
  rw [R.integrated_apply, ← T.integral_comp_comm h_int]
  exact integral_congr_ae (.of_forall fun y ↦ T.map_smul _ _)

/-- Translating `v` amounts to applying `R.ρ x` outside: substitute `y = x + z`. -/
@[simp]
lemma Rep.integrated_heisenbergOp :
    R.integrated (he.heisenbergOp x v) f = R.ρ x (R.integrated v f) := by
  rw [R.map_integrated_eq_integral (R.ρ x) v f, R.integrated_apply, ← integral_add_left_eq_self _ x]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [IsVacuum.heisenbergOp_apply]
  rw [R.mul, smul_smul, add_sub_cancel_left, H.add_right, H.self_eq_one, one_mul, mul_comm]

omit [μ.IsAddHaarMeasure] in
/-- An intertwining operator commutes with the integrated actions. -/
lemma Rep.map_integrated {R' : H.Rep Y} (hT : ∀ (y : W) (f : X), T (R.ρ y f) = R'.ρ y (T f)) :
    T (R.integrated v f) = R'.integrated v (T f) := by
  rw [R.map_integrated_eq_integral, R'.integrated_apply]
  exact integral_congr_ae (.of_forall fun y ↦ congrArg (v y • ·) (hT y f))

namespace IsVacuum

/-! ### Irreducibility -/

omit [μ.IsAddHaarMeasure] in
/-- Pointwise form of the integrated action on the model. -/
lemma integrated_apply_eq_integral (R : H.Rep (Model H)) :
    R.integrated v w x = ∫ y : W, v y * R.ρ y w x ∂μ :=
  R.map_integrated_eq_integral (valueAt x) v w

/-- `∫ v(y) ρ(y) vac = v`: the reproducing identity read as an operator identity. -/
lemma integrated_vacElem : he.heisenbergRep.integrated v vacElem = v := by
  ext x
  rw [integrated_apply_eq_integral, ← v.integral_mul_beta_mul_eq x]
  exact integral_congr_ae (.of_forall fun y ↦ congrArg (v y * ·) (heisenbergOp_apply x vacElem y))

/-- Superposition: `T v = ∫ v(y) T(ρ(y) vac)`. -/
lemma map_eq_integral (T : Model H →L[ℂ] Y) :
    T v = ∫ y : W, v y • T (heisenbergOp y vacElem) ∂μ := by
  have h := Rep.map_integrated_eq_integral heisenbergRep T v vacElem
  rwa [integrated_vacElem] at h

/-- Bounded operators that agree on the translates of the vacuum are equal. -/
lemma hom_ext {L L' : Model H →L[ℂ] Y}
    (h : ∀ y : W, L (heisenbergOp y vacElem) = L' (heisenbergOp y vacElem)) : L = L' := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [map_eq_integral v L, map_eq_integral v L']
  exact integral_congr_ae (.of_forall fun y ↦ congrArg (v y • ·) (h y))

/-- The vacuum convolution identity in symmetric form. -/
lemma integral_vac_mul_beta_mul_vac (a b : W) :
    ∫ z : W, e z * (H.β z (a + b) * e (a - b - z)) ∂μ = e b * e a * H.β a b := by
  have h_point (z : W) : e z * (H.β z (a + b) * e (a - b - z)) =
      H.β a b * (e z * (H.β z b * (H.β (z + b) a * e (a - (z + b))))) := by
    have hz : a - (z + b) = a - b - z := by abel
    rw [hz, H.add_right, H.add_left]
    linear_combination (-(e z * H.β z a * H.β z b * e (a - b - z))) * beta_mul_beta (H := H) a b
  rw [integral_congr_ae (.of_forall h_point), integral_const_mul, he.twisted_conv, mul_comm]

/-- The irreducibility identity for two translates of the vacuum, by one integral. -/
lemma integrated_translate_vacElem (a b : W) :
    he.heisenbergRep.integrated (heisenbergOp a vacElem) (heisenbergOp b vacElem) =
      heisenbergOp b he.vacElem 0 • (heisenbergOp a he.vacElem : Model H) := by
  ext x
  have h0 : (heisenbergOp b vacElem : Model H) 0 = e b := by
    rw [heisenbergOp_apply, vacElem_apply, beta_zero_right, one_mul, zero_sub, he.apply_neg]
  have h_point (z : W) :
      (heisenbergOp a vacElem : Model H) (a + z) *
          heisenbergOp (a + z) (heisenbergOp b vacElem : Model H) x =
        (H.β a x * H.β b (x - a)) * (e z * (H.β z (x - a + b) * e (x - a - b - z))) := by
    simp only [heisenbergOp_apply, vacElem_apply]
    have h1 : H.β a (a + z) = H.β a z := by rw [H.add_right, H.self_eq_one, one_mul]
    have h3 : H.β b (x - (a + z)) = H.β b (x - a) * H.β z b := by
      rw [sub_add_eq_sub_sub, sub_eq_add_neg (x - a), H.add_right, beta_neg_right]
    have h4 : H.β z (x - a + b) = H.β z x * H.β a z * H.β z b := by
      rw [H.add_right, sub_eq_add_neg, H.add_right, beta_neg_right]
    have h5 : x - (a + z) - b = x - a - b - z := by abel
    rw [h1, H.add_left, h3, h4, h5, add_sub_cancel_left]
    ring
  rw [integrated_apply_eq_integral, smul_apply, h0, ← integral_add_left_eq_self _ a]
  refine (integral_congr_ae (.of_forall h_point)).trans ?_
  rw [integral_const_mul, integral_vac_mul_beta_mul_vac, heisenbergOp_apply, vacElem_apply]
  linear_combination (e b * e (x - a) * H.β a x) * beta_mul_beta (H := H) b (x - a)

/-- `∫ v(y) ρ(y) w dμ(y) = w(0) v`. -/
@[simp]
lemma integrated_eq_smul : he.heisenbergRep.integrated v w = w 0 • v := by
  have h_right (a : W) (w : Model H) :
      he.heisenbergRep.integrated (heisenbergOp a vacElem) w = w 0 • heisenbergOp a vacElem := by
    have h : he.heisenbergRep.integrated (heisenbergOp a vacElem) =
        (valueAt 0).smulRight (heisenbergOp a vacElem : Model H) :=
      hom_ext fun b ↦ integrated_translate_vacElem a b
    exact DFunLike.congr_fun h w
  have h : he.heisenbergRep.integrated.flip w = w 0 • ContinuousLinearMap.id ℂ (Model H) :=
    hom_ext fun a ↦ h_right a w
  exact DFunLike.congr_fun h v

/-- Schur's lemma: an operator commuting with all twisted translations is a scalar. -/
lemma eq_smul_one_of_commute (T : Model H →L[ℂ] Model H)
    (hT : ∀ y : W, Commute T (heisenbergOp y)) :
    T = T vacElem 0 • 1 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h := Rep.map_integrated heisenbergRep T v vacElem (R' := heisenbergRep)
    fun y f ↦ DFunLike.congr_fun (hT y).eq f
  rwa [integrated_vacElem, integrated_eq_smul] at h

/-- Every bounded continuous family `K` of vectors gives a bounded map `v ↦ ∫ v y • K y`, which
composes like the map sending `ρ(y) vac` to `K y`. -/
lemma exists_lift {K : W → X} (hK : Continuous K) {C : ℝ} (hC : ∀ y : W, ‖K y‖ ≤ C) :
    ∃ L : Model H →L[ℂ] X, ∀ (M : X →L[ℂ] Y) (N : Model H →L[ℂ] Y),
      (∀ y : W, M (K y) = N (heisenbergOp y vacElem)) → ∀ v : Model H, M (L v) = N v := by
  have h_int (v : Model H) : Integrable (fun y ↦ v y • K y) μ :=
    v.integrable.smul_bdd C hK.aestronglyMeasurable (.of_forall hC)
  have h_bound (v : Model H) : ‖∫ y : W, v y • K y ∂μ‖ ≤ max C 0 * ‖v‖ := by
    refine (norm_integral_le_of_norm_le (v.integrable.norm.const_mul (max C 0))
      (.of_forall fun y ↦ ?_)).trans_eq (integral_const_mul _ _)
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hC y).trans (le_max_left _ _)) (norm_nonneg _)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ y : W, v y • K y ∂μ
      map_add' := fun v w ↦ by
        simp only [add_apply, add_smul]
        exact integral_add (h_int v) (h_int w)
      map_smul' := fun a v ↦ by
        simp only [smul_apply, mul_smul, RingHom.id_apply]
        exact integral_smul a _ } (max C 0) h_bound, fun M N hMN v ↦ ?_⟩
  change M (∫ y : W, v y • K y ∂μ) = N v
  rw [← M.integral_comp_comm (h_int v), map_eq_integral v N]
  exact integral_congr_ae (.of_forall fun y ↦ by simp only [map_smul, hMN])

/-- Undoing a twisted translation. -/
lemma heisenbergOp_neg_cancel (x : W) (v : Model H) :
    heisenbergOp x (heisenbergOp (-x) v) = v := by
  rw [heisenbergRep.mul, beta_neg_right, H.self_eq_one, one_smul, add_neg_cancel,
    Rep.rho_zero_apply]

/-- A family of bounded sesquilinear forms whose integral is invariant under the twisted
translations integrates to a multiple of the pairing. -/
lemma integral_form_eq_mul_modelInner [LocallyCompactSpace W] {Z : Type*} {m : MeasurableSpace Z}
    {ν : Measure Z} (B : Z → Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_int : ∀ v w : Model H, Integrable (fun z : Z ↦ B z v w) ν)
    (hB_inv : ∀ (x : W) (f g : Model H),
      ∫ z : Z, B z (heisenbergOp x f) (heisenbergOp x g) ∂ν = ∫ z : Z, B z f g ∂ν)
    (v w : Model H) :
    ∫ z : Z, B z v w ∂ν = (∫ z : Z, B z vacElem vacElem ∂ν) * modelInner v w := by
  -- the integrated form is bounded in each variable separately (closed graph)
  have hT (f : Model H) : ∃ T : Model H →L[ℂ] ℂ, ∀ u, T u = ∫ z : Z, B z f u ∂ν :=
    ⟨strongIntegral ν (B · f), fun u ↦ strongIntegral_apply ν (B · f) (hB_int f) u⟩
  have hS (u : Model H) : ∃ S : Model H →L[ℂ] ℂ, ∀ f, S f = conj (∫ z : Z, B z f u ∂ν) := by
    let F (z : Z) : Model H →L[ℂ] ℂ :=
      (starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp ((B z).flip u)
    have hF (f : Model H) : Integrable (fun z ↦ F z f) ν :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp (hB_int f u)
    refine ⟨strongIntegral ν F, fun f ↦ ?_⟩
    rw [strongIntegral_apply ν F hF f, ← integral_conj]
    rfl
  -- invariance moves a translation from one side to the other
  have h_move (x : W) (f u : Model H) :
      ∫ z : Z, B z (heisenbergOp x f) u ∂ν = ∫ z : Z, B z f (heisenbergOp (-x) u) ∂ν := by
    have h := hB_inv x f (heisenbergOp (-x) u)
    rwa [heisenbergOp_neg_cancel] at h
  -- with the vacuum on the left: average `u` against the vacuum
  have h_vac (u : Model H) :
      ∫ z : Z, B z vacElem u ∂ν = u 0 * ∫ z : Z, B z vacElem vacElem ∂ν := by
    obtain ⟨T, hT⟩ := hT vacElem
    obtain ⟨S, hS⟩ := hS u
    apply (starRingEnd ℂ).injective
    calc conj (∫ z : Z, B z vacElem u ∂ν)
      _ = S (he.heisenbergRep.integrated vacElem vacElem) := by rw [integrated_vacElem, hS]
      _ = ∫ y : W, e y * S (heisenbergOp y vacElem) ∂μ :=
        Rep.map_integrated_eq_integral heisenbergRep S vacElem vacElem
      _ = ∫ y : W, e y * S (heisenbergOp (-y) vacElem) ∂μ := by
        rw [← integral_neg_eq_self]
        simp only [he.apply_neg]
      _ = ∫ y : W, conj (e y * T (heisenbergOp y u)) ∂μ := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_)
        dsimp only
        rw [map_mul, he.conj_apply, hS, hT, h_move, neg_neg]
      _ = conj (T (he.heisenbergRep.integrated vacElem u)) := by
        rw [integral_conj, Rep.map_integrated_eq_integral]
        rfl
      _ = conj (u 0 * ∫ z : Z, B z vacElem vacElem ∂ν) := by
        rw [integrated_eq_smul, map_smul, hT, smul_eq_mul]
  obtain ⟨S, hS⟩ := hS w
  have h_form : S = conj (∫ z : Z, B z vacElem vacElem ∂ν) • modelInner w := by
    refine hom_ext fun a ↦ ?_
    have h_value : (heisenbergOp (-a) w : Model H) 0 = w a := by
      rw [heisenbergOp_apply, beta_zero_right, one_mul, zero_sub, neg_neg]
    rw [hS, h_move, h_vac, h_value, _root_.smul_apply, smul_eq_mul, map_mul,
      ← conj_modelInner (heisenbergOp a vacElem) w, modelInner_heisenbergOp_vacElem, mul_comm]
  have h := DFunLike.congr_fun h_form v
  rw [hS, _root_.smul_apply, smul_eq_mul, ← conj_modelInner v w, ← map_mul] at h
  exact (starRingEnd ℂ).injective h

/-- An invariant bounded sesquilinear form is a multiple of the pairing. -/
lemma form_eq_mul_modelInner [LocallyCompactSpace W] (B : Model H →L⋆[ℂ] Model H →L[ℂ] ℂ)
    (hB_inv : ∀ (x : W) (f g : Model H), B (heisenbergOp x f) (heisenbergOp x g) = B f g)
    (v w : Model H) : B v w = B vacElem vacElem * modelInner v w := by
  have h := integral_form_eq_mul_modelInner (ν := Measure.dirac ()) (fun _ : Unit ↦ B)
    (fun _ _ ↦ integrable_const _) (fun x f g ↦ by simp only [hB_inv]) v w
  simpa only [integral_dirac] using h

end IsVacuum

end New.Heisenberg

end Model

/-! ## The form on ℝⁿ

Translations `f(x) ↦ f(x + a)` and modulations `f(x) ↦ e^{2πi⟨b,x⟩} f(x)` commute up to the phase
`e^{2πi⟨b,a⟩}`; triples `(a, b, t)` form the Heisenberg group. On phase space `ℝⁿ × ℝⁿ` the
symmetric normalisation gives a `New.Heisenberg` datum with the Gaussian as vacuum. -/

section Euclidean

open MeasureTheory Real FourierTransform

namespace New.HeisenbergRn

variable (n : ℕ)

open Heisenberg

/-- The phase `β(u, v) = e^{πi(⟨u₂,v₁⟩ - ⟨u₁,v₂⟩)}` on `ℝⁿ × ℝⁿ`. -/
def datum : Heisenberg (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) where
  β u v := (𝐞 ((inner ℝ u.2 v.1 - inner ℝ u.1 v.2) / 2) : ℂ)
  add_left x x' y := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    simp only [Prod.fst_add, Prod.snd_add, inner_add_left]
    ring_nf
  add_right x y y' := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    simp only [Prod.fst_add, Prod.snd_add, inner_add_right]
    ring_nf
  self_eq_one x := by
    rw [real_inner_comm x.1 x.2, sub_self, zero_div, AddChar.map_zero_eq_one, Circle.coe_one]
  norm_eq_one _ _ := Circle.norm_coe _
  cont := continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))

/-- The Gaussian `e^{-π(|a|² + |b|²)/2}` on phase space. -/
def vac (u : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℂ :=
  (rexp (-(π / 2) * (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2)) : ℂ)

/-- The Gaussian is a vacuum for Lebesgue measure. -/
theorem isVacuum : (datum n).IsVacuum volume (vac n) where
  cont := by unfold vac; fun_prop
  apply_zero := by simp [vac]
  apply_neg x := by simp [vac]
  conj_apply x := by simp only [vac, Complex.conj_ofReal]
  twisted_conv y x := by
    sorry -- Gaussian integral with a linear phase over ℝⁿ × ℝⁿ (complete the square)
  integrable := by
    sorry -- integrability of the Gaussian on the product ℝⁿ × ℝⁿ

variable {n}

/-- Translation `f ↦ f(· + a)`. -/
def translate (a : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ f (x + a)

/-- Modulation `f ↦ e^{2πi⟨b,·⟩} f`. -/
def modulate (b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ (𝐞 (inner ℝ b x) : ℂ) * f x

/-- Translations and modulations commute up to the phase `e^{2πi⟨b,a⟩}`. -/
lemma translate_modulate (a b : EuclideanSpace ℝ (Fin n)) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    translate a (modulate b f) = (𝐞 (inner ℝ b a) : ℂ) • modulate b (translate a f) := by
  funext x
  simp only [translate, modulate, Pi.smul_apply, smul_eq_mul, inner_add_right,
    AddChar.map_add_eq_mul, Circle.coe_mul]
  ring

/-- The Heisenberg group of triples `(a, b, t)`. -/
@[ext]
structure Triple (n : ℕ) where
  /-- translation part -/
  a : EuclideanSpace ℝ (Fin n)
  /-- modulation part -/
  b : EuclideanSpace ℝ (Fin n)
  /-- phase -/
  t : Circle

instance : Mul (Triple n) :=
  ⟨fun g h ↦ ⟨g.a + h.a, g.b + h.b, g.t * h.t * 𝐞 (inner ℝ h.b g.a)⟩⟩

instance : One (Triple n) := ⟨⟨0, 0, 1⟩⟩

instance : Inv (Triple n) := ⟨fun g ↦ ⟨-g.a, -g.b, g.t⁻¹ * 𝐞 (inner ℝ g.b g.a)⟩⟩

instance : Group (Triple n) :=
  Group.ofLeftAxioms
    (fun g h k ↦ by
      refine Triple.ext (add_assoc _ _ _) (add_assoc _ _ _) ?_
      change g.t * h.t * 𝐞 (inner ℝ h.b g.a) * k.t * 𝐞 (inner ℝ k.b (g.a + h.a)) =
        g.t * (h.t * k.t * 𝐞 (inner ℝ k.b h.a)) * 𝐞 (inner ℝ (h.b + k.b) g.a)
      simp only [inner_add_left, inner_add_right, AddChar.map_add_eq_mul, mul_assoc, mul_comm,
        mul_left_comm])
    (fun g ↦ by
      refine Triple.ext (zero_add _) (zero_add _) ?_
      change 1 * g.t * 𝐞 (inner ℝ g.b 0) = g.t
      rw [one_mul, inner_zero_right, AddChar.map_zero_eq_one, mul_one])
    (fun g ↦ by
      refine Triple.ext (neg_add_cancel _) (neg_add_cancel _) ?_
      change g.t⁻¹ * 𝐞 (inner ℝ g.b g.a) * g.t * 𝐞 (inner ℝ g.b (-g.a)) = 1
      rw [inner_neg_right, AddChar.map_neg_eq_inv, mul_right_comm g.t⁻¹, inv_mul_cancel, one_mul,
        mul_inv_cancel])

/-- The action of a triple on functions. -/
def Triple.act (g : Triple n) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    EuclideanSpace ℝ (Fin n) → ℂ := (g.t : ℂ) • modulate g.b (translate g.a f)

/-- The action respects the group law. -/
lemma Triple.act_mul (g h : Triple n) (f : EuclideanSpace ℝ (Fin n) → ℂ) :
    (g * h).act f = g.act (h.act f) := by
  funext x
  change ((g.t * h.t * 𝐞 (inner ℝ h.b g.a) : Circle) : ℂ) *
      ((𝐞 (inner ℝ (g.b + h.b) x) : ℂ) * f (x + (g.a + h.a))) =
    (g.t : ℂ) * ((𝐞 (inner ℝ g.b x) : ℂ) *
      ((h.t : ℂ) * ((𝐞 (inner ℝ h.b (x + g.a)) : ℂ) * f (x + g.a + h.a))))
  simp only [inner_add_left, inner_add_right, AddChar.map_add_eq_mul, Circle.coe_mul, add_assoc]
  ring

end New.HeisenbergRn

end Euclidean

end
