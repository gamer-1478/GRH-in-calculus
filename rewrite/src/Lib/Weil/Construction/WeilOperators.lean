import Lib.Weil.Construction.HeisenbergModel

/-!
# Weil operators on the integrable model: composition, unitarity, sums and changes of coordinates

A group `G` moves the points of `W`. The operator of `g` is the integral operator
`(ω g v)(x) = Δ g ∫ v(y) β(g y, x) e(x - g y) dy`. The scalar in `ω (gh)⁻¹ ω g ω h` is computed by
two changes of variable and Fubini: it is the cocycle integral. Unitarity follows from the adjoint
formula. For an orthogonal splitting `W = W₁ × W₂` model functions multiply as `v(x₁) w(x₂)`, and a
change of coordinates matching vacua and phases acts by substitution.
-/

noncomputable section

/-! ## Change of variables along the action -/

/-- The action preserves `μ`, so `∫ F(g y) = ∫ F(y)`. -/
lemma New.Heisenberg.MultiplierAction.integral_comp_smul {W : Type*} [AddCommGroup W]
    [TopologicalSpace W] [MeasurableSpace W] [BorelSpace W] {H : Heisenberg W}
    {μ : MeasureTheory.Measure W} {e : W → ℂ} {G : Type*} [Group G] [TopologicalSpace G]
    [DistribMulAction G W] [ContinuousSMul G W] {c : G → G → ℂ} (B : H.MultiplierAction μ e G c)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (g : G) (F : W → X) :
    ∫ y : W, F (g • y) ∂μ = ∫ y : W, F y ∂μ :=
  (B.measurePreserving g).integral_comp (MeasurableEquiv.smul g).measurableEmbedding F

namespace New.Heisenberg.IsVacuum

open MeasureTheory Heisenberg.Rep ContinuousLinearMap

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {e : W → ℂ} [he : IsVacuum H μ e]
  {G : Type*} [Group G] [TopologicalSpace G] [DistribMulAction G W] [ContinuousSMul G W]
  {c : G → G → ℂ} (B : H.MultiplierAction μ e G c) (A : H.MultiplierAction μ e G) (g h k : G)
  (x : W) (v w : Model H)

include he in
/-- A vacuum makes its Haar measure σ-finite: `{‖e‖ > 1/2}` is an open neighbourhood of `0` of
finite measure, and countably many translates of it cover `W`. -/
lemma sigmaFinite_of_vacuum : SigmaFinite μ := by
  have h_cont : Continuous e := he.cont
  set U : Set W := {y | (1 / 2 : ℝ) < ‖e y‖} with hU
  have hU_open : IsOpen U := isOpen_lt continuous_const h_cont.norm
  have hU_zero : (0 : W) ∈ U := by
    change (1 / 2 : ℝ) < ‖e 0‖
    rw [he.apply_zero, norm_one]
    norm_num
  have hU_fin : μ U < ⊤ := he.integrable.measure_norm_gt_lt_top (by norm_num)
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense W
  refine Measure.sigmaFinite_of_countable
    (S := (fun d : W ↦ (fun y : W ↦ -d + y) ⁻¹' U) '' D) (hD_count.image _) ?_ ?_
  · rintro s ⟨d, -, rfl⟩
    rwa [measure_preimage_add]
  · refine Set.eq_univ_of_forall fun y ↦ ?_
    obtain ⟨d, hdD, hd⟩ := hD_dense.exists_mem_open
      (hU_open.preimage (continuous_const.sub continuous_id : Continuous fun d : W ↦ y - d))
      ⟨y, by simpa only [Set.mem_preimage, Pi.sub_apply, id_eq, sub_self] using hU_zero⟩
    refine ⟨_, ⟨d, hdD, rfl⟩, ?_⟩
    simpa only [Set.mem_preimage, Pi.sub_apply, neg_add_eq_sub, id_eq] using hd

/-! ### The operators -/

/-- The Weil operator of `g`: `v ↦ Δ g ∫ v(y) ρ(g y) vac dμ(y)`. -/
def weilOp : Model H →L[ℂ] Model H := B.Δ g • (heisenbergRep.moveBy B g).integrated.flip vacElem

/-- The kernel form of the Weil operator. -/
lemma weilOp_apply_eq_integral :
    weilOp B g v x = B.Δ g * ∫ y : W, v y * (H.β (g • y) x * e (x - g • y)) ∂μ := by
  change B.Δ g * (heisenbergRep.moveBy B g).integrated v vacElem x = _
  rw [integrated_apply_eq_integral]
  exact congrArg (B.Δ g * ·) (integral_congr_ae (.of_forall fun y ↦
    congrArg (v y * ·) (heisenbergOp_apply x vacElem (g • y))))

/-- The value at the origin: `Δ g ∫ v(y) e(g y)`. -/
lemma weilOp_apply_zero : weilOp B g v 0 = B.Δ g * ∫ y : W, v y * e (g • y) ∂μ := by
  rw [weilOp_apply_eq_integral]
  exact congrArg (B.Δ g * ·) (integral_congr_ae (.of_forall fun y ↦ by
    simp only [beta_zero_right, one_mul, zero_sub, he.apply_neg]))

/-- `ω g` carries the translation by `y` to the translation by `g y`. -/
lemma weilOp_heisenbergOp (y : W) :
    weilOp B g (heisenbergOp y v) = heisenbergOp (g • y) (weilOp B g v) := by
  change B.Δ g • (heisenbergRep.moveBy B g).integrated (heisenbergOp y v) vacElem =
    heisenbergOp (g • y) (B.Δ g • (heisenbergRep.moveBy B g).integrated v vacElem)
  rw [Rep.integrated_heisenbergOp, map_smul]
  rfl

/-- With `P g w = ∫ w(y) ρ(g y) dμ(y)`: `P g (P k w v) x = P (g k) w (P g v x)`. -/
lemma integrated_moveBy_integrated (x v w : Model H) :
    (heisenbergRep.moveBy B g).integrated ((heisenbergRep.moveBy B k).integrated w v) x =
      (heisenbergRep.moveBy B (g * k)).integrated w
        ((heisenbergRep.moveBy B g).integrated v x) := by
  let F : Model H →L[ℂ] Model H := (heisenbergRep.moveBy B g).integrated.flip x
  have hF (y : W) (u : Model H) : F ((heisenbergRep.moveBy B k).ρ y u) =
      (heisenbergRep.moveBy B (g * k)).ρ y (F u) := by
    change (heisenbergRep.moveBy B g).integrated (heisenbergOp (k • y) u) x =
      heisenbergOp ((g * k) • y) ((heisenbergRep.moveBy B g).integrated u x)
    rw [mul_smul]
    exact Rep.integrated_heisenbergOp (heisenbergRep.moveBy B g) (k • y) u x
  exact Rep.map_integrated (heisenbergRep.moveBy B k) F w v hF

/-- A functional of `P g w v`, after the substitution `y ↦ g y`. -/
lemma map_integrated_moveBy (T : Model H →L[ℂ] ℂ) :
    T ((heisenbergRep.moveBy B g).integrated w v) =
      ∫ y : W, w (g⁻¹ • y) * T (heisenbergOp y v) ∂μ := by
  rw [Rep.map_integrated_eq_integral, ← B.integral_comp_smul g
    fun y ↦ w (g⁻¹ • y) * T (heisenbergOp y v)]
  exact integral_congr_ae (.of_forall fun y ↦ by
    simp only [inv_smul_smul, smul_eq_mul, Rep.moveBy_ρ])

/-- Pairing with the vacuum is evaluation at `0`. -/
@[simp]
lemma modelInner_vacElem : he.modelInner vacElem v = v 0 := by
  rw [modelInner_apply, ← v.integral_mul_beta_mul_eq 0]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [vacElem_apply, he.conj_apply, beta_zero_right, one_mul, zero_sub, he.apply_neg, mul_comm]

/-- A unitary `T` that moves translations as `g` does is determined by `(T vac)(0)`. -/
lemma integrated_moveBy_vacElem_eq_smul (T : Model H →L[ℂ] Model H)
    (hT_surj : Function.Surjective T)
    (hT_inner : ∀ v w : Model H, modelInner (T v) (T w) = modelInner v w)
    (hT_heis : ∀ (y : W) (w : Model H), T (heisenbergOp y w) = heisenbergOp (g • y) (T w)) :
    (heisenbergRep.moveBy B g).integrated v vacElem = starRingEnd ℂ (T vacElem 0) • T v := by
  obtain ⟨u, hu⟩ := hT_surj vacElem
  have h_int : T (heisenbergRep.integrated v u) =
      (heisenbergRep.moveBy B g).integrated v (T u) :=
    Rep.map_integrated heisenbergRep T v u hT_heis (R' := heisenbergRep.moveBy B g)
  have h_value : u 0 = starRingEnd ℂ (T vacElem 0) := by
    have h := hT_inner vacElem u
    rw [hu, modelInner_vacElem, ← conj_modelInner vacElem (T vacElem), modelInner_vacElem] at h
    exact h.symm
  rw [integrated_eq_smul, map_smul, h_value, hu] at h_int
  exact h_int.symm

/-! ### The composition law -/

/-- The value `(ω (gh)⁻¹ ω g vac)(0)` is a double integral of three vacua: substitute
`y = (gh) s` and `b = h x`, swap, and set `s = x + t`. -/
lemma weilOp_inv_weilOp_vacElem_zero :
    weilOp B (g * h)⁻¹ (weilOp B g vacElem) 0 =
      B.Δ (g * h)⁻¹ * B.Δ g *
        ∫ x : W, ∫ y : W, e (h • x) * e ((g * h) • y) * H.β x y * e (x + y) ∂μ ∂μ := by
  have h_cont : Continuous e := he.cont
  have := sigmaFinite_of_vacuum (H := H) (μ := μ) (e := e)
  have h_inner (s : W) : weilOp B g vacElem ((g * h) • s) =
      B.Δ g * ∫ x : W, e (h • x) * (H.β x s * e ((g * h) • (s - x))) ∂μ := by
    rw [weilOp_apply_eq_integral, ← B.integral_comp_smul h]
    refine congrArg (B.Δ g * ·) (integral_congr_ae (.of_forall fun x ↦ ?_))
    dsimp only
    rw [vacElem_apply, ← mul_smul, B.beta_smul, ← smul_sub]
  have h_point (s : W) : weilOp B g vacElem ((g * h) • s) * e ((g * h)⁻¹ • (g * h) • s) =
      B.Δ g * ∫ x : W, e s * (e (h • x) * (H.β x s * e ((g * h) • (s - x)))) ∂μ := by
    rw [inv_smul_smul, h_inner, integral_const_mul]
    ring
  have h_int : Integrable (Function.uncurry fun s x : W ↦
      e s * (e (h • x) * (H.β x s * e ((g * h) • (s - x))))) (μ.prod μ) := by
    have h_h : Integrable (fun x : W ↦ e (h • x)) μ :=
      (B.measurePreserving h).integrable_comp_of_integrable he.integrable
    refine (he.integrable.norm.mul_prod h_h.norm).mono' ?_ (.of_forall fun p ↦ ?_)
    · exact (by fun_prop : Continuous (Function.uncurry fun s x : W ↦
        e s * (e (h • x) * (H.β x s * e ((g * h) • (s - x)))))).aestronglyMeasurable
    · simp only [Function.uncurry, norm_mul, H.norm_eq_one, one_mul]
      rw [← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) (he.norm_le_one _)
  rw [weilOp_apply_zero, mul_assoc, ← B.integral_comp_smul (g * h)
    fun y ↦ weilOp B g vacElem y * e ((g * h)⁻¹ • y),
    integral_congr_ae (.of_forall h_point), integral_const_mul, integral_integral_swap h_int]
  refine congrArg (fun z ↦ B.Δ (g * h)⁻¹ * (B.Δ g * z))
    (integral_congr_ae (.of_forall fun x ↦ ?_))
  dsimp only
  rw [← integral_add_left_eq_self _ x]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [add_sub_cancel_left, H.add_right, H.self_eq_one, one_mul]
  ring

/-- `ω (gh)⁻¹ ω g ω h = c g h`. The left side commutes with all translations, hence is a scalar;
its value on the vacuum is the cocycle integral. -/
lemma weilOp_inv_mul_weilOp_mul_weilOp : weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h = c g h •
  1 := by
  have h_commute (y : W) :
      Commute (weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h) (heisenbergOp y) := by
    rw [commute_iff_eq]
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change weilOp B (g * h)⁻¹ (weilOp B g (weilOp B h (heisenbergOp y u))) =
      heisenbergOp y (weilOp B (g * h)⁻¹ (weilOp B g (weilOp B h u)))
    rw [weilOp_heisenbergOp, weilOp_heisenbergOp, weilOp_heisenbergOp, ← mul_smul g h,
      inv_smul_smul]
  have h_value : (weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h) vacElem 0 = c g h := by
    let Q : Model H →L[ℂ] Model H := weilOp B (g * h)⁻¹ ∘L weilOp B g
    have hQ (y : W) (f : Model H) :
        Q ((heisenbergRep.moveBy B h).ρ y f) = heisenbergRep.ρ y (Q f) := by
      change weilOp B (g * h)⁻¹ (weilOp B g (heisenbergOp (h • y) f)) =
        heisenbergOp y (weilOp B (g * h)⁻¹ (weilOp B g f))
      rw [weilOp_heisenbergOp, weilOp_heisenbergOp, ← mul_smul g h, inv_smul_smul]
    have h_move := Rep.map_integrated (heisenbergRep.moveBy B h) Q vacElem vacElem
      (R' := heisenbergRep) hQ
    rw [integrated_eq_smul] at h_move
    have h_apply : Q (weilOp B h vacElem) = (B.Δ h * Q vacElem 0) • vacElem := by
      change Q (B.Δ h • (heisenbergRep.moveBy B h).integrated vacElem vacElem) = _
      rw [map_smul, h_move, smul_smul]
    change Q (weilOp B h vacElem) 0 = c g h
    rw [h_apply, smul_apply, vacElem_apply, he.apply_zero, mul_one]
    change B.Δ h * weilOp B (g * h)⁻¹ (weilOp B g vacElem) 0 = c g h
    rw [weilOp_inv_weilOp_vacElem_zero, ← B.cocycle g h]
    ring
  rw [eq_smul_one_of_commute _ h_commute, h_value]

omit [μ.IsAddHaarMeasure] in
/-- `‖∫ w(y) ρ(y) v‖ ≤ ∫ ‖w‖ · ‖v‖`. -/
lemma norm_integrated_flip_le (R : H.Rep (Model H)) : ‖R.integrated.flip v‖ ≤ ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun w ↦ ?_
  rw [flip_apply, R.integrated_apply]
  refine (norm_integral_le_of_norm_le (w.integrable.norm.mul_const ‖v‖)
    (.of_forall fun y ↦ le_of_eq (by rw [norm_smul, R.norm_map]))).trans_eq ?_
  rw [integral_mul_const, mul_comm]
  rfl

lemma weilOp_one : weilOp B 1 = 1 := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  change B.Δ 1 • (heisenbergRep.moveBy B 1).integrated u vacElem = u
  rw [B.Δ_one, one_smul, Rep.moveBy_one, integrated_vacElem]

/-- If `c g 1 = 1`, the operator of `g⁻¹` undoes that of `g`. -/
lemma weilOp_inv_weilOp (hc : c g 1 = 1) (u : Model H) : weilOp B g⁻¹ (weilOp B g u) = u := by
  have h := DFunLike.congr_fun (weilOp_inv_mul_weilOp_mul_weilOp B g 1) u
  simp only [hc, one_smul, weilOp_one, mul_one] at h
  exact h

/-- `ω g ω h = c g h · ω (gh)`. -/
lemma weilOp_mul (hc_one : ∀ g : G, c g 1 = 1) (h : G) :
    weilOp B g * weilOp B h = c g h • weilOp B (g * h) := by
  have h_right : weilOp B (g * h) * weilOp B (g * h)⁻¹ = 1 := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hu := weilOp_inv_weilOp B (g * h)⁻¹ (hc_one _) u
    rwa [inv_inv] at hu
  calc weilOp B g * weilOp B h
      = (weilOp B (g * h) * weilOp B (g * h)⁻¹) * (weilOp B g * weilOp B h) := by
        rw [h_right, one_mul]
    _ = weilOp B (g * h) * (weilOp B (g * h)⁻¹ * weilOp B g * weilOp B h) := by
        simp only [mul_assoc]
    _ = c g h • weilOp B (g * h) := by
        rw [weilOp_inv_mul_weilOp_mul_weilOp, mul_smul_comm, mul_one]

/-! ### Unitarity -/

/-- Matrix coefficients of a Weil operator. -/
lemma modelInner_weilOp_eq_integral (u w : Model H) :
    modelInner u (weilOp B g w) = B.Δ g * ∫ y : W, w y * starRingEnd ℂ (u (g • y)) ∂μ := by
  change modelInner u (B.Δ g • (heisenbergRep.moveBy B g).integrated w vacElem) = _
  rw [map_smul, Rep.map_integrated_eq_integral, smul_eq_mul]
  refine congrArg (B.Δ g * ·) (integral_congr_ae (.of_forall fun y ↦ ?_))
  change w y * modelInner u (heisenbergOp (g • y) vacElem) = _
  rw [← conj_modelInner, modelInner_heisenbergOp_vacElem]

/-- The adjoint of `ω g` is `ω g⁻¹`. -/
lemma modelInner_weilOp_right (u w : Model H) :
    modelInner u (weilOp B g w) = modelInner (weilOp B g⁻¹ u) w := by
  rw [← conj_modelInner w (weilOp B g⁻¹ u), modelInner_weilOp_eq_integral,
    modelInner_weilOp_eq_integral, map_mul, B.Δ_inv, starRingEnd_self_apply, ← integral_conj,
    ← B.integral_comp_smul g
      fun y ↦ starRingEnd ℂ (u y * starRingEnd ℂ (w (g⁻¹ • y)))]
  refine congrArg (B.Δ g * ·) (integral_congr_ae (.of_forall fun y ↦ ?_))
  dsimp only
  rw [map_mul, starRingEnd_self_apply, inv_smul_smul, mul_comm]

/-- If `c g 1 = 1`, the Weil operator of `g` preserves the pairing. -/
@[simp]
lemma modelInner_weilOp (hc_one : c g 1 = 1) :
    modelInner (weilOp B g v) (weilOp B g w) = modelInner v w := by
  rw [modelInner_weilOp_right, weilOp_inv_weilOp B g hc_one]

/-- The elements `s` with `c g s = 1` for every `g`. -/
def cocycleRadical (h1 : ∀ g : G, c g 1 = 1) : Subgroup G :=
  have h_cocycle (g h k : G) : c g h * c (g * h) k = c h k * c g (h * k) := by
    have h_left : weilOp B g * weilOp B h * weilOp B k =
        (c g h * c (g * h) k) • weilOp B (g * h * k) := by
      rw [weilOp_mul B g h1 h, smul_mul_assoc, weilOp_mul B (g * h) h1 k, smul_smul]
    have h_right : weilOp B g * (weilOp B h * weilOp B k) =
        (c h k * c g (h * k)) • weilOp B (g * h * k) := by
      rw [weilOp_mul B h h1 k, mul_smul_comm, weilOp_mul B g h1 (h * k), smul_smul,
        ← mul_assoc g]
    -- apply both sides to the vacuum, undo `ω (ghk)` and evaluate at `0`
    have h_eq := congrArg (fun T : Model H →L[ℂ] Model H ↦
      weilOp B (g * h * k)⁻¹ (T vacElem) 0) (h_left.symm.trans ((mul_assoc _ _ _).trans h_right))
    simpa only [ContinuousLinearMap.smul_apply, map_smul, weilOp_inv_weilOp B _ (h1 _),
      IsVacuum.smul_apply, vacElem_apply, he.apply_zero, mul_one] using h_eq
  { carrier := {s : G | ∀ g : G, c g s = 1}
    one_mem' := h1
    mul_mem' := fun {s t} hs ht g ↦ by
      have h := h_cocycle g s t
      rw [hs g, ht (g * s), ht s, one_mul, one_mul] at h
      exact h.symm
    inv_mem' := fun {s} hs g ↦ by
      have h := h_cocycle g s⁻¹ s
      rw [hs (g * s⁻¹), hs s⁻¹, inv_mul_cancel, h1, mul_one, one_mul] at h
      exact h }

/-! ### The Weil representation -/

/-- The Weil representation of an action with trivial cocycle. -/
def weilRep : G →* Model H →L[ℂ] Model H where
  toFun := weilOp A
  map_one' := weilOp_one A
  map_mul' g h := by
    rw [weilOp_mul A g (fun _ ↦ rfl) h, Pi.one_apply, Pi.one_apply, one_smul]

/-- The Weil representation preserves the pairing. -/
lemma modelInner_weilRep : modelInner (weilRep A g v) (weilRep A g w) = modelInner v w :=
  modelInner_weilOp A g v w rfl

attribute [simp] weilOp modelInner_weilRep

/-- `ω g ρ(x) = ρ(g x) ω g`. -/
lemma weilRep_heisenbergOp :
    weilRep A g (heisenbergOp x v) = heisenbergOp (g • x) (weilRep A g v) :=
  weilOp_heisenbergOp A g v x

/-- The Weil operator after the substitution `y ↦ g y`. -/
lemma weilRep_eq_integral :
    weilRep A g v = A.Δ g • ∫ y : W, v (g⁻¹ • y) • heisenbergOp y vacElem ∂μ := by
  change A.Δ g • (∫ y : W, v y • heisenbergOp (g • y) vacElem ∂μ) = _
  rw [← A.integral_comp_smul g fun y ↦ v (g⁻¹ • y) • (heisenbergOp y vacElem : Model H)]
  simp only [inv_smul_smul]

/-- The kernel form of the Weil representation. -/
lemma weilRep_apply_eq_integral :
    weilRep A g v x = A.Δ g * ∫ y : W, v y * (H.β (g • y) x * e (x - g • y)) ∂μ :=
  weilOp_apply_eq_integral A g x v

/-- If `g` preserves the vacuum, it acts by substitution: `(ω g v)(x) = Δ g v(g⁻¹ x)`. -/
lemma weilRep_apply_of_vacuum_smul (hg : ∀ y : W, e (g • y) = e y) (x : W) :
    weilRep A g v x = A.Δ g * v (g⁻¹ • x) := by
  have h_kernel (y : W) : v y * (H.β (g • y) x * e (x - g • y)) =
      v y * (H.β y (g⁻¹ • x) * e (g⁻¹ • x - y)) := by
    have h1 : H.β (g • y) x = H.β y (g⁻¹ • x) := by
      rw [← A.beta_smul g y, smul_inv_smul]
    have h2 : e (x - g • y) = e (g⁻¹ • x - y) := by
      rw [← hg (g⁻¹ • x - y), smul_sub, smul_inv_smul]
    rw [h1, h2]
  rw [weilRep_apply_eq_integral, integral_congr_ae (.of_forall h_kernel),
    v.integral_mul_beta_mul_eq]

/-- `conj (Δ g) · (ω g vac)(0) = 1`: both sides are the cocycle integral of `(g, g⁻¹)`. -/
lemma conj_delta_mul_weilRep_vacElem : starRingEnd ℂ (A.Δ g) * weilRep A g vacElem 0 = 1 := by
  have h_inner (x : W) :
      ∫ y : W, e (g⁻¹ • x) * e ((g * g⁻¹) • y) * H.β x y * e (x + y) ∂μ =
        e (g⁻¹ • x) * e x := by
    have h := (vacElem : Model H).integral_mul_beta_mul_eq (-x)
    have h_point (y : W) : e y * (H.β y (-x) * e (-x - y)) = e y * H.β x y * e (x + y) := by
      rw [beta_neg_right, ← neg_add', he.apply_neg, mul_assoc]
    simp only [vacElem_apply, h_point, he.apply_neg] at h
    rw [← h, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y ↦ by
      simp only [mul_inv_cancel, one_smul, mul_assoc])
  have h_cocycle := A.cocycle g g⁻¹
  simp only [h_inner] at h_cocycle
  rw [mul_inv_cancel, inv_one, A.Δ_one, mul_one, A.Δ_inv, Pi.one_apply, Pi.one_apply]
    at h_cocycle
  have h_value : weilRep A g vacElem 0 = A.Δ g * ∫ x : W, e (g⁻¹ • x) * e x ∂μ := by
    change weilOp A g vacElem 0 = _
    rw [weilOp_apply_zero, ← A.integral_comp_smul g fun x ↦ e (g⁻¹ • x) * e x]
    simp only [vacElem_apply, inv_smul_smul]
  rw [h_value, ← mul_assoc, mul_comm (starRingEnd ℂ (A.Δ g))]
  exact h_cocycle

/-- `‖ω g‖ ≤ ‖vac‖ · |Δ g|`. -/
lemma norm_weilRep_le : ‖weilRep A g‖ ≤ ‖he.vacElem‖ * ‖A.Δ g‖ := by
  change ‖A.Δ g • (heisenbergRep.moveBy A g).integrated.flip he.vacElem‖ ≤ _
  rw [norm_smul, mul_comm ‖he.vacElem‖]
  exact mul_le_mul_of_nonneg_left (norm_integrated_flip_le he.vacElem _) (norm_nonneg _)

/-- The Weil representation is jointly continuous. -/
@[fun_prop]
lemma continuous_weilRep [FirstCountableTopology G] :
    Continuous ↿(fun (g : G) (v : Model H) ↦ weilRep A g v) := by
  let F (p : G × Model H) : Model H :=
    (heisenbergRep.moveBy A p.1).integrated.flip vacElem p.2
  have hF : Continuous F := by
    -- uniformly Lipschitz in the vector, continuous in `g` by dominated convergence
    refine continuous_prod_of_continuous_lipschitzWith' F ‖he.vacElem‖₊
      (fun g ↦ (ContinuousLinearMap.opNorm_le_iff_lipschitzWith
        (f := (heisenbergRep.moveBy A g).integrated.flip vacElem)).1
          (norm_integrated_flip_le he.vacElem _)) fun u ↦ ?_
    change Continuous fun g : G ↦ ∫ y : W, u y • heisenbergOp (g • y) (vacElem : Model H) ∂μ
    refine continuous_of_dominated (bound := fun y ↦ ‖u y‖ * ‖(vacElem : Model H)‖)
      (fun g ↦ (Continuous.aestronglyMeasurable ?_))
      (fun g ↦ .of_forall fun y ↦ le_of_eq ?_) (u.integrable.norm.mul_const _)
      (.of_forall fun y ↦ ?_)
    · exact (continuous u).smul (heisenbergRep.cont.comp
        ((continuous_const_smul g).prodMk continuous_const))
    · rw [norm_smul, heisenbergRep.norm_map]
    · have hc : Continuous fun g : G ↦ g • y := by fun_prop
      exact (he.heisenbergRep.cont.comp
        (hc.prodMk (continuous_const (y := (he.vacElem : Model H))))).const_smul (u y)
  exact (A.continuous_delta.comp continuous_fst).smul hF

attribute [irreducible] weilRep

end New.Heisenberg.IsVacuum

/-! ## Orthogonal sums and Wiener's bound -/

namespace New.Heisenberg

open MeasureTheory Heisenberg.Rep IsVacuum Measure ENNReal Set MultiplierAction

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W]
  {H : Heisenberg W} [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W]
  [SecondCountableTopology W] {μ : Measure W} [μ.IsAddHaarMeasure] {e : W → ℂ}
  {W₁ : Type*} [AddCommGroup W₁] [TopologicalSpace W₁]
  {H₁ : Heisenberg W₁} [MeasurableSpace W₁] [IsTopologicalAddGroup W₁] [BorelSpace W₁]
  [SecondCountableTopology W₁] {μ₁ : Measure W₁} [μ₁.IsAddHaarMeasure] {e₁ : W₁ → ℂ}
  {W₂ : Type*} [AddCommGroup W₂] [TopologicalSpace W₂]
  {H₂ : Heisenberg W₂} [MeasurableSpace W₂] [IsTopologicalAddGroup W₂] [BorelSpace W₂]
  [SecondCountableTopology W₂] {μ₂ : Measure W₂} [μ₂.IsAddHaarMeasure] {e₂ : W₂ → ℂ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- A splitting `W ≃ W₁ × W₂` under which the phase and the vacuum factor. -/
structure OrthogonalSum (H : Heisenberg W) (H₁ : Heisenberg W₁) (H₂ : Heisenberg W₂) (e : W → ℂ)
    [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂] where
  /-- The coordinates `W₁ × W₂ ≃ W`. -/
  equiv : W₁ × W₂ ≃ₜ+ W
  /-- The phase is the product of the phases. -/
  beta_equiv (x y : W₁ × W₂) : β H (equiv x) (equiv y) = β H₁ x.1 y.1 * β H₂ x.2 y.2
  /-- The vacuum is the product of the vacua. -/
  vac_equiv (x : W₁ × W₂) : e (equiv x) = e₁ x.1 * e₂ x.2

variable (R : Rep H X) [IsVacuum H₁ μ₁ e₁] [IsVacuum H₂ μ₂ e₂]
  (S : H.OrthogonalSum H₁ H₂ e) [he : H.IsVacuum μ e]
  (v : Model H₁) (w : Model H₂) (x : W) (f : X)

/-! ### Wiener's bound -/

/-- Wiener's bound. If `‖T ρ(z + κ x) u‖ = ‖g (t z + x)‖` with `g` integrable and `u 0 ≠ 0`, then
sums of `‖T ρ(κ (φ i)) v‖` are bounded by `M ‖v‖` times the number of `φ i` in a fixed compact set.
Proof: `|u(-κ s)|` stays above `|u 0| / 2` for `s` in a neighbourhood `K` of `0`, so each term is at
most an average over `φ i + K` of one integrable function `F`. -/
lemma IsVacuum.wiener_bound [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [T2Space W₁] (T : Model H →L[ℂ] X) {u : Model H} (hu : u 0 ≠ 0)
    (κ : W₁ →ₜ+ W) {g : W₁ → X} (hg : Integrable g μ₁) (t : W → W₁)
    (h_enorm_eq : ∀ (z : W) (x : W₁), ‖T (heisenbergOp (z + κ x) u)‖ₑ = ‖g (t z + x)‖ₑ) :
    ∃ B : Set W₁,
      IsCompact B ∧
      ∃ M : NNReal, ∀ {I : Type*} [AddGroup I] (φ : I →+ W₁) (v : Model H),
        ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ (φ ⁻¹' B).encard * M * ‖v‖ₑ := by
  -- a compact neighbourhood `K` of `0` on which `|u (-κ s)| ≥ δ := |u 0| / 2`
  set δ : ℝ≥0∞ := ‖u 0‖ₑ / 2 with hδ
  have hδ_ne : δ ≠ 0 := by
    rw [hδ, Ne, ENNReal.div_eq_zero_iff]
    simp [hu]
  have hδ_top : δ ≠ ⊤ := ENNReal.div_ne_top enorm_ne_top two_ne_zero
  have u_cont : Continuous fun s : W₁ ↦ ‖u (-κ s)‖ₑ :=
    (continuous u).enorm.comp (map_continuous κ).neg
  have h_near : {s : W₁ | δ < ‖u (-κ s)‖ₑ} ∈ nhds (0 : W₁) := by
    refine (isOpen_lt continuous_const u_cont).mem_nhds ?_
    change δ < ‖u (-κ 0)‖ₑ
    rw [map_zero, neg_zero]
    exact ENNReal.half_lt_self (by simpa using hu) enorm_ne_top
  obtain ⟨K, hK_nhds, hK_sub, hK⟩ := local_compact_nhds h_near
  have hK_pos : μ₁ K ≠ 0 := (μ₁.measure_pos_of_mem_nhds hK_nhds).ne'
  have hK_top : μ₁ K ≠ ⊤ := hK.measure_lt_top.ne
  set a : ℝ≥0∞ := δ * μ₁ K with ha
  have ha_ne : a ≠ 0 := mul_ne_zero hδ_ne hK_pos
  have ha_top : a ≠ ⊤ := ENNReal.mul_ne_top hδ_top hK_top
  set Ig : ℝ≥0∞ := ∫⁻ x : W₁, ‖g x‖ₑ ∂μ₁ with hIg
  have hIg_top : Ig ≠ ⊤ := hg.hasFiniteIntegral.ne
  have hM_top : a⁻¹ * Ig + 1 ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 ha_ne) hIg_top, one_ne_top⟩
  have hB : IsCompact ((fun p : W₁ × W₁ ↦ -p.1 + p.2) '' (K ×ˢ K)) :=
    (hK.prod hK).image (continuous_fst.neg.add continuous_snd)
  refine ⟨_, hB, (a⁻¹ * Ig + 1).toNNReal, fun {I} _ φ v ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hM_top]
  set B : Set W₁ := (fun p : W₁ × W₁ ↦ -p.1 + p.2) '' (K ×ˢ K) with hB_def
  by_cases hv : v = 0
  · simp [hv]
  obtain hN | ⟨N, hN⟩ : (φ ⁻¹' B).encard = ⊤ ∨ ∃ N : ℕ, (φ ⁻¹' B).encard = N := by
    cases (φ ⁻¹' B).encard <;> simp
  · have hv' : ‖v‖ₑ ≠ 0 := by simpa using hv
    rw [hN]
    simp [hv', ENNReal.top_mul]
  -- the majorant `F s = ∫ |v z| · ‖T ρ(z + κ s) u‖ dz`, with `∫ F = ‖g‖₁ ‖v‖₁`
  let F (s : W₁) : ℝ≥0∞ := ∫⁻ z : W, ‖v z‖ₑ * ‖g (t z + s)‖ₑ ∂μ
  have hg_meas : AEStronglyMeasurable g μ₁ := hg.aestronglyMeasurable
  have h_point (x s : W₁) : ‖u (-κ s)‖ₑ * ‖T (heisenbergOp (κ x) v)‖ₑ ≤ F (x + s) := by
    have h_value : (heisenbergOp (κ s) u : Model H) 0 = u (-κ s) * H.β (κ s) 0 := by
      rw [heisenbergOp_apply, zero_sub, mul_comm]
    have h_eq : (T ∘L heisenbergOp (κ x)) (heisenbergRep.integrated v (heisenbergOp (κ s) u)) =
        u (-κ s) • T (heisenbergOp (κ x) v) := by
      rw [integrated_eq_smul, h_value, beta_zero_right, mul_one, map_smul]
      rfl
    rw [← enorm_smul, ← h_eq, heisenbergRep.map_integrated_eq_integral]
    refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun z ↦ ?_))
    rw [enorm_smul]
    congr 1
    rw [ContinuousLinearMap.comp_apply, heisenbergRep.mul, heisenbergRep.mul, smul_smul, map_smul,
      enorm_smul]
    have h_norm (a b : W) : ‖H.β a b‖ₑ = 1 := by
      rw [← ofReal_norm, H.norm_eq_one, ENNReal.ofReal_one]
    have h_arg : κ x + z + κ s = z + κ (x + s) := by
      rw [map_add]
      abel
    rw [enorm_mul, h_norm, h_norm, one_mul, one_mul, h_arg, h_enorm_eq]
  have h_total : ∫⁻ s : W₁, F s ∂μ₁ = Ig * ‖v‖ₑ := by
    have h_meas : AEMeasurable (Function.uncurry fun (s : W₁) (z : W) ↦
        ‖v z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ) (μ₁.prod μ) := by
      fun_prop
    have h_F (s : W₁) : F s = ∫⁻ z : W, ‖v z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ :=
      lintegral_congr fun z ↦ by rw [h_enorm_eq]
    have h_inner (z : W) :
        ∫⁻ s : W₁, ‖v z‖ₑ * ‖T (heisenbergOp (z + κ s) u)‖ₑ ∂μ₁ = Ig * ‖v z‖ₑ := by
      simp_rw [h_enorm_eq]
      rw [lintegral_const_mul' _ _ enorm_ne_top, lintegral_add_left_eq_self (‖g ·‖ₑ), mul_comm]
    have h_norm : ∫⁻ z : W, ‖v z‖ₑ ∂μ = ‖v‖ₑ := by
      rw [← ofReal_norm, norm_eq_integral_norm,
        ofReal_integral_norm_eq_lintegral_enorm v.integrable]
    rw [lintegral_congr h_F, lintegral_lintegral_swap h_meas, lintegral_congr h_inner,
      lintegral_const_mul' _ _ hIg_top, h_norm]
  have h_term (i : I) :
      ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ a⁻¹ * ∫⁻ s in (· - φ i) ⁻¹' K, F s ∂μ₁ := by
    have h_shift : ∫⁻ s in (· - φ i) ⁻¹' K, F s ∂μ₁ = ∫⁻ s in K, F (φ i + s) ∂μ₁ := by
      rw [← (measurePreserving_add_left μ₁ (φ i)).setLIntegral_comp_preimage_emb
        (measurableEmbedding_addLeft (φ i))]
      congr 2
      ext s
      simp
    have h_low : a * ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ≤ ∫⁻ s in K, F (φ i + s) ∂μ₁ := by
      calc a * ‖T (heisenbergOp (κ (φ i)) v)‖ₑ
          = ∫⁻ _ in K, δ * ‖T (heisenbergOp (κ (φ i)) v)‖ₑ ∂μ₁ := by
            rw [setLIntegral_const, ha, mul_right_comm]
        _ ≤ ∫⁻ s in K, F (φ i + s) ∂μ₁ :=
            setLIntegral_mono' hK.measurableSet fun s hs ↦
              (mul_le_mul' (le_of_lt (hK_sub hs)) le_rfl).trans (h_point (φ i) s)
    rw [h_shift]
    calc ‖T (heisenbergOp (κ (φ i)) v)‖ₑ
        = a⁻¹ * (a * ‖T (heisenbergOp (κ (φ i)) v)‖ₑ) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel ha_ne ha_top, one_mul]
      _ ≤ a⁻¹ * ∫⁻ s in K, F (φ i + s) ∂μ₁ := mul_le_mul' le_rfl h_low
  -- a point lies in at most `N` of the sets `φ i + K`
  have h_overlap (y : W₁) : {i : I | y ∈ (· - φ i) ⁻¹' K}.encard ≤ N := by
    obtain h_empty | ⟨j, hj⟩ := {i : I | y ∈ (· - φ i) ⁻¹' K}.eq_empty_or_nonempty
    · rw [h_empty]; simp
    have h_mem (i : I) (hi : y - φ i ∈ K) : φ (i - j) ∈ B :=
      ⟨(y - φ i, y - φ j), ⟨hi, hj⟩, by
        change -(y - φ i) + (y - φ j) = φ (i - j)
        rw [map_sub]
        abel⟩
    rw [← hN]
    exact encard_le_encard_of_injOn (f := (· - j)) h_mem sub_left_injective.injOn
  have h_sum : ∑' i : I, ∫⁻ s in (· - φ i) ⁻¹' K, F s ∂μ₁ ≤ N * (Ig * ‖v‖ₑ) := by
    rw [← lintegral_sum_measure, ← h_total, ← nsmul_eq_mul, ← lintegral_smul_measure]
    exact lintegral_mono' ((sum_restrict_le
      (fun i ↦ measurable_sub_const (φ i) hK.measurableSet) h_overlap).trans
        (nsmul_le_nsmul_right restrict_le_self N)) le_rfl
  calc ∑' i : I, ‖T (heisenbergOp (κ (φ i)) v)‖ₑ
      ≤ ∑' i : I, a⁻¹ * ∫⁻ s in (· - φ i) ⁻¹' K, F s ∂μ₁ := ENNReal.tsum_le_tsum h_term
    _ ≤ a⁻¹ * (N * (Ig * ‖v‖ₑ)) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul' le_rfl h_sum
    _ = N * (a⁻¹ * Ig) * ‖v‖ₑ := by ring
    _ ≤ (φ ⁻¹' B).encard * (a⁻¹ * Ig + 1) * ‖v‖ₑ := by
        rw [hN, ENat.toENNReal_coe]
        gcongr
        exact le_self_add

/-! ### Products of model functions -/

/-- The restriction of `R` to the first factor. -/
@[local simp]
def Rep.left : H₁.Rep X where
  ρ x := R.ρ (S.equiv (x, 0))
  mul x y u := by
    rw [R.mul, S.beta_equiv, ← map_add S.equiv, Prod.mk_add_mk, add_zero, beta_zero_left, mul_one]
  norm_map x u := R.norm_map _ u
  cont := R.cont.comp
    (((map_continuous S.equiv).comp (continuous_fst.prodMk continuous_const)).prodMk continuous_snd)

/-- The restriction of `R` to the second factor. -/
@[local simp]
def Rep.right : H₂.Rep X where
  ρ x := R.ρ (S.equiv (0, x))
  mul x y u := by
    rw [R.mul, S.beta_equiv, ← map_add S.equiv, Prod.mk_add_mk, add_zero, beta_zero_left, one_mul]
  norm_map x u := R.norm_map _ u
  cont := R.cont.comp
    (((map_continuous S.equiv).comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)

/-- The tensor product of model functions; as a function it is `v(x₁) w(x₂)`
(`OrthogonalSum.tmul_apply`). -/
noncomputable def OrthogonalSum.tmul : Model H₁ →L[ℂ] Model H₂ →L[ℂ] Model H :=
  ((heisenbergRep.left S).integrated.flip ∘L (heisenbergRep.right S).integrated.flip vacElem).flip

/-- The product data are a vacuum for the image of the product measure. -/
lemma OrthogonalSum.isVacuum [LocallyCompactSpace W₁] [LocallyCompactSpace W₂] :
    H.IsVacuum ((μ₁.prod μ₂).map S.equiv) e := by
  have h₁ : H₁.IsVacuum μ₁ e₁ := inferInstance
  have h₂ : H₂.IsVacuum μ₂ e₂ := inferInstance
  have he_eq : e = fun x : W ↦ e₁ (S.equiv.symm x).1 * e₂ (S.equiv.symm x).2 :=
    funext fun x ↦ by rw [← S.vac_equiv, S.equiv.apply_symm_apply]
  have h_cont : Continuous e := by
    have hc₁ : Continuous e₁ := h₁.cont
    have hc₂ : Continuous e₂ := h₂.cont
    have hs : Continuous S.equiv.symm := map_continuous S.equiv.symm
    rw [he_eq]
    fun_prop
  refine
    { cont := h_cont
      apply_zero := by
        rw [← map_zero S.equiv, S.vac_equiv, Prod.fst_zero, Prod.snd_zero, h₁.apply_zero,
          h₂.apply_zero, mul_one]
      apply_neg := S.equiv.surjective.forall.mpr fun p ↦ by
        rw [← map_neg, S.vac_equiv, S.vac_equiv, Prod.fst_neg, Prod.snd_neg, h₁.apply_neg,
          h₂.apply_neg]
      conj_apply := S.equiv.surjective.forall.mpr fun p ↦ by
        rw [S.vac_equiv, map_mul, h₁.conj_apply, h₂.conj_apply]
      twisted_conv := S.equiv.surjective.forall₂.mpr fun y x ↦ ?_
      integrable := by
        rw [integrable_map_measure h_cont.aestronglyMeasurable
          (map_continuous S.equiv).aemeasurable]
        exact (h₁.integrable.mul_prod h₂.integrable).congr
          (.of_forall fun p ↦ (S.vac_equiv p).symm) }
  have h_point (z : W₁ × W₂) :
      e (S.equiv z) * (H.β (S.equiv z) (S.equiv y) *
        (H.β (S.equiv z + S.equiv y) (S.equiv x) *
          e (S.equiv x - (S.equiv z + S.equiv y)))) =
      (e₁ z.1 * (H₁.β z.1 y.1 * (H₁.β (z.1 + y.1) x.1 * e₁ (x.1 - (z.1 + y.1))))) *
        (e₂ z.2 * (H₂.β z.2 y.2 * (H₂.β (z.2 + y.2) x.2 * e₂ (x.2 - (z.2 + y.2))))) := by
    rw [← map_add, ← map_sub, S.vac_equiv, S.vac_equiv, S.beta_equiv, S.beta_equiv]
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    ring
  calc _ = ∫ z : W₁ × W₂, _ ∂μ₁.prod μ₂ := S.equiv.isClosedEmbedding.integral_map _
    _ = (e₁ y.1 * e₁ x.1) * (e₂ y.2 * e₂ x.2) := by
        refine (integral_congr_ae (.of_forall h_point)).trans ?_
        rw [integral_prod_mul
          (fun z₁ ↦ e₁ z₁ * (H₁.β z₁ y.1 * (H₁.β (z₁ + y.1) x.1 * e₁ (x.1 - (z₁ + y.1)))))
          (fun z₂ ↦ e₂ z₂ * (H₂.β z₂ y.2 * (H₂.β (z₂ + y.2) x.2 * e₂ (x.2 - (z₂ + y.2))))),
          h₁.twisted_conv, h₂.twisted_conv]
    _ = e (S.equiv y) * e (S.equiv x) := by
        rw [S.vac_equiv, S.vac_equiv, mul_mul_mul_comm]

/-- The splitting preserves the measures: a vacuum fixes the normalisation of Haar measure. -/
lemma OrthogonalSum.measurePreserving_equiv [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] : MeasurePreserving S.equiv (μ₁.prod μ₂) μ where
  measurable := (map_continuous S.equiv).measurable
  map_eq :=
    addHaar_eq_of_integral_eq_one he.integral_norm_sq_eq_one S.isVacuum.integral_norm_sq_eq_one

omit [CompleteSpace X] in
lemma OrthogonalSum.integral_eq_integral_prod [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (f : W → X) :
    ∫ x : W, f x ∂μ = ∫ x : W₁ × W₂, f (S.equiv x) ∂μ₁.prod μ₂ :=
  (S.measurePreserving_equiv.integral_comp S.equiv.isClosedEmbedding.measurableEmbedding f).symm

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
set_option backward.isDefEq.respectTransparency false in
/-- `(v ⊗ w)(x₁, x₂) = v(x₁) w(x₂)`: apply the two reproducing identities one after the other. -/
@[local simp]
lemma OrthogonalSum.tmul_apply : S.tmul v w x = v (S.equiv.symm x).1 * w (S.equiv.symm x).2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  rw [S.equiv.symm_apply_apply]
  change (heisenbergRep.left S).integrated v ((heisenbergRep.right S).integrated w vacElem)
    (S.equiv (a, b)) = v a * w b
  have h_inner (y₁ : W₁) : (heisenbergRep.right S).integrated w vacElem
      (S.equiv (a, b) - S.equiv (y₁, 0)) = e₁ (a - y₁) * w b := by
    rw [← map_sub, Prod.mk_sub_mk, sub_zero]
    refine ((heisenbergRep.right S).map_integrated_eq_integral (valueAt _) w vacElem).trans ?_
    simp only [valueAt_apply, smul_eq_mul]
    rw [← w.integral_mul_beta_mul_eq b, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y₂ ↦ ?_)
    change w y₂ * heisenbergOp (S.equiv (0, y₂)) vacElem (S.equiv (a - y₁, b)) =
      e₁ (a - y₁) * (w y₂ * (H₂.β y₂ b * e₂ (b - y₂)))
    rw [heisenbergOp_apply, vacElem_apply, S.beta_equiv, ← map_sub, Prod.mk_sub_mk, sub_zero,
      S.vac_equiv, beta_zero_left, one_mul]
    ring
  refine ((heisenbergRep.left S).map_integrated_eq_integral (valueAt _) v
    ((heisenbergRep.right S).integrated w vacElem)).trans ?_
  simp only [valueAt_apply, smul_eq_mul]
  rw [← v.integral_mul_beta_mul_eq a, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun y₁ ↦ ?_)
  change v y₁ * heisenbergOp (S.equiv (y₁, 0))
      ((heisenbergRep.right S).integrated w vacElem) (S.equiv (a, b)) =
    v y₁ * (H₁.β y₁ a * e₁ (a - y₁)) * w b
  rw [heisenbergOp_apply, h_inner, S.beta_equiv, beta_zero_left, mul_one]
  ring

open scoped ComplexConjugate in
/-- `⟨v ⊗ w, v' ⊗ w'⟩ = ⟨v, v'⟩ ⟨w, w'⟩`, by Fubini. -/
lemma OrthogonalSum.modelInner_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] (v v' : Model H₁) (w w' : Model H₂) :
    modelInner (S.tmul v w) (S.tmul v' w') = modelInner v v' * modelInner w w' := by
  have h_point (p : W₁ × W₂) :
      conj (S.tmul v w (S.equiv p)) * S.tmul v' w' (S.equiv p) =
        (conj (v p.1) * v' p.1) * (conj (w p.2) * w' p.2) := by
    rw [S.tmul_apply, S.tmul_apply, S.equiv.symm_apply_apply, map_mul, mul_mul_mul_comm]
  rw [modelInner_apply, modelInner_apply, modelInner_apply, S.integral_eq_integral_prod,
    integral_congr_ae (.of_forall h_point)]
  exact integral_prod_mul (fun y : W₁ ↦ conj (v y) * v' y) fun y : W₂ ↦ conj (w y) * w' y

set_option backward.isDefEq.respectTransparency false in
/-- `‖v ⊗ w‖ = ‖v‖ ‖w‖`. -/
lemma OrthogonalSum.norm_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] : ‖S.tmul v w‖ = ‖v‖ * ‖w‖ := by
  have h_point (p : W₁ × W₂) : ‖S.tmul v w (S.equiv p)‖ = ‖v p.1‖ * ‖w p.2‖ := by
    rw [S.tmul_apply, S.equiv.symm_apply_apply, norm_mul]
  rw [norm_eq_integral_norm, norm_eq_integral_norm, norm_eq_integral_norm]
  refine (S.measurePreserving_equiv.integral_comp S.equiv.isClosedEmbedding.measurableEmbedding
    (fun x ↦ ‖S.tmul v w x‖)).symm.trans
    ((integral_congr_ae (.of_forall h_point)).trans ?_)
  exact integral_prod_mul (fun y : W₁ ↦ ‖v y‖) fun y : W₂ ↦ ‖w y‖

/-- The Weil operator of a product action is the tensor product of the two Weil operators. -/
lemma OrthogonalSum.weilRep_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] {G G₁ G₂ : Type*} [Group G] [TopologicalSpace G]
    [DistribMulAction G W] [ContinuousSMul G W] [Group G₁] [TopologicalSpace G₁]
    [DistribMulAction G₁ W₁] [ContinuousSMul G₁ W₁] [Group G₂] [TopologicalSpace G₂]
    [DistribMulAction G₂ W₂] [ContinuousSMul G₂ W₂] (A : H.MultiplierAction μ e G)
    (A₁ : H₁.MultiplierAction μ₁ e₁ G₁) (A₂ : H₂.MultiplierAction μ₂ e₂ G₂) {g : G} {g₁ : G₁}
    {g₂ : G₂} (h_delta_eq : Δ A g = Δ A₁ g₁ * Δ A₂ g₂)
    (h_smul_equiv : ∀ x : W₁ × W₂, g • S.equiv x = S.equiv (g₁ • x.1, g₂ • x.2)) (v : Model H₁)
    (w : Model H₂) :
    weilRep A g (S.tmul v w) = S.tmul (weilRep A₁ g₁ v) (weilRep A₂ g₂ w) := by
  refine IsVacuum.ext fun x ↦ ?_
  obtain ⟨⟨a, b⟩, rfl⟩ := S.equiv.surjective x
  have h_point (p : W₁ × W₂) :
      S.tmul v w (S.equiv p) *
          (H.β (g • S.equiv p) (S.equiv (a, b)) * e (S.equiv (a, b) - g • S.equiv p)) =
        (v p.1 * (H₁.β (g₁ • p.1) a * e₁ (a - g₁ • p.1))) *
          (w p.2 * (H₂.β (g₂ • p.2) b * e₂ (b - g₂ • p.2))) := by
    rw [h_smul_equiv, ← map_sub, S.beta_equiv, S.vac_equiv, S.tmul_apply,
      S.equiv.symm_apply_apply, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [S.tmul_apply, S.equiv.symm_apply_apply, weilRep_apply_eq_integral,
    weilRep_apply_eq_integral, weilRep_apply_eq_integral, S.integral_eq_integral_prod,
    integral_congr_ae (.of_forall h_point), integral_prod_mul
      (fun y : W₁ ↦ v y * (H₁.β (g₁ • y) a * e₁ (a - g₁ • y)))
      (fun y : W₂ ↦ w y * (H₂.β (g₂ • y) b * e₂ (b - g₂ • y))), h_delta_eq]
  ring

/-- Integrating `v ⊗ w` against `R` is integrating `w` over the second factor, then `v` over the
first. -/
lemma Rep.integrated_tmul [LocallyCompactSpace W] [LocallyCompactSpace W₁]
    [LocallyCompactSpace W₂] :
    R.integrated (S.tmul v w) f = (R.left S).integrated v ((R.right S).integrated w f) := by
  have h_rho (p : W₁ × W₂) : R.ρ (S.equiv (p.1, 0)) (R.ρ (S.equiv (0, p.2)) f) =
      R.ρ (S.equiv p) f := by
    rw [R.mul, S.beta_equiv, ← map_add S.equiv, beta_zero_right, beta_zero_left, one_mul,
      one_smul, Prod.mk_add_mk, add_zero, zero_add]
  have h_point (p : W₁ × W₂) : S.tmul v w (S.equiv p) • R.ρ (S.equiv p) f =
      (v p.1 * w p.2) • R.ρ (S.equiv p) f := by
    rw [S.tmul_apply, S.equiv.symm_apply_apply]
  have h_inner (a : W₁) : ∫ b : W₂, (v a * w b) • R.ρ (S.equiv (a, b)) f ∂μ₂ =
      v a • (R.left S).ρ a ((R.right S).integrated w f) := by
    rw [(R.right S).integrated_apply]
    change _ = v a • R.ρ (S.equiv (a, 0)) (∫ b : W₂, w b • R.ρ (S.equiv (0, b)) f ∂μ₂)
    have h_int : Integrable (fun b : W₂ ↦ w b • R.ρ (S.equiv (0, b)) f) μ₂ :=
      w.integrable.smul_bdd ‖f‖ (R.cont.comp (((map_continuous S.equiv).comp
        (continuous_const.prodMk continuous_id)).prodMk continuous_const)).aestronglyMeasurable
        (.of_forall fun b ↦ (R.norm_map _ f).le)
    rw [← (R.ρ (S.equiv (a, 0))).integral_comp_comm h_int, ← integral_smul]
    refine integral_congr_ae (.of_forall fun b ↦ ?_)
    dsimp only
    rw [map_smul, smul_smul, h_rho (a, b)]
  have h_integrable :
      Integrable (fun p : W₁ × W₂ ↦ (v p.1 * w p.2) • R.ρ (S.equiv p) f) (μ₁.prod μ₂) :=
    (v.integrable.mul_prod w.integrable).smul_bdd ‖f‖ (R.cont.comp
      ((map_continuous S.equiv).prodMk continuous_const)).aestronglyMeasurable
      (.of_forall fun p ↦ (R.norm_map _ f).le)
  rw [R.integrated_apply, (R.left S).integrated_apply, S.integral_eq_integral_prod,
    integral_congr_ae (.of_forall h_point), integral_prod _ h_integrable]
  exact integral_congr_ae (.of_forall h_inner)

omit [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] in
/-- The product of the vacua is the vacuum. -/
lemma OrthogonalSum.tmul_vacElem : S.tmul vacElem vacElem = vacElem := by
  refine IsVacuum.ext fun x ↦ ?_
  rw [S.tmul_apply, vacElem_apply, vacElem_apply, vacElem_apply, ← S.vac_equiv,
    S.equiv.apply_symm_apply]

/-- Twisted translation of a product is the product of the twisted translates. -/
lemma OrthogonalSum.heisenbergOp_tmul :
    IsVacuum.heisenbergOp x (S.tmul v w) =
      S.tmul (IsVacuum.heisenbergOp (S.equiv.symm x).1 v)
        (IsVacuum.heisenbergOp (S.equiv.symm x).2 w) := by
  refine IsVacuum.ext fun z ↦ ?_
  obtain ⟨p, rfl⟩ := S.equiv.surjective z
  obtain ⟨q, rfl⟩ := S.equiv.surjective x
  rw [heisenbergOp_apply, ← map_sub, S.tmul_apply, S.tmul_apply, S.beta_equiv,
    S.equiv.symm_apply_apply, S.equiv.symm_apply_apply, S.equiv.symm_apply_apply,
    heisenbergOp_apply, heisenbergOp_apply, Prod.fst_sub, Prod.snd_sub]
  ring

/-- A translate of the vacuum is the product of translates. -/
lemma OrthogonalSum.heisenbergOp_equiv_vacElem (a : W₁) (b : W₂) :
    IsVacuum.heisenbergOp (S.equiv (a, b)) vacElem =
      S.tmul (IsVacuum.heisenbergOp a vacElem) (IsVacuum.heisenbergOp b vacElem) := by
  have h := S.heisenbergOp_tmul vacElem vacElem (S.equiv (a, b))
  rwa [S.tmul_vacElem, S.equiv.symm_apply_apply] at h

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to `{0} × W₂` is a bounded map `r` of models, and
`∫ v(y) ρ(y, 0) u dμ₁(y) = v ⊗ r u`. -/
lemma OrthogonalSum.exists_restriction :
    ∃ r : Model H →L[ℂ] Model H₂,
      (∀ (u : Model H) (b : W₂), r u b = u (S.equiv (0, b))) ∧
      ∀ (v : Model H₁) (u : Model H), (heisenbergRep.left S).integrated v u = S.tmul v (r u) := by
  have h₁ : H₁.IsVacuum μ₁ e₁ := inferInstance
  -- `K y` is the restriction of the translate of the vacuum by `y`
  let K (y : W) : Model H₂ :=
    e₁ (S.equiv.symm y).1 • heisenbergOp (S.equiv.symm y).2 vacElem
  have hK_bound (y : W) : ‖K y‖ ≤ ‖(vacElem : Model H₂)‖ := by
    rw [norm_smul, heisenbergRep.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) (h₁.norm_le_one _)
  have hK_cont : Continuous K := by
    have hc : Continuous e₁ := h₁.cont
    have hs : Continuous S.equiv.symm := map_continuous S.equiv.symm
    exact (hc.comp hs.fst).smul
      (heisenbergRep.cont.comp (hs.snd.prodMk continuous_const))
  obtain ⟨r, hr⟩ : ∃ r : Model H →L[ℂ] Model H₂, ∀ (M : Model H₂ →L[ℂ] ℂ) (N : Model H →L[ℂ] ℂ),
      (∀ y : W, M (K y) = N (heisenbergOp y vacElem)) → ∀ u : Model H, M (r u) = N u :=
    exists_lift hK_cont hK_bound
  have h_apply (u : Model H) (b : W₂) : r u b = u (S.equiv (0, b)) := by
    refine hr (valueAt b) (valueAt (S.equiv (0, b))) (S.equiv.surjective.forall.mpr fun p ↦ ?_) u
    change (e₁ (S.equiv.symm (S.equiv p)).1 •
        (heisenbergOp (S.equiv.symm (S.equiv p)).2 vacElem : Model H₂)) b =
      heisenbergOp (S.equiv p) vacElem (S.equiv (0, b))
    rw [S.equiv.symm_apply_apply, IsVacuum.smul_apply, heisenbergOp_apply, heisenbergOp_apply,
      vacElem_apply, vacElem_apply, S.beta_equiv, ← map_sub, S.vac_equiv, beta_zero_right,
      one_mul, Prod.fst_sub, Prod.snd_sub, zero_sub, h₁.apply_neg]
    ring
  refine ⟨r, h_apply, fun v u ↦ ?_⟩
  have h_eq : (heisenbergRep.left S).integrated v = S.tmul v ∘L r := by
    refine hom_ext (S.equiv.surjective.forall.mpr fun p ↦ ?_)
    obtain ⟨a, b⟩ := p
    rw [S.heisenbergOp_equiv_vacElem, ContinuousLinearMap.comp_apply]
    generalize (heisenbergOp a vacElem : Model H₁) = f
    generalize (heisenbergOp b vacElem : Model H₂) = w
    refine IsVacuum.ext fun z ↦ ?_
    obtain ⟨⟨a', b'⟩, rfl⟩ := S.equiv.surjective z
    have h_one : ∫ y : W₁, v y * heisenbergOp y f a' ∂μ₁ = f 0 * v a' := by
      have h := integrated_apply_eq_integral (x := a') (v := v) (w := f)
        (R := (heisenbergRep : H₁.Rep (Model H₁)))
      rw [integrated_eq_smul, IsVacuum.smul_apply] at h
      exact h.symm
    have h_point (y : W₁) :
        v y * (heisenbergRep.left S).ρ y (S.tmul f w) (S.equiv (a', b')) =
          (v y * heisenbergOp y f a') * w b' := by
      change v y * heisenbergOp (S.equiv (y, 0)) (S.tmul f w) (S.equiv (a', b')) = _
      rw [heisenbergOp_apply, S.beta_equiv, beta_zero_left, mul_one, ← map_sub, Prod.mk_sub_mk,
        sub_zero, S.tmul_apply, S.equiv.symm_apply_apply, heisenbergOp_apply]
      ring
    refine ((heisenbergRep.left S).map_integrated_eq_integral (valueAt _) v (S.tmul f w)).trans ?_
    simp only [valueAt_apply, smul_eq_mul]
    rw [integral_congr_ae (.of_forall h_point), integral_mul_const,
      h_one, S.tmul_apply v, S.equiv.symm_apply_apply, h_apply, S.tmul_apply,
      S.equiv.symm_apply_apply]
    ring
  rw [h_eq, ContinuousLinearMap.comp_apply]

end New.Heisenberg

/-! ## Changes of coordinates

`φ : W' ≃ W` matches the vacua, and matches the phases up to `σ` (identity or conjugation). Then
`v ↦ σ ∘ v ∘ φ` is an isometry of the models. -/

section ModelTransport

open MeasureTheory Measure Complex

namespace New.Heisenberg.IsVacuum

variable {W W' : Type*} [AddCommGroup W] [TopologicalSpace W] [MeasurableSpace W]
  [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W] [LocallyCompactSpace W]
  [AddCommGroup W'] [TopologicalSpace W'] [MeasurableSpace W'] [IsTopologicalAddGroup W']
  [BorelSpace W']
  {H : Heisenberg W} {μ : Measure W} {e : W → ℂ} {H' : Heisenberg W'} {μ' : Measure W'}
  {e' : W' → ℂ} [IsAddHaarMeasure μ] [IsAddHaarMeasure μ'] [he : IsVacuum H μ e]
  [he' : IsVacuum H' μ' e'] {σ : ℂ →+* ℂ} [RingHomIsometric σ] {φ : W' ≃ₜ+ W}

include he he'

variable (H H') in
/-- Matching vacua forces `φ` to preserve the Haar measures. -/
lemma measurePreserving_equiv (hφ : ∀ x : W', e (φ x) = e' x) : MeasurePreserving φ μ' μ := by
  have h_one : ∫ x : W, ‖e x‖ ^ 2 ∂map φ μ' = 1 := by
    have h : ∫ x : W, ‖e x‖ ^ 2 ∂map φ μ' = ∫ x : W', ‖e (φ x)‖ ^ 2 ∂μ' :=
      φ.isClosedEmbedding.integral_map (μ := μ') fun x : W ↦ ‖e x‖ ^ 2
    simp only [hφ] at h
    exact h.trans he'.integral_norm_sq_eq_one
  exact ⟨(map_continuous φ).measurable,
    addHaar_eq_of_integral_eq_one he.integral_norm_sq_eq_one h_one⟩

variable (H H') in
/-- `σ (∫ f dμ) = ∫ σ (f (φ x)) dμ'`: `σ` is a real-linear isometry and `φ` preserves measure. -/
lemma map_integral_eq_integral_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (f : W → ℂ) :
    σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ' := by
  let L : ℂ →ₗᵢ[ℝ] ℂ :=
    { toFun := σ
      map_add' := map_add σ
      map_smul' := map_real_smul σ σ.isometry.continuous
      norm_map' := fun _ ↦ RingHomIsometric.norm_map }
  rw [← (measurePreserving_equiv H H' hφ).integral_comp φ.isClosedEmbedding.measurableEmbedding f]
  exact (L.integral_comp_comm fun x ↦ f (φ x)).symm

omit he in
variable (H' μ') in
omit [MeasurableSpace W] [IsTopologicalAddGroup W] [BorelSpace W] [SecondCountableTopology W]
  [LocallyCompactSpace W] [IsTopologicalAddGroup W'] [BorelSpace W'] [IsAddHaarMeasure μ'] in
/-- `σ (e (φ x)) = e' x`, as `σ` fixes real numbers. -/
lemma map_vacuum_comp_equiv (hφ : ∀ x : W', e (φ x) = e' x) (x : W') : σ (e (φ x)) = e' x := by
  have h_real : ((e' x).re : ℂ) = e' x := conj_eq_iff_re.1 (he'.conj_apply x)
  have h := map_real_smul σ σ.isometry.continuous (e' x).re (1 : ℂ)
  rw [map_one, real_smul, mul_one, h_real] at h
  rw [hφ, h]

/-- The change of variables for integrals and for the vacuum together. -/
lemma map_integral_and_map_vacuum (_hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) :
    (∀ f : W → ℂ, σ (integral μ f) = ∫ x : W', σ (f (φ x)) ∂μ') ∧
      ∀ x : W', σ (e (φ x)) = e' x :=
  ⟨map_integral_eq_integral_comp_equiv H H' hφ, map_vacuum_comp_equiv H' μ' hφ⟩

variable [SecondCountableTopology W']

/-- The `σ`-semilinear map `v ↦ σ ∘ v ∘ φ` between the models. -/
noncomputable def transport (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) : Model H →SL[σ] Model H' :=
  have h_pres : MeasurePreserving φ μ' μ := measurePreserving_equiv H H' hφ
  have h_int (v : Model H) : Integrable (fun x : W' ↦ σ (v (φ x))) μ' := by
    have h : Integrable (fun x : W' ↦ v (φ x)) μ' :=
      h_pres.integrable_comp_of_integrable v.integrable
    exact h.norm.mono' (σ.isometry.continuous.comp_aestronglyMeasurable h.aestronglyMeasurable)
      (.of_forall fun x ↦ (RingHomIsometric.norm_map (σ := σ)).le)
  have h_repr (v : Model H) (x : W') :
      ∫ y : W', σ (v (φ y)) * (H'.β y x * e' (x - y)) ∂μ' = σ (v (φ x)) := by
    rw [← v.integral_mul_beta_mul_eq (φ x), map_integral_eq_integral_comp_equiv H H' hφ]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [map_mul, map_mul, hβ, ← map_sub φ, map_vacuum_comp_equiv H' μ' hφ]
  LinearMap.mkContinuous
    { toFun := fun v ↦ (⟨fun x ↦ σ (v (φ x)), h_int v, h_repr v⟩ : Model H')
      map_add' := fun v w ↦ IsVacuum.ext fun x ↦ map_add σ (v (φ x)) (w (φ x))
      map_smul' := fun a v ↦ IsVacuum.ext fun x ↦ map_mul σ a (v (φ x)) }
    1 fun v ↦ by
      rw [one_mul]
      refine le_of_eq (Eq.trans ?_
        (h_pres.integral_comp φ.isClosedEmbedding.measurableEmbedding fun x ↦ ‖v x‖))
      exact integral_congr_ae (.of_forall fun _ ↦ RingHomIsometric.norm_map)

@[simp]
lemma transport_apply (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) (v : Model H) (x : W') :
    transport hβ hφ v x = σ (v (φ x)) := rfl

/-- Transport is an isometry. -/
lemma norm_transport (hβ : ∀ x y : W', σ (H.β (φ x) (φ y)) = H'.β x y)
    (hφ : ∀ x : W', e (φ x) = e' x) (v : Model H) : ‖transport hβ hφ v‖ = ‖v‖ := by
  refine Eq.trans ?_ ((measurePreserving_equiv H H' hφ).integral_comp
    φ.isClosedEmbedding.measurableEmbedding fun x ↦ ‖v x‖)
  exact integral_congr_ae (.of_forall fun _ ↦ RingHomIsometric.norm_map)

end New.Heisenberg.IsVacuum

end ModelTransport

end
