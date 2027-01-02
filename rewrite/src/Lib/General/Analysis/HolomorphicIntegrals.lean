import Lib.General.Analysis.GaussianIntegral
import Lib.General.Groups.CongruenceSubgroups
import Lib.General.Measure.HaarNormalisation
import Lib.General.Topology

/-!
# Parameter integrals, analyticity, and determinant integrals

Models: analyticity comes from the Cauchy formula on a polydisc (a torus integral with a geometric
kernel); power-law integrals come from the Gamma integral `u^{-s} = Γ(s)⁻¹∫τ^{s-1}e^{-uτ}` and
Gaussians; determinant integrals are done one row at a time.
-/

/-! ## The strong integral of a family of bounded operators -/

section OperatorIntegral

open MeasureTheory Function


variable {Y X Z : Type*} [MeasurableSpace Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  (μ : Measure Y) (F : Y → X →L[ℂ] Z)

/-- The operator `x ↦ ∫ F y x` when it is bounded. -/
noncomputable def New.strongIntegral : X →L[ℂ] Z := invFun (⇑) fun x ↦ ∫ y : Y, F y x ∂μ

lemma New.rep_apply_apply {G : Type*} [Monoid G] (ρ : G →* X →L[ℂ] X) (g h : G) (v : X) :
    ρ g (ρ h v) = ρ (g * h) v := by
  rw [map_mul]
  rfl

lemma HasDerivAt.map_clm {f : ℝ → X} {f' : X} {t : ℝ} (hf : HasDerivAt f f' t) (L : X →L[ℂ] Z) :
    HasDerivAt (fun s : ℝ ↦ L (f s)) (L f') t :=
  (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

lemma New.strongIntegral_apply_of_exists
    (h_exists : ∃ A : X →L[ℂ] Z, ∀ x : X, A x = ∫ y : Y, F y x ∂μ) (x : X) :
    strongIntegral μ F x = ∫ y : Y, F y x ∂μ := by
  obtain ⟨A, hA⟩ := h_exists
  have h : ∃ B : X →L[ℂ] Z, (⇑B) = fun x ↦ ∫ y : Y, F y x ∂μ := ⟨A, funext hA⟩
  exact congrFun (invFun_eq h) x

/-- The graph of `x ↦ (y ↦ F y x) ∈ L¹` is closed, so the map is bounded. -/
lemma New.exists_continuousLinearMap_apply_eq_integral [CompleteSpace X] [CompleteSpace Z]
    (h_int : ∀ x : X, Integrable (fun y : Y ↦ F y x) μ) :
    ∃ A : X →L[ℂ] Z, ∀ x : X, A x = ∫ y : Y, F y x ∂μ := by
  let T : X →ₗ[ℂ] Lp Z 1 μ :=
    { toFun := fun x ↦ (h_int x).toL1 _
      map_add' := fun v w ↦ by
        rw [← Integrable.toL1_add _ _ (h_int v) (h_int w)]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (.of_forall fun y ↦ map_add _ _ _)
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← Integrable.toL1_smul _ (h_int v) c]
        exact (Integrable.toL1_eq_toL1_iff _ _ _ _).2 (.of_forall fun y ↦ map_smul _ _ _) }
  have hcont : Continuous T := by
    refine T.continuous_of_seq_closed_graph fun u x g hu hg ↦ ?_
    -- an `L¹` limit is an almost everywhere limit along a subsequence
    obtain ⟨φ, hφ, h_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
    have hcoe : ∀ᵐ y ∂μ, ∀ n, T (u n) y = F y (u n) :=
      ae_all_iff.2 fun n ↦ (h_int (u n)).coeFn_toL1
    refine Lp.ext ?_
    filter_upwards [h_ae, hcoe, (h_int x).coeFn_toL1] with y h1 h2 h3
    have h4 : Filter.Tendsto (fun n ↦ F y (u (φ n))) .atTop (nhds (F y x)) :=
      ((F y).continuous.tendsto x).comp (hu.comp hφ.tendsto_atTop)
    have h5 : Filter.Tendsto (fun n ↦ F y (u (φ n))) .atTop (nhds (g y)) :=
      h1.congr fun n ↦ h2 (φ n)
    exact (tendsto_nhds_unique h5 h4).trans h3.symm
  refine ⟨L1.integralCLM' ℂ ∘L ⟨T, hcont⟩, fun v ↦ ?_⟩
  change L1.integralCLM' ℂ ((h_int v).toL1 _) = ∫ y : Y, F y v ∂μ
  rw [integral_eq _ (h_int v), L1.integral_eq' ℂ]

lemma New.strongIntegral_apply [CompleteSpace X] [CompleteSpace Z]
    (h_int : ∀ x : X, Integrable (fun y : Y ↦ F y x) μ) (x : X) :
    strongIntegral μ F x = ∫ y : Y, F y x ∂μ :=
  strongIntegral_apply_of_exists μ F (exists_continuousLinearMap_apply_eq_integral μ F h_int) x

end OperatorIntegral

/-! ## Analyticity from the Cauchy formula on a polydisc -/

namespace New

open MeasureTheory Metric ContinuousMap Module Real Finset

attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace

variable {E F K : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {p : E} [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]
  {f : E → K → ℂ}

lemma strongIntegral_eval {mK : MeasurableSpace K} [BorelSpace K] (μ : Measure K)
    [IsFiniteMeasure μ] [R1Space K] (f : C(K, ℂ)) :
    strongIntegral μ (evalCLM ℂ) f = ∫ k : K, f k ∂μ :=
  strongIntegral_apply μ (evalCLM ℂ) (fun g ↦ (g.memLp μ ℂ).integrable le_rfl) f

def DiscreteSeries.IsAnalyticFamily (f : E → K → ℂ) (a : E) : Prop :=
  ∃ g : E → C(K, ℂ), AnalyticAt ℂ g a ∧ ∀ᶠ x : E in nhds a, g x = f x

omit [FiniteDimensional ℂ E] in
lemma DiscreteSeries.IsAnalyticFamily.analyticAt_integral {mK : MeasurableSpace K} [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [R1Space K] (hf : IsAnalyticFamily f p) :
    AnalyticAt ℂ (fun x : E ↦ ∫ k : K, f x k ∂μ) p := by
  obtain ⟨g, hg, h_eq⟩ := hf
  refine (((strongIntegral μ (evalCLM ℂ)).analyticAt (g p)).comp hg).congr ?_
  filter_upwards [h_eq] with x hx
  rw [Function.comp_apply, strongIntegral_eval, hx]

/-- Cauchy's formula on a circle, written as an integral over the angle. -/
lemma integral_cauchyKernel_circleMap {g : ℂ → ℂ} {c w : ℂ} {r : ℝ} (hw : w ∈ ball c r)
    (hg : DifferentiableOn ℂ g (closedBall c r)) :
    ∫ θ : ℝ in Set.Icc 0 (2 * π),
      (circleMap c r θ - w)⁻¹ * ((circleMap c r θ - c) * g (circleMap c r θ) / π / 2) = g w := by
  have h_cauchy : (∮ ζ in C(c, r), (ζ - w)⁻¹ • g ζ) = (2 * π * Complex.I) • g w :=
    hg.circleIntegral_sub_inv_smul hw
  have h_integrand (θ : ℝ) :
      deriv (circleMap c r) θ • (circleMap c r θ - w)⁻¹ • g (circleMap c r θ) = 2 * π * Complex.I *
        ((circleMap c r θ - w)⁻¹ * ((circleMap c r θ - c) * g (circleMap c r θ) / π / 2)) := by
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
    simp only [deriv_circleMap, circleMap_sub_center, smul_eq_mul]
    field_simp
  simp_rw [circleIntegral_def_Icc, h_integrand, integral_const_mul] at h_cauchy
  exact mul_left_cancel₀ Complex.two_pi_I_ne_zero h_cauchy

/-- **Cauchy's formula on a polydisc**, by Fubini and induction on the number of variables. -/
lemma integral_torusKernel {n : ℕ} (f : (Fin n → ℂ) → ℂ) (c w : Fin n → ℂ) (r : ℝ) (hr : 0 < r)
    (hw : ∀ i, w i ∈ ball (c i) r)
    (hf : ∀ z : Fin n → ℂ, (∀ i, z i ∈ closedBall (c i) r) → DifferentiableAt ℂ f z) :
    ∫ θ : Fin n → ℝ in Set.univ.pi fun _ ↦ Set.Icc 0 (2 * π),
      (∏ i, (circleMap (c i) r (θ i) - w i)⁻¹ * ((circleMap (c i) r (θ i) - c i) / π / 2)) *
        f (fun i ↦ circleMap (c i) r (θ i)) = f w := by
  induction n with
  | zero =>
    have h : ∀ z : Fin 0 → ℂ, f z = f w := fun z ↦ congrArg f (Subsingleton.elim _ _)
    have hμ : (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)).real
        (Set.Icc (fun _ ↦ 0) fun _ ↦ 2 * π) = 1 := by
      rw [Set.eq_univ_of_forall fun x ↦ (show x ∈ Set.Icc (fun _ : Fin 0 ↦ (0 : ℝ)) fun _ ↦ 2 * π
        from ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩), Measure.pi_of_empty]
      simp
    simp [h, volume_pi, Fin.prod_univ_zero, hμ]
  | succ n ih =>
    have h_split : ∫ θ : Fin (n + 1) → ℝ in Set.univ.pi fun _ ↦ Set.Icc 0 (2 * π),
        (∏ i, (circleMap (c i) r (θ i) - w i)⁻¹ * ((circleMap (c i) r (θ i) - c i) / π / 2)) *
          f (fun i ↦ circleMap (c i) r (θ i))
        = ∫ t in Set.Icc 0 (2 * π), (circleMap (c 0) r t - w 0)⁻¹ *
            ((circleMap (c 0) r t - c 0) *
              (∫ θ : Fin n → ℝ in Set.univ.pi fun _ ↦ Set.Icc 0 (2 * π),
                (∏ i : Fin n, (circleMap (c i.succ) r (θ i) - w i.succ)⁻¹ *
                  ((circleMap (c i.succ) r (θ i) - c i.succ) / π / 2)) *
                f (Fin.cons (circleMap (c 0) r t) fun i ↦ circleMap (c i.succ) r (θ i))) /
              π / 2) := by
      sorry -- Fubini along `Fin.cons` (integrand continuous on a compact box) and `Fin.prod_univ_succ`
    have h_inner : ∀ ζ ∈ closedBall (c 0) r,
        ∫ θ : Fin n → ℝ in Set.univ.pi fun _ ↦ Set.Icc 0 (2 * π),
          (∏ i : Fin n, (circleMap (c i.succ) r (θ i) - w i.succ)⁻¹ *
            ((circleMap (c i.succ) r (θ i) - c i.succ) / π / 2)) *
          f (Fin.cons ζ fun i ↦ circleMap (c i.succ) r (θ i)) = f (Fin.cons ζ (Fin.tail w)) := by
      intro ζ hζ
      refine ih (fun z ↦ f (Fin.cons ζ z)) (Fin.tail c) (Fin.tail w) (fun i ↦ hw i.succ)
        fun z hz ↦ ?_
      have hcons : Differentiable ℂ fun z : Fin n → ℂ ↦ (Fin.cons ζ z : Fin (n + 1) → ℂ) := by
        refine differentiable_pi.2 fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp
        · simpa using differentiable_apply (𝕜 := ℂ) j
      exact (hf _ (Fin.cases (by simpa using hζ) (fun j ↦ by simpa [Fin.tail] using hz j))).comp z
        (hcons z)
    have h_one : DifferentiableOn ℂ (fun ζ ↦ f (Fin.cons ζ (Fin.tail w))) (closedBall (c 0) r) := by
      intro ζ hζ
      have hcons : Differentiable ℂ fun ζ : ℂ ↦ (Fin.cons ζ (Fin.tail w) : Fin (n + 1) → ℂ) := by
        refine differentiable_pi.2 fun i ↦ ?_
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Fin.cons_zero]; exact differentiable_id
        · simp only [Fin.cons_succ]; exact differentiable_const _
      refine ((hf _ (Fin.cases (by simpa using hζ) fun j ↦ ?_)).comp ζ
        (hcons ζ)).differentiableWithinAt
      simpa [Fin.tail] using ball_subset_closedBall (hw j.succ)
    rw [h_split]
    have h2 := integral_cauchyKernel_circleMap (hw 0) h_one
    rw [Fin.cons_self_tail] at h2
    refine Eq.trans (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_) h2
    rw [h_inner _ (sphere_subset_closedBall (circleMap_mem_sphere _ hr.le t))]

lemma ringInverse_apply_of_isUnit {X : Type*} [TopologicalSpace X] {g : C(X, ℂ)} (hg : IsUnit g)
    (x : X) : Ring.inverse g x = (g x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h := congrArg (fun u : C(X, ℂ) ↦ u x) (Ring.inverse_mul_cancel g hg)
  simpa using h

/-- Integration in the second variable, as a bounded operator `C(K × Θ) → C(K)`. -/
lemma exists_sndIntegral {Θ : Type*} [TopologicalSpace Θ] [CompactSpace Θ] [R1Space Θ]
    [MeasurableSpace Θ] [BorelSpace Θ] (ν : Measure Θ) [IsFiniteMeasure ν] :
    ∃ A : C(K × Θ, ℂ) →L[ℂ] C(K, ℂ), ∀ h k, A h k = ∫ t, h (k, t) ∂ν := by
  let I : C(Θ, ℂ) →L[ℂ] ℂ := strongIntegral ν (evalCLM ℂ)
  have hI : ∀ g : C(Θ, ℂ), I g = ∫ t, g t ∂ν := fun g ↦ strongIntegral_eval ν g
  let L : C(K × Θ, ℂ) →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun h ↦ (⟨I, I.continuous⟩ : C(C(Θ, ℂ), ℂ)).comp h.curry
      map_add' := fun g h ↦ by
        ext k
        change I ((g + h).curry k) = I (g.curry k) + I (h.curry k)
        rw [← map_add]; rfl
      map_smul' := fun a h ↦ by
        ext k
        change I ((a • h).curry k) = a • I (h.curry k)
        rw [← map_smul]; rfl }
  refine ⟨L.mkContinuous ‖I‖ fun h ↦ ?_, fun h k ↦ ?_⟩
  · refine (ContinuousMap.norm_le _ (by positivity)).2 fun k ↦ ?_
    change ‖I (h.curry k)‖ ≤ ‖I‖ * ‖h‖
    refine (I.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t ↦ h.norm_coe_le_norm (k, t)
  · change I (h.curry k) = _
    rw [hI]
    rfl

/-- **Joint continuity and separate holomorphy give analyticity into `C(K, ℂ)`.** -/
lemma isAnalyticFamily_of_continuousAt_of_differentiableAt [R1Space K] {f : E → K → ℂ} {p : E}
    (hf_cont : ∀ᶠ x : E in nhds p, ∀ k : K, ContinuousAt f.uncurry (x, k))
    (hf_diff : ∀ᶠ x : E in nhds p, ∀ k : K, DifferentiableAt ℂ (fun z : E ↦ f z k) x) :
    DiscreteSeries.IsAnalyticFamily f p := by
  -- coordinates
  let n := finrank ℂ E
  let e : E ≃L[ℂ] (Fin n → ℂ) := (finBasis ℂ E).equivFunL
  let c := e p
  rw [← e.symm_map_nhds_eq] at hf_cont hf_diff
  obtain ⟨r, hr, h_ball⟩ : ∃ r > 0, ∀ y ∈ closedBall c r,
      (∀ k : K, ContinuousAt f.uncurry (e.symm y, k)) ∧
        ∀ k : K, DifferentiableAt ℂ (fun z : E ↦ f z k) (e.symm y) :=
    nhds_basis_closedBall.mem_iff.1 (hf_cont.and hf_diff)
  have hpoly : ∀ z : Fin n → ℂ, (∀ i, z i ∈ closedBall (c i) r) → z ∈ closedBall c r :=
    fun z hz ↦ mem_closedBall.2 ((dist_pi_le_iff hr.le).2 fun i ↦ hz i)
  -- the torus, parametrised by angles
  let Θ := Fin n → Set.Icc (0 : ℝ) (2 * π)
  let ν : Measure Θ := Measure.pi fun _ ↦ volume
  haveI : IsFiniteMeasure (volume : Measure (Set.Icc (0 : ℝ) (2 * π))) :=
    ⟨by rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]; exact measure_Icc_lt_top⟩
  haveI : IsFiniteMeasure ν := by dsimp only [ν]; infer_instance
  let ζ : Θ → Fin n → ℂ := fun θ i ↦ circleMap (c i) r (θ i)
  have hζ : Continuous ζ := by fun_prop
  have hζmem : ∀ θ, ∀ i, ζ θ i ∈ closedBall (c i) r := fun θ i ↦
    sphere_subset_closedBall (circleMap_mem_sphere _ hr.le _)
  let G : C(K × Θ, ℂ) :=
    ⟨fun q ↦ (∏ i, (ζ q.2 i - c i) / π / 2) * f (e.symm (ζ q.2)) q.1, by
      refine Continuous.mul (by fun_prop) (continuous_iff_continuousAt.2 fun q ↦ ?_)
      have h1 := (h_ball _ (hpoly _ (hζmem q.2))).1 q.1
      exact h1.comp (f := fun q : K × Θ ↦ (e.symm (ζ q.2), q.1)) (x := q) (by fun_prop)⟩
  -- the factors `ζ_i - z_i` of the Cauchy kernel
  let u : Fin n → (Fin n → ℂ) → C(K × Θ, ℂ) := fun i z ↦
    ⟨fun q ↦ ζ q.2 i - z i, by fun_prop⟩
  have h_unit : ∀ i (z : Fin n → ℂ), z i ∈ ball (c i) r → IsUnit (u i z) := by
    intro i z hz
    refine (isUnit_iff_forall_ne_zero _).2 fun q h ↦ ?_
    have h1 : circleMap (c i) r (q.2 i) = z i := sub_eq_zero.1 h
    have h2 := circleMap_mem_sphere (c i) hr.le (q.2 i)
    rw [h1] at h2
    exact (ne_of_lt (mem_ball.1 hz)) (mem_sphere.1 h2)
  obtain ⟨A, hA⟩ := exists_sndIntegral (K := K) ν
  refine ⟨fun x ↦ A ((∏ i, Ring.inverse (u i (e x))) * G), ?_, ?_⟩
  · have h_inv : ∀ i, AnalyticAt ℂ (fun x : E ↦ Ring.inverse (u i (e x))) p := by
      intro i
      have h_aff : AnalyticAt ℂ (fun x : E ↦ u i c -
          (ContinuousLinearMap.proj i ∘L (e : E →L[ℂ] Fin n → ℂ)) (x - p) • (1 : C(K × Θ, ℂ))) p := by
        refine analyticAt_const.sub (AnalyticAt.fun_smul ?_ analyticAt_const)
        exact ((ContinuousLinearMap.proj i ∘L (e : E →L[ℂ] Fin n → ℂ)).analyticAt _).comp
          (analyticAt_id.sub analyticAt_const)
      have h_eq : (fun x : E ↦ u i c -
          (ContinuousLinearMap.proj i ∘L (e : E →L[ℂ] Fin n → ℂ)) (x - p) • (1 : C(K × Θ, ℂ)))
          = fun x ↦ u i (e x) := by
        funext x
        ext q
        simp [u, c, map_sub]
      rw [h_eq] at h_aff
      have h0 := h_unit i (e p) (mem_ball_self hr)
      have h1 := analyticOnNhd_inverse (𝕜 := ℂ) (u i (e p)) h0
      exact AnalyticAt.comp (f := fun x : E ↦ u i (e x)) (x := p) h1 h_aff
    have h_prod : AnalyticAt ℂ (fun x : E ↦ ∏ i, Ring.inverse (u i (e x))) p :=
      Finset.analyticAt_fun_prod _ fun i _ ↦ h_inv i
    exact (A.analyticAt _).comp (h_prod.mul analyticAt_const)
  · have h_near : ∀ᶠ x in nhds p, e x ∈ ball c r :=
      e.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds c hr)
    filter_upwards [h_near] with x hx
    have hxi : ∀ i, e x i ∈ ball (c i) r := fun i ↦
      mem_ball.2 (lt_of_le_of_lt (dist_le_pi_dist (e x) c i) (mem_ball.1 hx))
    ext k
    rw [hA]
    have h_int := integral_torusKernel (fun z ↦ f (e.symm z) k) c (e x) r hr hxi fun z hz ↦
      ((h_ball z (hpoly z hz)).2 k).comp z e.symm.differentiableAt
    rw [ContinuousLinearEquiv.symm_apply_apply] at h_int
    rw [← h_int]
    have hmp : MeasurePreserving (fun θ : Θ ↦ fun i ↦ (θ i : ℝ)) ν
        (volume.restrict (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) (2 * π))) := by
      rw [volume_pi, Measure.restrict_pi_pi]
      exact measurePreserving_pi _ _ fun _ ↦ measurePreserving_subtype_coe measurableSet_Icc
    have hemb : MeasurableEmbedding (fun θ : Θ ↦ fun i ↦ (θ i : ℝ)) :=
      Continuous.measurableEmbedding (by fun_prop) fun a b h ↦
        funext fun i ↦ Subtype.ext (congrFun h i)
    rw [← hmp.integral_comp hemb]
    refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    simp only [ContinuousMap.mul_apply, ContinuousMap.prod_apply]
    rw [prod_congr rfl fun i _ ↦ ringInverse_apply_of_isUnit (h_unit i (e x) (hxi i)) (k, θ),
      prod_mul_distrib]
    change (∏ i, (ζ θ i - e x i)⁻¹) * ((∏ i, (ζ θ i - c i) / π / 2) * f (e.symm (ζ θ)) k)
      = (∏ i, (ζ θ i - e x i)⁻¹) * (∏ i, (ζ θ i - c i) / π / 2) * f (e.symm (ζ θ)) k
    rw [mul_assoc]

lemma isAnalyticFamily_of_differentiable [R1Space K]
    (hf : ∀ᶠ x : E in nhds p, ∀ k : K,
      ContinuousAt f.uncurry (x, k) ∧ DifferentiableAt ℂ (fun z : E ↦ f z k) x) :
    DiscreteSeries.IsAnalyticFamily f p :=
  isAnalyticFamily_of_continuousAt_of_differentiableAt (hf.mono fun _ hx k ↦ (hx k).1)
    (hf.mono fun _ hx k ↦ (hx k).2)

lemma DiscreteSeries.IsAnalyticFamily.of_analyticAt [R1Space K] {ι : K → F} (hι : Continuous ι)
    (Θ : E × F → ℂ) (hΘ : ∀ k : K, AnalyticAt ℂ Θ (p, ι k)) :
    IsAnalyticFamily (fun (x : E) (k : K) ↦ Θ (x, ι k)) p := by
  have h_near : ∀ᶠ x : E in nhds p, ∀ k : K, AnalyticAt ℂ Θ (x, ι k) := by
    simpa using isCompact_univ.eventually_forall_mem (fun x k ↦ (x, ι k))
      {y | AnalyticAt ℂ Θ y} fun k _ ↦ (hΘ k).eventually_analyticAt
  refine isAnalyticFamily_of_continuousAt_of_differentiableAt ?_
    (h_near.mono fun x hx k ↦ (hx k).differentiableAt.comp x (by fun_prop))
  filter_upwards [h_near] with x hx k
  have h1 : ContinuousAt Θ (x, ι k) := (hx k).continuousAt
  exact h1.comp (f := fun q : E × K ↦ (q.1, ι q.2)) (x := (x, k)) (by fun_prop)

lemma analyticAt_of_eventually_differentiableAt [FiniteDimensional ℂ F] {f : E → F}
    (hf : ∀ᶠ z : E in nhds p, DifferentiableAt ℂ f z) :
    AnalyticAt ℂ f p := by
  let e : F ≃L[ℂ] (Fin (finrank ℂ F) → ℂ) := (finBasis ℂ F).equivFunL
  have h_coord (i : Fin (finrank ℂ F)) : AnalyticAt ℂ (fun y : E ↦ e (f y) i) p := by
    have h_family : DiscreteSeries.IsAnalyticFamily (fun (y : E) (_ : Unit) ↦ e (f y) i) p := by
      refine isAnalyticFamily_of_continuousAt_of_differentiableAt (hf.mono fun z hz _ ↦ ?_)
        (hf.mono fun z hz _ ↦ by fun_prop)
      have h_cont : ContinuousAt f z := hz.continuousAt
      have : ContinuousAt (fun y ↦ e (f y) i) z := by fun_prop
      exact this.comp (f := Prod.fst) (x := (z, ())) continuousAt_fst
    simpa using h_family.analyticAt_integral (.dirac ())
  have h := (e.symm.analyticAt _).comp (AnalyticAt.pi h_coord)
  simpa [Function.comp_def] using h

@[fun_prop]
lemma hasFDerivAt_mvPolynomial_eval {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℂ) (x : ι → ℂ) :
    HasFDerivAt (𝕜 := ℂ) (P.eval ·) (∑ i : ι, (P.pderiv i).eval x • .proj i) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add P Q hP hQ => simpa [add_smul, sum_add_distrib] using hP.fun_add hQ
  | mul_X P i hP =>
    have h := hP.fun_mul (hasFDerivAt_apply i x)
    simpa [add_smul, sum_add_distrib, Pi.single_apply, mul_smul, ← smul_sum, apply_ite] using h

end New

/-! ## Schwarz lemma, differentiation under the integral, Mellin integrals -/

section HolomorphicIntegral

open Complex MeasureTheory Metric Module Set

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] [MeasurableSpace X] {μ : Measure X}

/-- An additive-on-the-diagonal map equals its derivative: zoom in by powers of `1/2`. -/
lemma New.eq_fderiv_of_double (P : E → F) (hP : DifferentiableAt ℂ P 0)
    (h_double : ∀ w : E, P (w + w) = P w + P w) (w : E) :
    P w = fderiv ℂ P 0 w := by
  have h_zero : P 0 = 0 := by simpa using h_double 0
  have h_half (x : E) : (2 : ℂ) • P ((2 : ℂ)⁻¹ • x) = P x := by
    rw [two_smul, ← h_double, ← two_smul ℂ, smul_inv_smul₀ two_ne_zero]
  have quotient_eq (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • w) - P 0) = P w := by
    rw [zero_add, h_zero, sub_zero]
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_inv_rev, mul_smul, mul_smul, h_half, ih]
  have h_norm : Filter.Tendsto (fun n : ℕ ↦ ‖(2 : ℂ) ^ n‖) .atTop .atTop := by
    simpa using tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  exact tendsto_const_nhds_iff.1 ((hP.hasFDerivAt.lim w h_norm).congr quotient_eq)

lemma New.norm_sub_le_of_holomorphic_bdd {f : E → F} {c : E} {r B : ℝ}
    (hf_diff : DifferentiableOn ℂ f (ball c r)) (hf_bound : ∀ w ∈ ball c r, ‖f w‖ ≤ B) {z : E}
    (hz : z ∈ ball c r) :
    ‖f z - f c‖ ≤ 2 * B / r * ‖z - c‖ := by
  have hc : c ∈ ball c r := mem_ball_self (pos_of_mem_ball hz)
  have h_maps : MapsTo f (ball c r) (closedBall (f c) (2 * B)) := fun w hw ↦ by
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hf_bound w hw) (hf_bound c hc))
  simpa [dist_eq_norm] using dist_le_div_mul_dist_of_mapsTo_ball hf_diff h_maps hz

lemma New.aestronglyMeasurable_clm_of_apply [FiniteDimensional ℂ E] {A : X → E →L[ℂ] F}
    (hA : ∀ y : E, AEStronglyMeasurable (fun x : X ↦ A x y) μ) :
    AEStronglyMeasurable A μ := by
  -- an operator is determined by its columns in a basis
  let b : Basis (Fin (finrank ℂ E)) ℂ E := finBasis ℂ E
  let col (i : Fin (finrank ℂ E)) : F →L[ℂ] E →L[ℂ] F :=
    ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have h_sum (x : X) : ∑ i, col i (A x (b i)) = A x :=
    ContinuousLinearMap.coe_injective (b.ext fun i ↦ by simp [col, Finsupp.single_apply])
  exact (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
    (col i).continuous.comp_aestronglyMeasurable (hA (b i))).congr (.of_forall h_sum)

/-- Differentiation under the integral sign: a uniform bound gives a uniform Lipschitz bound. -/
lemma New.eventually_differentiableAt_integral {f : E → X → F} {z : E} {g : X → ℝ}
    [FiniteDimensional ℂ E] (hg : Integrable g μ) (hf : ∀ w : E, AEStronglyMeasurable (f w) μ)
    (h_dom : ∀ᶠ w : E in nhds z, ∀ x : X, DifferentiableAt ℂ (f · x) w ∧ ‖f w x‖ ≤ g x) :
    ∀ᶠ w : E in nhds z, DifferentiableAt ℂ (fun u : E ↦ ∫ x : X, f u x ∂μ) w := by
  filter_upwards [h_dom.eventually_nhds] with w hw
  obtain ⟨r, hr, h_ball⟩ := eventually_nhds_iff_ball.1 hw
  have hw_mem : w ∈ ball w r := mem_ball_self hr
  have h_deriv : ∀ᵐ x ∂μ, HasFDerivAt (f · x) (fderiv ℂ (f · x) w) w :=
    ae_of_all μ fun x ↦ (h_ball w hw_mem x).1.hasFDerivAt
  have h_dir (y : E) : AEStronglyMeasurable (fun x ↦ fderiv ℂ (f · x) w y) μ :=
    aestronglyMeasurable_of_tendsto_ae (nhdsWithin (0 : ℂ) {0}ᶜ)
      (f := fun t x ↦ t⁻¹ • (f (w + t • y) x - f w x)) (fun t ↦ ((hf _).sub (hf _)).const_smul _)
      (h_deriv.mono fun _ hx ↦ (hx.hasLineDerivAt y).tendsto_slope_zero)
  have h_int : Integrable (f w) μ := hg.mono' (hf w) (ae_of_all μ fun x ↦ (h_ball w hw_mem x).2)
  have h_lip : ∀ᵐ x ∂μ, ∀ u ∈ ball w r, ‖f u x - f w x‖ ≤ 2 * g x / r * ‖u - w‖ :=
    .of_forall fun x u hu ↦ norm_sub_le_of_holomorphic_bdd (f := fun v : E ↦ f v x)
      (fun v hv ↦ (h_ball v hv x).1.differentiableWithinAt) (fun v hv ↦ (h_ball v hv x).2) hu
  have h_has : HasFDerivAt (fun u : E ↦ ∫ x, f u x ∂μ) (∫ x, fderiv ℂ (f · x) w ∂μ) w :=
    (hasFDerivAt_integral_of_dominated_loc_of_lip' (ball_mem_nhds w hr) (fun u _ ↦ hf u) h_int
      (aestronglyMeasurable_clm_of_apply h_dir) h_lip ((hg.const_mul 2).div_const r) h_deriv).2
  exact h_has.differentiableAt

lemma New.analyticOnNhd_integral_mul_rpow {T : X → ℂ} {N : X → ℝ} {s t : ℝ}
    (hN_pos : ∀ a : X, 0 < N a) (hN : Measurable N)
    (hs : HasFiniteIntegral (fun a : X ↦ T a * (N a ^ s : ℝ)) μ)
    (ht : Integrable (fun a : X ↦ T a * (N a ^ t : ℝ)) μ) :
    (∀ z ∈ Icc s t, Integrable (fun a : X ↦ T a * (N a ^ z : ℝ)) μ) ∧
      ContinuousOn (fun z : ℝ ↦ ∫ a : X, T a * (N a ^ z : ℝ) ∂μ) (Icc s t) ∧
      AnalyticOnNhd ℝ (fun z : ℝ ↦ ∫ a : X, T a * (N a ^ z : ℝ) ∂μ) (Ioo s t) := by
  simp_rw [ofReal_cpow (hN_pos _).le] at hs ht ⊢
  have h_ne (a : X) : (N a : ℂ) ≠ 0 := ofReal_ne_zero.2 (hN_pos a).ne'
  have h_meas (z : ℂ) : AEStronglyMeasurable (fun a ↦ T a * (N a : ℂ) ^ z) μ := by
    refine (ht.aestronglyMeasurable.mul
      (hN.complex_ofReal.pow_const (z - t)).aestronglyMeasurable).congr (.of_forall fun a ↦ ?_)
    simp only [Pi.mul_apply]
    rw [mul_assoc, ← cpow_add _ _ (h_ne a), add_sub_cancel]
  have hs_int : Integrable (fun a ↦ T a * (N a : ℂ) ^ (s : ℂ)) μ := ⟨h_meas s, hs⟩
  let bound (a : X) : ℝ := ‖T a * (N a : ℂ) ^ (s : ℂ)‖ + ‖T a * (N a : ℂ) ^ (t : ℂ)‖
  have h_bound : Integrable bound μ := hs_int.norm.add ht.norm
  -- convexity in the exponent: the integrand is dominated by the two endpoints
  have h_strip (z : ℂ) (hz : z.re ∈ Icc s t) (a : X) :
      DifferentiableAt ℂ (fun w ↦ T a * (N a : ℂ) ^ w) z ∧ ‖T a * (N a : ℂ) ^ z‖ ≤ bound a := by
    have ha : 0 < N a := hN_pos a
    refine ⟨(differentiableAt_id.const_cpow (.inl (h_ne a))).const_mul _, ?_⟩
    have h_real : N a ^ z.re ≤ N a ^ s + N a ^ t := by
      rcases le_total 1 (N a) with h1 | h1
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hz.2).trans
          (le_add_of_nonneg_left (by positivity))
      · exact (Real.rpow_le_rpow_of_exponent_ge ha h1 hz.1).trans
          (le_add_of_nonneg_right (by positivity))
    simp only [bound, norm_mul, norm_cpow_eq_rpow_re_of_pos ha, ofReal_re, ← mul_add]
    exact mul_le_mul_of_nonneg_left h_real (norm_nonneg _)
  have h_dom (z : ℝ) (hz : z ∈ Icc s t) : ∀ᵐ a ∂μ, ‖T a * (N a : ℂ) ^ (z : ℂ)‖ ≤ bound a :=
    ae_of_all μ fun a ↦ (h_strip z hz a).2
  refine ⟨fun z hz ↦ h_bound.mono' (h_meas z) (h_dom z hz), ?_, fun z hz ↦ ?_⟩
  · exact continuousOn_of_dominated (fun z _ ↦ h_meas z) h_dom h_bound
      (.of_forall fun a ↦ .const_mul (.const_cpow (by fun_prop) (.inl (h_ne a))) (T a))
  · have h_near : ∀ᶠ w in nhds (z : ℂ), w.re ∈ Icc s t :=
      continuous_re.continuousAt.preimage_mem_nhds (by simpa using Icc_mem_nhds hz.1 hz.2)
    exact (New.analyticAt_of_eventually_differentiableAt (New.eventually_differentiableAt_integral
      h_bound h_meas (h_near.mono h_strip))).restrictScalars.comp (ofRealCLM.analyticAt z)

end HolomorphicIntegral

noncomputable instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (V : Submodule ℂ E) :
    @NormedSpace ℂ V _ NormedAddCommGroup.toSeminormedAddCommGroup := V.normedSpace

/-! ## The identity theorem along a submersion -/

lemma New.eq_zero_of_submersion {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] {G : F → ℂ}
    {f : E → F} {f' : E →L[ℂ] F} {a : E} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hf : HasStrictFDerivAt f f' a) (hf' : f'.range = ⊤)
    (h_vanish : ∀ᶠ x : E in nhds a, G (f x) = 0) (y : F) : G y = 0 := by
  have h_near : ∀ᶠ z in nhds (f a), G z = 0 := by
    rwa [← hf.map_nhds_eq_of_surj hf', Filter.eventually_map]
  exact congrFun (hG.eq_of_eventuallyEq analyticOnNhd_const h_near) y

/-! ## Gamma-integral evaluation of power integrals and Hua's bound -/

section HuaIntegral

open ComplexOrder Fintype Function Matrix MatrixOrder MeasureTheory Real Set

/-- The Gamma integral as a lower integral. -/
lemma New.lintegral_rpow_mul_exp {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (a - 1) * rexp (-(r * t))) =
      ENNReal.ofReal ((1 / r) ^ a * Gamma a) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  have hpos : 0 < (1 / r) ^ a * Gamma a := mul_pos (rpow_pos_of_pos (by positivity) _)
    (Gamma_pos_of_pos ha)
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * rexp (-(r * t))) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at h
    exact hpos.ne h
  rw [← h]
  refine (ofReal_integral_eq_lintegral_ofReal hint ?_).symm
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_)
  exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le

/-- If `∫ e^{-τ q} = C τ^{-a}` then `∫ (c + q)^{-s} = C Γ(s-a)/Γ(s) · c^{-(s-a)}`. -/
lemma New.lintegral_add_inv_rpow_of_gaussian {V : Type*} [MeasurableSpace V] {μ : Measure V}
    [SFinite μ] {q : V → ℝ} (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x) {a s c C : ℝ} (hc : 0 < c)
    (ha : a < s) (hs : 0 < s) (hC : 0 ≤ C)
    (hgauss : ∀ τ : ℝ, 0 < τ → ∫⁻ x, ENNReal.ofReal (rexp (-(q x * τ))) ∂μ =
      ENNReal.ofReal (C * τ ^ (-a))) :
    ∫⁻ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s) ∂μ =
      ENNReal.ofReal (C * Gamma (s - a) / Gamma s * (1 / c) ^ (s - a)) := by
  have hΓ : 0 < Gamma s := Gamma_pos_of_pos hs
  have h1 : ∀ x, ENNReal.ofReal ((c + q x)⁻¹ ^ s) = ENNReal.ofReal (Gamma s)⁻¹ *
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * rexp (-(c * t))) *
        ENNReal.ofReal (rexp (-(q x * t))) := by
    intro x
    have hcq : 0 < c + q x := add_pos_of_pos_of_nonneg hc (hq0 x)
    have h2 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ (s - 1) * rexp (-(c * t))) *
        ENNReal.ofReal (rexp (-(q x * t)))
        = ENNReal.ofReal (t ^ (s - 1) * rexp (-((c + q x) * t))) := by
      intro t ht
      rw [← ENNReal.ofReal_mul (mul_nonneg (rpow_nonneg (le_of_lt ht) _) (exp_pos _).le),
        mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rw [setLIntegral_congr_fun measurableSet_Ioi h2, New.lintegral_rpow_mul_exp hs hcq,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hΓ.le), one_div, mul_comm ((c + q x)⁻¹ ^ s),
      inv_mul_cancel_left₀ hΓ.ne']
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap (by fun_prop)]
  have h3 : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ x, ENNReal.ofReal (t ^ (s - 1) * rexp (-(c * t))) *
      ENNReal.ofReal (rexp (-(q x * t))) ∂μ
      = ENNReal.ofReal C * ENNReal.ofReal (t ^ (s - a - 1) * rexp (-(c * t))) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hgauss t ht',
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hC]
    congr 1
    rw [show s - a - 1 = (s - 1) + (-a) by ring, rpow_add ht']
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    New.lintegral_rpow_mul_exp (sub_pos.2 ha) hc, ← ENNReal.ofReal_mul hC,
    ← ENNReal.ofReal_mul (inv_nonneg.2 hΓ.le)]
  congr 1
  field_simp

/-- Euler's beta integral. -/
lemma New.lintegral_norm_add_rpow (z : ℂ) {s : ℝ} (hz : 0 < z.im) (hs : 1 / 2 < s) :
    ∫⁻ t : ℝ, ENNReal.ofReal (‖z + t‖ ^ (-2 * s)) =
      ENNReal.ofReal (√π * Gamma (s - 1 / 2) / Gamma s * z.im ^ (-(2 * s - 1))) := by
  have shift (t : ℝ) : ‖z + ↑(t - z.re)‖ ^ (-2 * s) = (z.im ^ 2 + t ^ 2)⁻¹ ^ s := by
    have h1 : ‖z + ↑(t - z.re)‖ ^ 2 = z.im ^ 2 + t ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [← h1, inv_rpow (by positivity), ← rpow_natCast_mul (norm_nonneg _), neg_mul,
      rpow_neg (norm_nonneg _)]
    norm_num
  rw [← lintegral_sub_right_eq_self _ z.re]
  simp_rw [shift]
  have hgauss : ∀ τ : ℝ, 0 < τ → ∫⁻ t : ℝ, ENNReal.ofReal (rexp (-(t ^ 2 * τ))) =
      ENNReal.ofReal (√π * τ ^ (-(1 / 2 : ℝ))) := by
    intro τ hτ
    have h1 : ∀ t : ℝ, rexp (-(t ^ 2 * τ)) = rexp (-τ * t ^ 2) := fun t ↦ by ring_nf
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hτ)
      (.of_forall fun _ ↦ (exp_pos _).le), integral_gaussian, sqrt_div pi_pos.le,
      rpow_neg hτ.le, ← sqrt_eq_rpow, div_eq_mul_inv]
  rw [New.lintegral_add_inv_rpow_of_gaussian (by fun_prop) (fun t ↦ sq_nonneg t) (pow_pos hz 2) hs
    (by linarith) (sqrt_nonneg _) hgauss]
  have im_pow : (1 / z.im ^ 2) ^ (s - 1 / 2) = z.im ^ (-(2 * s - 1)) := by
    rw [one_div, inv_rpow (by positivity), ← rpow_natCast_mul hz.le, ← rpow_neg hz.le]
    congr 1
    push_cast
    ring
  rw [im_pow]

/-- `det (C*C + (yC)*(yC)) = |det C|² (1 + |y|²)`. -/
lemma New.norm_det_star_mul_self_add_vecMulVec {κ : Type} [Fintype κ] [DecidableEq κ]
    {C : Matrix κ κ ℂ} (_hC : C.det ≠ 0) (y : κ → ℂ) :
    ‖(star C * C + vecMulVec (star (y ᵥ* C)) (y ᵥ* C)).det‖ =
      ‖C.det‖ ^ 2 * (1 + ∑ j : κ, ‖y j‖ ^ 2) := by
  have h_factor : star C * C + vecMulVec (star (y ᵥ* C)) (y ᵥ* C) =
      star C * (1 + vecMulVec (star y) y) * C := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, mul_vecMulVec, vecMulVec_mul, star_vecMul,
      star_eq_conjTranspose]
  have h_det : (1 + vecMulVec (star y) y).det = ((1 + ∑ j, ‖y j‖ ^ 2 : ℝ) : ℂ) := by
    rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Complex.mul_conj']
  rw [h_factor, det_mul, det_mul, h_det, star_eq_conjTranspose, det_conjTranspose, norm_mul,
    norm_mul, norm_star, Complex.norm_of_nonneg (by positivity)]
  ring

lemma New.lintegral_one_add_sum_norm_sq_inv_pow {κ : Type} [Fintype κ] :
    ∫⁻ y : κ → ℂ, ENNReal.ofReal ((1 + ∑ j : κ, ‖y j‖ ^ 2)⁻¹ ^ (card κ + 1)) =
      ENNReal.ofReal (π ^ card κ / (card κ).factorial) := by
  have hgauss : ∀ τ : ℝ, 0 < τ →
      ∫⁻ y : κ → ℂ, ENNReal.ofReal (rexp (-((∑ j, ‖y j‖ ^ 2) * τ))) =
        ENNReal.ofReal (π ^ card κ * τ ^ (-(card κ : ℝ))) := by
    intro τ hτ
    have h1 : ∀ y : κ → ℂ, rexp (-((∑ j, ‖y j‖ ^ 2) * τ)) = ∏ j, rexp (-τ * ‖y j‖ ^ 2) := by
      intro y
      rw [← Real.exp_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by ring)
    have h2 : ∫ z : ℂ, rexp (-τ * ‖z‖ ^ 2) = π / τ := by
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hτ, Complex.finrank_real_complex]
      norm_num
    have h3 : ∫ y : κ → ℂ, ∏ j, rexp (-τ * ‖y j‖ ^ 2) = (π / τ) ^ card κ := by
      rw [integral_fintype_prod_volume_eq_pow (fun z : ℂ ↦ rexp (-τ * ‖z‖ ^ 2)), h2]
    have hint : Integrable fun y : κ → ℂ ↦ ∏ j, rexp (-τ * ‖y j‖ ^ 2) := by
      by_contra hn
      rw [integral_undef hn] at h3
      exact (pow_pos (div_pos pi_pos hτ) _).ne h3
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun y ↦ Finset.prod_nonneg fun _ _ ↦ (exp_pos _).le), h3, div_pow,
      rpow_neg hτ.le, rpow_natCast, div_eq_mul_inv]
  simp_rw [← rpow_natCast _ (card κ + 1)]
  rw [New.lintegral_add_inv_rpow_of_gaussian (by fun_prop)
    (fun y ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) one_pos (by push_cast; linarith)
    (by positivity) (by positivity) hgauss]
  have h4 : ((card κ + 1 : ℕ) : ℝ) - card κ = 1 := by push_cast; ring
  rw [h4, Gamma_one, div_one, one_rpow, mul_one, mul_one, Nat.cast_add_one, Gamma_nat_eq_factorial]

/-- One row of Hua's bound. -/
lemma New.lintegral_norm_det_add_vecMulVec_inv_pow_le {κ : Type} [Fintype κ] [DecidableEq κ]
    {M S : Matrix κ κ ℂ} (hM : M.PosDef) (hS : det S ≠ 0) (a : κ → ℂ) {r : ℕ} (hr : card κ ≤ r) :
    ∫⁻ v : κ → ℂ,
        ENNReal.ofReal (‖(M + vecMulVec (star (v ᵥ* S + a)) (v ᵥ* S + a)).det‖⁻¹ ^ (r + 1)) ≤
      ENNReal.ofReal (π ^ card κ / (card κ).factorial / ‖S.det‖ ^ 2 * ‖M.det‖⁻¹ ^ r) := by
  -- `M = C*C`; substitute so that `v S + a = y C`
  obtain ⟨C, hC_unit, rfl⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hM.isStrictlyPositive
  have hC : C.det ≠ 0 := (C.isUnit_iff_isUnit_det.1 hC_unit).ne_zero
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.2 hS
  have h_subst (y : κ → ℂ) : ((C * S⁻¹)ᵀ *ᵥ y + -a ᵥ* S⁻¹) ᵥ* S + a = y ᵥ* C := by
    rw [mulVec_transpose, add_vecMul, vecMul_vecMul, Matrix.mul_assoc, nonsing_inv_mul _ hSu,
      Matrix.mul_one, vecMul_vecMul, nonsing_inv_mul _ hSu, vecMul_one, neg_add_cancel_right]
  have hdet : (C * S⁻¹)ᵀ.det ≠ 0 := by
    rw [det_transpose, det_mul]
    refine mul_ne_zero hC (isUnit_nonsing_inv_det _ hSu).ne_zero
  let B : ℝ := ‖(star C * C).det‖⁻¹ ^ r / ‖S.det‖ ^ 2
  have hC0 : (0 : ℝ) < ‖C.det‖ := norm_pos_iff.2 hC
  have hS0 : (0 : ℝ) < ‖S.det‖ := norm_pos_iff.2 hS
  have h_jac (u : ℝ) (hu : 0 < u) :
      ‖(C * S⁻¹)ᵀ.det‖ ^ 2 * (‖C.det‖ ^ 2 * u)⁻¹ ^ (r + 1) = B * u⁻¹ ^ (r + 1) := by
    have h1 : ‖(C * S⁻¹)ᵀ.det‖ = ‖C.det‖ / ‖S.det‖ := by
      rw [det_transpose, det_mul, det_nonsing_inv, Ring.inverse_eq_inv', norm_mul, norm_inv,
        div_eq_mul_inv]
    have h2 : ‖(star C * C).det‖ = ‖C.det‖ ^ 2 := by
      rw [det_mul, star_eq_conjTranspose, det_conjTranspose, norm_mul, norm_star, sq]
    simp only [B, h1, h2]
    rw [mul_inv, mul_pow, pow_succ (‖C.det‖ ^ 2)⁻¹, inv_pow]
    field_simp
  calc
    _ = ∫⁻ y : κ → ℂ, .ofReal (‖(C * S⁻¹)ᵀ.det‖ ^ 2) *
          .ofReal ((‖C.det‖ ^ 2 * (1 + ∑ j, ‖y j‖ ^ 2))⁻¹ ^ (r + 1)) := by
      rw [← lintegral_add_right_eq_self _ (-a ᵥ* S⁻¹),
        New.lintegral_eq_norm_det_sq_mul_lintegral_mulVec (C * S⁻¹)ᵀ hdet,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp_rw [h_subst, New.norm_det_star_mul_self_add_vecMulVec hC]
    _ ≤ ∫⁻ y : κ → ℂ, .ofReal B * .ofReal ((1 + ∑ j, ‖y j‖ ^ 2)⁻¹ ^ (card κ + 1)) := by
      refine lintegral_mono fun y ↦ ?_
      have hu : (0 : ℝ) < 1 + ∑ j, ‖y j‖ ^ 2 := by positivity
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity), h_jac _ hu]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact pow_le_pow_of_le_one (by positivity)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))) (Nat.succ_le_succ hr)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        New.lintegral_one_add_sum_norm_sq_inv_pow, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [B]
      ring

/-- **Hua's bound**, one row at a time. -/
lemma New.hua_integral_le {ι κ : Type} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {M : Matrix κ κ ℂ} (S : Matrix κ κ ℂ) (hS : det S ≠ 0) (a : ι → κ → ℂ) (hM : M.PosDef) {c : ℝ}
    (hc : 0 ≤ c) (s : Finset ι) {r : ℕ} (hr : card κ ≤ r) (x : ι → κ → ℂ) :
    (∫⋯∫⁻_s, fun y : ι → κ → ℂ ↦ ENNReal.ofReal (c *
        ‖(M + ∑ i ∈ s, vecMulVec (star (y i ᵥ* S + a i)) (y i ᵥ* S + a i)).det‖⁻¹ ^
          (s.card + r))) x ≤
      ENNReal.ofReal
        (c * ((π ^ card κ / (card κ).factorial / ‖S.det‖ ^ 2) ^ s.card * ‖M.det‖⁻¹ ^ r)) := by
  set K : ℝ := π ^ card κ / (card κ).factorial / ‖S.det‖ ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  induction s using Finset.induction generalizing M r x with
  | empty => simp
  | insert i s hi ih =>
    -- the row `i` is absorbed into the positive definite matrix `M`
    let M' (v : κ → ℂ) : Matrix κ κ ℂ := M + vecMulVec (star (v ᵥ* S + a i)) (v ᵥ* S + a i)
    have h_pos (v : κ → ℂ) : (M' v).PosDef := hM.add_posSemidef (posSemidef_vecMulVec_star_self _)
    have h_inner (v : κ → ℂ) :
        (∫⋯∫⁻_s, fun y : ι → κ → ℂ ↦ ENNReal.ofReal (c *
          ‖(M + ∑ j ∈ insert i s, vecMulVec (star (y j ᵥ* S + a j)) (y j ᵥ* S + a j)).det‖⁻¹ ^
            ((insert i s).card + r))) (update x i v) ≤
          ENNReal.ofReal (c * K ^ s.card) * ENNReal.ofReal (‖(M' v).det‖⁻¹ ^ (r + 1)) := by
      have h1 : (∫⋯∫⁻_s, fun y : ι → κ → ℂ ↦ ENNReal.ofReal (c *
            ‖(M + ∑ j ∈ insert i s, vecMulVec (star (y j ᵥ* S + a j)) (y j ᵥ* S + a j)).det‖⁻¹ ^
              ((insert i s).card + r))) (update x i v)
          = (∫⋯∫⁻_s, fun y : ι → κ → ℂ ↦ ENNReal.ofReal (c *
            ‖(M' v + ∑ j ∈ s, vecMulVec (star (y j ᵥ* S + a j)) (y j ᵥ* S + a j)).det‖⁻¹ ^
              (s.card + (r + 1)))) (update x i v) := by
        refine lintegral_congr fun y ↦ ?_
        have hyi : updateFinset (update x i v) s y i = v := by simp [updateFinset, hi]
        have he : (insert i s).card + r = s.card + (r + 1) := by
          rw [Finset.card_insert_of_notMem hi]; omega
        dsimp only
        rw [Finset.sum_insert hi, hyi, he, ← add_assoc]
      rw [h1, ← ENNReal.ofReal_mul (mul_nonneg hc (pow_nonneg hK _)), mul_assoc]
      exact ih (h_pos v) (Nat.le_succ_of_le hr) (update x i v)
    rw [lmarginal_insert _ (by fun_prop) hi x]
    refine (lintegral_mono h_inner).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (New.lintegral_norm_det_add_vecMulVec_inv_pow_le hM hS (a i) hr)
      _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (pow_nonneg hK _)), Finset.card_insert_of_notMem hi,
      ← hKdef]
    congr 1
    ring

lemma New.pi_pow_div_factorial_le_one {k : ℕ} (hk : 7 ≤ k) : π ^ k / k.factorial ≤ 1 := by
  rw [div_le_one (by positivity)]
  induction k, hk using Nat.le_induction with
  | base =>
    have h : π ^ 7 ≤ 3.15 ^ 7 := pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 7
    refine h.trans ?_
    norm_num [Nat.factorial]
  | succ k hk ih =>
    have h7 : (7 : ℝ) ≤ k := by exact_mod_cast hk
    have h_le : π ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [pi_le_four]
    rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
    exact mul_le_mul h_le ih (by positivity) (by positivity)

/-- `A ↦ S A + c` acts column by column, so its real Jacobian is `|det S|^{2 #κ}`. -/
lemma New.lintegral_comp_mul_add {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {S : Matrix ι ι ℂ} (hS : S.det ≠ 0) (c : Matrix ι κ ℂ) {g : (ι → κ → ℂ) → ENNReal}
    (hg : Measurable g) :
    ∫⁻ A : ι → κ → ℂ, g (S * of A + c) =
      ENNReal.ofReal (‖S.det‖⁻¹ ^ (2 * card κ)) * ∫⁻ A : ι → κ → ℂ, g A := by
  classical
  -- swap rows and columns
  let T : (κ → ι → ℂ) ≃ₗ[ℝ] (ι → κ → ℂ) :=
    { toFun := fun B i j ↦ B j i
      invFun := fun A j i ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let L : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) := S.toLin'.restrictScalars ℝ
  let P : (κ → ι → ℂ) →ₗ[ℝ] (κ → ι → ℂ) := LinearMap.pi fun j ↦ L ∘ₗ LinearMap.proj j
  let f : (ι → κ → ℂ) →ₗ[ℝ] (ι → κ → ℂ) := T.toLinearMap ∘ₗ P ∘ₗ T.symm.toLinearMap
  have hf (A : ι → κ → ℂ) : f A = S * of A := by
    ext i j
    rfl
  have hL : LinearMap.det L = ‖S.det‖ ^ 2 := by
    rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply,
      Complex.normSq_eq_norm_sq]
  have h_det : LinearMap.det f = ‖S.det‖ ^ (2 * card κ) := by
    rw [LinearMap.det_conj, LinearMap.det_pi, Finset.prod_const, Finset.card_univ, hL, ← pow_mul]
  have h_pos : 0 < ‖S.det‖ ^ (2 * card κ) := pow_pos (norm_pos_iff.2 hS) _
  have hfm : Measurable f := f.continuous_of_finiteDimensional.measurable
  calc
    _ = ∫⁻ A : ι → κ → ℂ, g (f A + of.symm c) :=
      lintegral_congr fun A ↦ congrArg g (by rw [hf]; rfl)
    _ = ∫⁻ A, g (A + of.symm c) ∂(Measure.map f volume) :=
      (lintegral_map (hg.comp (measurable_add_const _)) hfm).symm
    _ = _ := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (h_det.trans_ne h_pos.ne'),
        lintegral_smul_measure, lintegral_add_right_eq_self, h_det,
        abs_of_pos (inv_pos.2 h_pos), inv_pow, smul_eq_mul]

lemma New.measurable_det_add_conjTranspose_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (S : Matrix ι ι ℂ) (c : Matrix ι κ ℂ) (G : Matrix κ κ ℂ) :
    Measurable fun A : ι → κ → ℂ ↦ (G + (S * of A + c)ᴴ * (S * of A + c)).det :=
  Continuous.measurable (by fun_prop)

lemma New.lintegral_norm_det_add_inv_pow_le {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Matrix ι ι ℂ} (hS : S.det ≠ 0) (c : Matrix ι κ ℂ) {G : Matrix κ κ ℂ}
    (hG : G.PosDef) {C : ℝ} (hC : 0 ≤ C) (hκ : 7 ≤ card κ) :
    ∫⁻ A : ι → κ → ℂ,
        ENNReal.ofReal (C * ‖(G + (S * of A + c)ᴴ * (S * of A + c)).det‖⁻¹ ^ (card κ + card ι)) ≤
      ENNReal.ofReal (C * (‖S.det‖⁻¹ ^ (2 * card κ) * ‖G.det‖⁻¹ ^ card κ)) := by
  let g (v : ι → κ → ℂ) : ENNReal :=
    .ofReal (C * ‖(G + (of v)ᴴ * of v).det‖⁻¹ ^ (card κ + card ι))
  have h_det : Measurable fun v : ι → κ → ℂ ↦ (G + (of v)ᴴ * of v).det := by
    simpa using New.measurable_det_add_conjTranspose_mul (1 : Matrix ι ι ℂ) (0 : Matrix ι κ ℂ) G
  have hg : Measurable g := by fun_prop
  have h_rows (v : ι → κ → ℂ) : (of v)ᴴ * of v = ∑ i, vecMulVec (star (v i)) (v i) := by
    ext a b
    simp [mul_apply, Matrix.sum_apply, vecMulVec_apply]
  have h_hua : ∫⁻ v, g v ≤ .ofReal (C * ‖G.det‖⁻¹ ^ card κ) := by
    have h1 := New.hua_integral_le (ι := ι) 1 (by simp) 0 hG hC Finset.univ (r := card κ) le_rfl 0
    have h2 : (∫⁻ v, g v) = (∫⋯∫⁻_Finset.univ, fun y : ι → κ → ℂ ↦ ENNReal.ofReal (C *
        ‖(G + ∑ i, vecMulVec (star (y i ᵥ* (1 : Matrix κ κ ℂ) + (0 : ι → κ → ℂ) i))
          (y i ᵥ* (1 : Matrix κ κ ℂ) + (0 : ι → κ → ℂ) i)).det‖⁻¹ ^
          (Finset.univ.card (α := ι) + card κ))) 0 := by
      rw [volume_pi, lintegral_eq_lmarginal_univ (0 : ι → κ → ℂ)]
      congr 2
      funext y
      simp only [g, h_rows, vecMul_one, Pi.zero_apply, add_zero, Finset.card_univ,
        add_comm (card κ)]
    rw [h2]
    refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC))
    rw [det_one, norm_one, one_pow, div_one, Finset.card_univ]
    refine mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) ?_)
    exact New.pi_pow_div_factorial_le_one hκ
  calc
    _ = .ofReal (‖S.det‖⁻¹ ^ (2 * card κ)) * ∫⁻ v, g v := New.lintegral_comp_mul_add hS c hg
    _ ≤ .ofReal (‖S.det‖⁻¹ ^ (2 * card κ)) * .ofReal (C * ‖G.det‖⁻¹ ^ card κ) :=
      mul_le_mul_right h_hua _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end HuaIntegral
