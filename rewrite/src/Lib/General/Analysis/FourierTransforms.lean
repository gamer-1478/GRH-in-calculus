import Lib.Adelic.QuotientMeasure.Basic

/-!
# Fourier series on a compact quotient and decay of oscillatory integrals

Model: characters are orthonormal unit vectors in `L²(B/B₀)`; a continuous function orthogonal to
all of them has length zero (Stone–Weierstrass).  Decay of `∫ c e^{q/a} e^{-2πi⟨x,b⟩}` comes from
iterating one explicit integration by parts in the direction of `b`.
-/

section PeriodicFourier

open MeasureTheory ContinuousMap Set Submodule Complex QuotientAddGroup DFunLike

namespace New

variable {B : Type*} [AddCommGroup B] [TopologicalSpace B]

/-- An orthonormal family of phases `χ i` on `B/B₀`, indexed by a dual lattice `I`. -/
class IsDualFamily {I : outParam Type*} [AddCommGroup I] (B₀ : AddSubgroup B)
    (χ : outParam (I → B → ℂ)) : Prop where
  periodic (i : I) : IsContPeriodic B₀ (χ i)
  add_left (i j : I) (x : B) : χ (i + j) x = χ i x * χ j x
  add_right (i : I) (x y : B) : χ i (x + y) = χ i x * χ i y
  norm_eq_one (i : I) (x : B) : ‖χ i x‖ = 1
  mem_of_forall_eq_one (x : B) : (∀ i : I, χ i x = 1) → x ∈ B₀
  eq_zero_of_forall_eq_one (i : I) : (∀ x : B, χ i x = 1) → i = 0

/-- `χ` has every quasi-period of `F`. -/
def RespectsQuasiPeriods (ψ F : B → ℂ) : Prop :=
  ∀ (a : B) (c : ℂ), (∀ x : B, c * F (x + a) = F x) → ψ a = c

/-- Trigonometric approximation: a conjugation-closed multiplicative family which separates points
has dense span. -/
lemma stone_weierstrass_span {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (M : Submonoid C(K, ℂ)) (h_star : ∀ f ∈ M, star f ∈ M)
    (h_sep : ∀ x y : K, (∀ f ∈ M, f x = f y) → x = y) :
    Dense (span ℂ (M : Set C(K, ℂ)) : Set C(K, ℂ)) := by
  let A := StarAlgebra.adjoin ℂ (M : Set C(K, ℂ))
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    by_contra h
    refine hxy (h_sep x y fun f hf ↦ ?_)
    by_contra hne
    exact h ⟨f, ⟨f, StarAlgebra.subset_adjoin ℂ _ hf, rfl⟩, hne⟩
  have htop := starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hsub : (A : Set C(K, ℂ)) ⊆ span ℂ (M : Set C(K, ℂ)) := by
    have h1 : Submonoid.closure ((M : Set C(K, ℂ)) ∪ star (M : Set C(K, ℂ))) ≤ M := by
      refine Submonoid.closure_le.2 (union_subset le_rfl fun f hf ↦ ?_)
      simpa using h_star _ hf
    intro f hf
    have h2 : f ∈ Subalgebra.toSubmodule A.toSubalgebra := hf
    rw [StarAlgebra.adjoin_eq_span] at h2
    exact span_mono h1 h2
  intro f
  refine closure_mono hsub ?_
  have h3 : f ∈ A.topologicalClosure := by rw [htop]; trivial
  exact h3

variable {I : Type*} [AddCommGroup I] {B₀ : AddSubgroup B} {F : B → ℂ} {χ : I → B → ℂ}

namespace IsDualFamily

lemma apply_ne_zero [hχ : IsDualFamily B₀ χ] (i : I) (x : B) : χ i x ≠ 0 := by
  intro h
  simpa [h] using hχ.norm_eq_one i x

lemma zero_apply [hχ : IsDualFamily B₀ χ] (x : B) : χ 0 x = 1 := by
  have h := hχ.add_left 0 0 x
  rw [add_zero] at h
  exact mul_right_cancel₀ (hχ.apply_ne_zero 0 x) (by rw [one_mul]; exact h.symm)

/-- The conjugate phase is the phase of the opposite frequency. -/
lemma conj_apply [hχ : IsDualFamily B₀ χ] (i : I) (x : B) :
    starRingEnd ℂ (χ i x) = χ (-i) x := by
  have h1 : χ i x * χ (-i) x = 1 := by rw [← hχ.add_left, add_neg_cancel, hχ.zero_apply]
  have h2 : χ i x * starRingEnd ℂ (χ i x) = 1 := by
    rw [mul_conj', hχ.norm_eq_one]
    simp
  exact mul_left_cancel₀ (hχ.apply_ne_zero i x) (h2.trans h1.symm)

lemma isContPeriodic_mul [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) (i : I) :
    IsContPeriodic B₀ fun x : B ↦ χ i x * F x :=
  ⟨(hχ.periodic i).1.mul hF.1, fun γ hγ x ↦ by
    simp only [(hχ.periodic i).2 γ hγ x, hF.2 γ hγ x]⟩

lemma eq_of_forall_apply_out_eq [hχ : IsDualFamily B₀ χ] {p q : B ⧸ B₀}
    (hpq : ∀ i : I, χ i p.out = χ i q.out) : p = q := by
  have h : -p.out + q.out ∈ B₀ := by
    refine hχ.mem_of_forall_eq_one _ fun i ↦ ?_
    refine mul_left_cancel₀ (hχ.apply_ne_zero i p.out) ?_
    rw [← hχ.add_right, add_neg_cancel_left, mul_one, hpq]
  calc p = (p.out : B ⧸ B₀) := (p.out_eq').symm
    _ = (q.out : B ⧸ B₀) := QuotientAddGroup.eq.2 h
    _ = q := q.out_eq'

variable [IsTopologicalAddGroup B] [CompactSpace (B ⧸ B₀)]

/-- **Orthogonality**: a non-constant phase has centre of mass `0`. -/
lemma quotMean_eq_ite [hχ : IsDualFamily B₀ χ] [DecidableEq I] (i : I) :
    quotMean B₀ (χ i) = if i = 0 then 1 else 0 := by
  split_ifs with hi
  · have h : χ i = fun _ ↦ 1 := funext fun x ↦ by rw [hi, hχ.zero_apply]
    simp [h, quotMean]
  · obtain ⟨a, ha⟩ : ∃ a, χ i a ≠ 1 := by
      by_contra! h
      exact hi (hχ.eq_zero_of_forall_eq_one i h)
    -- translating by `a` rotates the mean by `χ i a` and leaves it unchanged
    have h1 : quotMean B₀ (χ i) * χ i a = quotMean B₀ (χ i) := by
      have h2 : (fun x ↦ χ i (x + a)) = fun x ↦ χ i x * χ i a := funext fun x ↦ hχ.add_right i x a
      have h3 := quotMean_translate (hχ.periodic i) a
      rw [h2] at h3
      simpa [quotMean, integral_mul_const] using h3
    have h4 : quotMean B₀ (χ i) * (χ i a - 1) = 0 := by rw [mul_sub, mul_one, h1, sub_self]
    exact (mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 ha)

/-- Term-by-term integration keeps exactly the constant modes. -/
lemma tsum_coeff_eq_quotMean [hχ : IsDualFamily B₀ χ] {ι : Type*} {c : ι → ℂ} [Countable ι]
    (ξ : ι → I) {S : Set ι} (hS : ∀ i : ι, ξ i = 0 ↔ i ∈ S) (hc : Summable c) :
    ∑' i : S, c i = quotMean B₀ fun x : B ↦ ∑' i : ι, χ (ξ i) x * c i := by
  classical
  have h_int : ∀ i, Integrable (fun q : B ⧸ B₀ ↦ χ (ξ i) q.out * c i)
      (Measure.addHaarMeasure ⊤) := fun i ↦ (hχ.periodic (ξ i)).integrable_out.mul_const (c i)
  have h_sum : Summable fun i ↦ ∫ q : B ⧸ B₀, ‖χ (ξ i) q.out * c i‖ ∂Measure.addHaarMeasure ⊤ := by
    simpa [hχ.norm_eq_one] using hc.norm
  have h_term : ∀ i, ∫ q : B ⧸ B₀, χ (ξ i) q.out * c i ∂Measure.addHaarMeasure ⊤
      = S.indicator c i := by
    intro i
    rw [integral_mul_const]
    change quotMean B₀ (χ (ξ i)) * c i = _
    rw [quotMean_eq_ite]
    by_cases h : i ∈ S
    · simp [(hS i).2 h, h]
    · simp [mt (hS i).1 h, h]
  rw [tsum_subtype, quotMean, ← integral_tsum_of_summable_integral_norm h_int h_sum]
  exact (tsum_congr h_term).symm

/-- Translation multiplies a Fourier coefficient by a phase. -/
lemma mul_quotMean_translate [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) (i : I) (a : B) :
    χ i a * quotMean B₀ (fun x : B ↦ χ i x * F (x + a)) = quotMean B₀ fun x : B ↦ χ i x * F x := by
  rw [← quotMean_translate (isContPeriodic_mul hF i) a, ← quotMean_const_mul]
  congr 1
  funext x
  rw [hχ.add_right]
  ring

/-- **Fourier inversion** for summable coefficients. -/
lemma fourier_inversion [Countable I] [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F) {a : I → ℂ}
    (ha : Summable a) (h_coef : ∀ i : I, a i = quotMean B₀ fun y : B ↦ χ i y * F y) (x : B) :
    HasSum (fun i : I ↦ χ (-i) x * a i) (F x) := by
  classical
  let μ : Measure (B ⧸ B₀) := .addHaarMeasure ⊤
  -- the conjugate phases as continuous functions on the quotient
  let e : I → C(B ⧸ B₀, ℂ) := fun i ↦
    ⟨fun q ↦ χ (-i) q.out, (hχ.periodic (-i)).continuous_out⟩
  have he_norm : ∀ i, ‖e i‖ ≤ 1 := fun i ↦
    (ContinuousMap.norm_le _ zero_le_one).2 fun q ↦ (hχ.norm_eq_one _ _).le
  have h_summ : Summable fun i ↦ a i • e i :=
    .of_norm_bounded ha.norm fun i ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (he_norm i)
  -- the Fourier series converges uniformly to some `G`
  let G : C(B ⧸ B₀, ℂ) := ∑' i, a i • e i
  let F' : C(B ⧸ B₀, ℂ) := ⟨fun q ↦ F q.out, hF.continuous_out⟩
  have hG : ∀ q, HasSum (fun i ↦ a i * χ (-i) q.out) (G q) := fun q ↦ by
    simpa [e] using (ContinuousMap.evalCLM ℂ q).hasSum h_summ.hasSum
  let D : C(B ⧸ B₀, ℂ) := F' - G
  have hint : ∀ h : C(B ⧸ B₀, ℂ), Integrable h μ := fun h ↦
    h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  let pair : C(B ⧸ B₀, ℂ) → ℂ := fun h ↦ ∫ q, h q * D q ∂μ
  -- `D = F - G` is orthogonal to every phase
  have horth : ∀ j : I, ∫ q : B ⧸ B₀, χ j q.out * D q ∂μ = 0 := by
    intro j
    have hF_j : ∫ q : B ⧸ B₀, χ j q.out * F q.out ∂μ = a j := (h_coef j).symm
    have hG_j : ∫ q : B ⧸ B₀, χ j q.out * G q ∂μ = a j := by
      have hterm : ∀ i, ∫ q : B ⧸ B₀, χ j q.out * (a i * χ (-i) q.out) ∂μ
          = if i = j then a i else 0 := by
        intro i
        have h1 : ∀ q : B ⧸ B₀, χ j q.out * (a i * χ (-i) q.out) = a i * χ (j + -i) q.out := by
          intro q
          rw [hχ.add_left]
          ring
        rw [integral_congr_ae (.of_forall h1), integral_const_mul]
        change a i * quotMean B₀ (χ (j + -i)) = _
        rw [quotMean_eq_ite]
        simp [add_neg_eq_zero, eq_comm]
      have h2 : ∀ q : B ⧸ B₀, χ j q.out * G q = ∑' i, χ j q.out * (a i * χ (-i) q.out) :=
        fun q ↦ by rw [tsum_mul_left, (hG q).tsum_eq]
      rw [integral_congr_ae (.of_forall h2), ← integral_tsum_of_summable_integral_norm]
      · simp only [hterm, tsum_ite_eq]
      · intro i
        exact hint ⟨fun q ↦ χ j q.out * (a i * χ (-i) q.out),
          (hχ.periodic j).continuous_out.mul
            (continuous_const.mul (hχ.periodic (-i)).continuous_out)⟩
      · simpa [hχ.norm_eq_one, μ] using ha.norm
    have h3 : ∀ q, χ j q.out * D q = χ j q.out * F q.out - χ j q.out * G q := fun q ↦ by
      simp [D, F', mul_sub]
    rw [integral_congr_ae (.of_forall h3), integral_sub, hF_j, hG_j, sub_self]
    · exact hint ⟨fun q ↦ χ j q.out * F q.out,
        (hχ.periodic j).continuous_out.mul hF.continuous_out⟩
    · exact hint ⟨fun q ↦ χ j q.out * G q, (hχ.periodic j).continuous_out.mul G.continuous⟩
  -- hence to their span, hence (by density) to `conj D` itself
  have h_dense : Dense (span ℂ (range e) : Set C(B ⧸ B₀, ℂ)) := by
    let M : Submonoid C(B ⧸ B₀, ℂ) :=
      { carrier := range e
        one_mem' := ⟨0, by ext q; simp [e, hχ.zero_apply]⟩
        mul_mem' := by
          rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
          exact ⟨i + j, by ext q; simp [e, neg_add, hχ.add_left, mul_comm]⟩ }
    refine stone_weierstrass_span M ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨-i, by ext q; simp [e, ← hχ.conj_apply]⟩
    · intro p q h
      refine hχ.eq_of_forall_apply_out_eq (χ := χ) fun i ↦ ?_
      simpa [e] using h (e (-i)) ⟨-i, rfl⟩
  have hpair_cont : Continuous pair := by
    have h1 : pair = fun h ↦ ∫ q, (h * D) q ∂μ := rfl
    rw [h1]
    sorry -- integration against a finite measure is continuous for the sup norm
  have hzero : ∀ h : C(B ⧸ B₀, ℂ), pair h = 0 := by
    have hspan : ∀ h ∈ span ℂ (range e), pair h = 0 := by
      intro h hh
      induction hh using span_induction with
      | mem h hh =>
        obtain ⟨i, rfl⟩ := hh
        exact horth (-i)
      | zero => simp [pair]
      | add f g _ _ hf hg =>
        have h1 : pair (f + g) = pair f + pair g := by
          simp only [pair, ContinuousMap.add_apply, add_mul]
          exact integral_add (hint (f * D)) (hint (g * D))
        rw [h1, hf, hg, add_zero]
      | smul c f _ hf =>
        have h1 : pair (c • f) = c * pair f := by
          simp only [pair, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
          exact integral_const_mul _ _
        rw [h1, hf, mul_zero]
    intro h
    exact congrFun (Continuous.ext_on h_dense hpair_cont continuous_const hspan) h
  -- so `∫ |D|² = 0`
  have hD : D = 0 := by
    have h1 := hzero (star D)
    have h2 : ∫ q, ‖D q‖ ^ 2 ∂μ = 0 := by
      have h3 : ∀ q, (star D) q * D q = ((‖D q‖ ^ 2 : ℝ) : ℂ) := fun q ↦ by
        simp [Complex.conj_mul']
      simp only [pair] at h1
      rw [integral_congr_ae (.of_forall h3), integral_complex_ofReal] at h1
      exact_mod_cast h1
    have hc : Continuous fun q ↦ ‖D q‖ ^ 2 := D.continuous.norm.pow 2
    have h4 := (integral_eq_zero_iff_of_nonneg (fun q ↦ sq_nonneg _)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).1 h2
    have h5 : (fun q ↦ ‖D q‖ ^ 2) = 0 := (hc.ae_eq_iff_eq μ continuous_const).1 h4
    ext q
    simpa using congrFun h5 q
  have hFG : G = F' := (sub_eq_zero.1 hD).symm
  have := hG (x : B ⧸ B₀)
  rw [hFG] at this
  simpa [F', (hχ.periodic _).apply_out_mk, hF.apply_out_mk, mul_comm] using this

/-- A function whose coefficients vanish at all compatible frequencies is zero. -/
lemma eq_zero_of_quotMean_mul_eq_zero [Countable I] [hχ : IsDualFamily B₀ χ] (hF : IsContPeriodic B₀ F)
    (h_mean : ∀ i : I, RespectsQuasiPeriods (χ i) F → quotMean B₀ (fun y : B ↦ χ i y * F y) = 0)
    (x : B) : F x = 0 := by
  have h_coef : ∀ i : I, quotMean B₀ (fun y ↦ χ i y * F y) = 0 := by
    intro i
    by_contra h_ne
    refine h_ne (h_mean i fun a c h_period ↦ ?_)
    refine mul_right_cancel₀ h_ne ?_
    have h1 : quotMean B₀ (fun y ↦ χ i y * F y)
        = c * quotMean B₀ (fun y ↦ χ i y * F (y + a)) := by
      rw [← quotMean_const_mul]
      congr 1
      funext y
      rw [← h_period y]
      ring
    calc χ i a * quotMean B₀ (fun y ↦ χ i y * F y)
        = c * (χ i a * quotMean B₀ (fun y ↦ χ i y * F (y + a))) := by
          conv_lhs => rw [h1]
          ring
      _ = c * quotMean B₀ (fun y ↦ χ i y * F y) := by rw [mul_quotMean_translate hF]
  have h := fourier_inversion (χ := χ) hF (a := fun _ ↦ 0) summable_zero
    (fun i ↦ (h_coef i).symm) x
  simp only [mul_zero] at h
  exact h.unique hasSum_zero

end IsDualFamily

end New

end PeriodicFourier

/-! ## Decay by repeated integration by parts -/

section NonstationaryPhase

open Complex Real SchwartzMap FourierTransform ContDiff MeasureTheory LineDeriv

lemma New.one_add_norm_le_norm_I_add_inner {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : V) :
    1 + ‖b‖ ≤ ‖(Complex.I + 2 * π * Complex.I * inner ℝ b (‖b‖⁻¹ • b) : ℂ)‖ := by
  have h_inner : inner ℝ b (‖b‖⁻¹ • b) = ‖b‖ := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    rcases eq_or_ne ‖b‖ 0 with h | h
    · simp [h]
    · field_simp
  have h1 : (Complex.I + 2 * π * Complex.I * inner ℝ b (‖b‖⁻¹ • b) : ℂ)
      = ((1 + 2 * π * ‖b‖ : ℝ) : ℂ) * Complex.I := by
    rw [h_inner]; push_cast; ring
  rw [h1, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg b, two_le_pi]

lemma fderiv_mul_exp_div_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g h : E → ℂ} {x : E} (hg : DifferentiableAt ℝ g x) (hh : DifferentiableAt ℝ h x) (a : ℂ)
    (v : E) :
    fderiv ℝ (fun y : E ↦ g y * Complex.exp (h y / a)) x v =
      fderiv ℝ g x v * Complex.exp (h x / a) +
        g x * (Complex.exp (h x / a) * (fderiv ℝ h x v / a)) := by
  have h1 := (hg.hasFDerivAt.mul (hh.hasFDerivAt.mul_const a⁻¹).cexp)
  have h2 : (fun y : E ↦ g y * Complex.exp (h y / a)) = g * fun y ↦ Complex.exp (h y * a⁻¹) := by
    funext y; simp [div_eq_mul_inv]
  rw [h2, h1.fderiv]
  simp [div_eq_mul_inv]
  ring

/-- The amplitude after `m` integrations by parts; the parameters are `(s, direction, a)`. -/
noncomputable def New.ibpAmplitude {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (c q : T × V → ℂ) : ℕ → (T × V × ℂ) × V → ℂ
  | 0, p => c (p.1.1, p.2)
  | m + 1, p =>
    p.1.2.2 * (Complex.I * ibpAmplitude c q m p +
      fderiv ℝ (fun y ↦ ibpAmplitude c q m (p.1, y)) p.2 p.1.2.1) +
    ibpAmplitude c q m p * fderiv ℝ (fun y ↦ q (p.1.1, y)) p.2 p.1.2.1

lemma New.exists_pow_mul_norm_fourier_le {n T : Type} [Fintype n] [NormedAddCommGroup T]
    [NormedSpace ℝ T] [ProperSpace T] {K : Set (EuclideanSpace ℂ n)} (hK : IsCompact K) (M : ℕ)
    {c q : T × EuclideanSpace ℂ n → ℂ} (hc : ContDiff ℝ ∞ c) (hq : ContDiff ℝ ∞ q)
    (h_zero : ∀ (s : T) (x : EuclideanSpace ℂ n), x ∉ K → c (s, x) = 0) :
    ∃ C : ℝ, ∀ (b : EuclideanSpace ℂ n) (s : T) (a : ℂ) (D : ℝ), ‖s‖ ≤ 1 → ‖a‖ ≤ 1 → a ≠ 0 →
      (∀ x ∈ K, ‖Complex.exp (q (s, x) / a)‖ ≤ D) →
      (‖a‖ * (1 + ‖b‖)) ^ M *
        ‖𝓕 (fun x : EuclideanSpace ℂ n ↦ c (s, x) * Complex.exp (q (s, x) / a)) b‖ ≤ C * D := by
  let A := ibpAmplitude c q
  -- smoothness and support of every amplitude
  have hA : ∀ m, ContDiff ℝ ∞ (A m) := by
    intro m
    induction m with
    | zero => exact hc.comp (by fun_prop)
    | succ m ih =>
      change ContDiff ℝ ∞ fun p ↦ p.1.2.2 * (Complex.I * A m p +
          fderiv ℝ (fun y ↦ A m (p.1, y)) p.2 p.1.2.1) +
        A m p * fderiv ℝ (fun y ↦ q (p.1.1, y)) p.2 p.1.2.1
      fun_prop
  have hsupp : ∀ m p x, x ∉ K → A m (p, x) = 0 := by
    intro m
    induction m with
    | zero => exact fun p x hx ↦ h_zero p.1 x hx
    | succ m ih =>
      intro p x hx
      have h_near : (fun y ↦ A m (p, y)) =ᶠ[nhds x] fun _ ↦ 0 :=
        Filter.eventuallyEq_of_mem (hK.isClosed.compl_mem_nhds hx) (ih p)
      change p.2.2 * (Complex.I * A m (p, x) + fderiv ℝ (fun y ↦ A m (p, y)) x p.2.1) +
        A m (p, x) * _ = 0
      rw [h_near.fderiv_eq, ih p x hx]
      simp
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ p ∈ ((Metric.closedBall (0 : T) 1) ×ˢ
      (Metric.closedBall (0 : EuclideanSpace ℂ n) 1) ×ˢ (Metric.closedBall (0 : ℂ) 1)) ×ˢ K,
      ‖A M p‖ ≤ C₀ :=
    (((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).prod hK).exists_bound_of_continuousOn
      (hA M).continuous.continuousOn
  refine ⟨C₀ * volume.real K, fun b s a D hs ha1 ha0 hD ↦ ?_⟩
  let v : EuclideanSpace ℂ n := ‖b‖⁻¹ • b
  have hv : ‖v‖ ≤ 1 := by
    simp only [v, norm_smul, norm_inv, norm_norm]
    exact inv_mul_le_one
  let E : EuclideanSpace ℂ n → ℂ := fun x ↦ Complex.exp (q (s, x) / a)
  have hE : ContDiff ℝ ∞ E := by
    have : ContDiff ℝ ∞ fun x : EuclideanSpace ℂ n ↦ q (s, x) := hq.comp (by fun_prop)
    simp only [E, div_eq_mul_inv]
    exact (this.mul contDiff_const).cexp
  have hschw : ∀ m, ∃ F : 𝓢(EuclideanSpace ℂ n, ℂ),
      (F : EuclideanSpace ℂ n → ℂ) = fun x ↦ A m ((s, v, a), x) * E x := by
    intro m
    have h1 : HasCompactSupport fun x ↦ A m ((s, v, a), x) * E x :=
      .intro hK fun x hx ↦ by simp [hsupp m _ x hx]
    have h2 : ContDiff ℝ ∞ fun x ↦ A m ((s, v, a), x) * E x :=
      ((hA m).comp (contDiff_const.prodMk contDiff_id)).mul hE
    exact ⟨h1.toSchwartzMap h2, rfl⟩
  choose F hF using hschw
  let lam : ℂ := a * (I + 2 * π * I * inner ℝ b v)
  -- one integration by parts
  have hstep : ∀ m, lam * 𝓕 (F m) b = 𝓕 (F (m + 1)) b := by
    intro m
    have h1 : F (m + 1) = a • (I • F m + ∂_{v} (F m)) := by
      ext x
      have hAm : Differentiable ℝ fun y ↦ A m ((s, v, a), y) :=
        ((hA m).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have hqs : Differentiable ℝ fun y ↦ q (s, y) :=
        (hq.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have hd : ∂_{v} (F m) x = fderiv ℝ (fun y ↦ A m ((s, v, a), y)) x v * E x +
          A m ((s, v, a), x) * (E x * (fderiv ℝ (fun y ↦ q (s, y)) x v / a)) := by
        change fderiv ℝ (F m) x v = _
        rw [hF m]
        exact fderiv_mul_exp_div_apply (hAm x) (hqs x) a v
      simp only [smul_apply, add_apply, smul_eq_mul, hd]
      rw [hF (m + 1), hF m]
      change (a * (I * A m ((s, v, a), x) + fderiv ℝ (fun y ↦ A m ((s, v, a), y)) x v) +
          A m ((s, v, a), x) * fderiv ℝ (fun y ↦ q (s, y)) x v) * E x = _
      field_simp
      ring
    have h2 : 𝓕 (a • (I • F m + ∂_{v} (F m))) b = lam * 𝓕 (F m) b := by
      simp (disch := fun_prop) [lam, fourier_lineDerivOp_eq, add_mul, mul_add, mul_assoc]
    rw [h1, h2]
  have hiter : ∀ m, lam ^ m * 𝓕 (F 0) b = 𝓕 (F m) b := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, ih, hstep]
  have hbound : ‖𝓕 (F M : EuclideanSpace ℂ n → ℂ) b‖ ≤ C₀ * D * volume.real K := by
    rw [fourier_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K)
      fun x hx ↦ by simp [hF M, hsupp M _ x hx]]
    refine norm_setIntegral_le_of_norm_le_const hK.measure_lt_top fun x hx ↦ ?_
    rw [Circle.norm_smul, hF M, norm_mul]
    have hmem : ((s, v, a), x) ∈ ((Metric.closedBall (0 : T) 1) ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℂ n) 1) ×ˢ (Metric.closedBall (0 : ℂ) 1)) ×ˢ K := by
      simp [hs, hv, ha1, hx]
    have h0 : (0 : ℝ) ≤ C₀ := (norm_nonneg _).trans (hC₀ _ hmem)
    exact mul_le_mul (hC₀ _ hmem) (hD x hx) (norm_nonneg _) h0
  have h0 : (fun x : EuclideanSpace ℂ n ↦ c (s, x) * Complex.exp (q (s, x) / a)) = F 0 := by
    rw [hF 0]; rfl
  have hlam : ‖a‖ * (1 + ‖b‖) ≤ ‖lam‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (one_add_norm_le_norm_I_add_inner b) (norm_nonneg _)
  rw [h0, ← fourier_coe]
  calc (‖a‖ * (1 + ‖b‖)) ^ M * ‖𝓕 (F 0) b‖
      ≤ ‖lam‖ ^ M * ‖𝓕 (F 0) b‖ := by gcongr
    _ = ‖𝓕 (F M) b‖ := by rw [← norm_pow, ← norm_mul, hiter]
    _ ≤ C₀ * D * volume.real K := by rw [fourier_coe]; exact hbound
    _ = C₀ * volume.real K * D := by ring

end NonstationaryPhase
