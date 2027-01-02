import Lib.General.Geometry.EtaleCharts
import Lib.General.Geometry.DenseComplexPoints

/-!
# Geometric points, density, connectedness and specialisation

Model. Geometric points are solutions over algebraically closed fields (Nullstellensatz). Density in
fibres is a statement about open maps of topological spaces, or about polynomials vanishing on a
product. Irreducibility of a torus-like variety is the identity theorem applied to an analytic
parametrisation; smooth points of an irreducible hypersurface come from differentiating it.
-/

noncomputable section

open MvPolynomial

namespace New

variable {σ τ I J : Type}

/-! ## Geometric points -/

/-- A locally closed set `{F = 0, H ≠ 0}` with a point over some field extension of an algebraically
closed field `k` has a point over `k`. -/
theorem exists_section_mem {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [Finite σ] (F : New.Variety.AffSys k σ) (H : MvPolynomial σ k) (v : σ → L) (hv : F.IsSol v)
    (hH : aeval v H ≠ 0) : ∃ w : σ → k, F.IsSol w ∧ aeval w H ≠ 0 := by
  set I : Ideal (MvPolynomial σ k) := Ideal.span (F.eqns : Set (MvPolynomial σ k)) with hI
  have hker : I ≤ RingHom.ker (aeval (R := k) v).toRingHom := Ideal.span_le.2 fun q hq ↦ hv q hq
  have hrad : H ∉ I.radical := by
    rintro ⟨N, hN⟩
    have := hker hN
    rw [RingHom.mem_ker] at this
    change aeval v (H ^ N) = 0 at this
    rw [map_pow] at this
    exact hH (pow_eq_zero_iff'.1 this).1
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := k) I, mem_vanishingIdeal_iff] at hrad
  push Not at hrad
  obtain ⟨w, hw, hw0⟩ := hrad
  exact ⟨w, fun q hq ↦ (mem_zeroLocus_iff.1 hw) q (Ideal.subset_span hq), hw0⟩

/-- A value of a polynomial map attained over an extension is attained over `k`: nonempty fibres have
rational points. -/
theorem exists_point_over {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]
    [Finite σ] [Fintype τ] (F : New.Variety.AffSys k σ) (g : τ → MvPolynomial σ k) (t : τ → k)
    (v : σ → L) (hv : F.IsSol v) (ht : ∀ j, aeval v (g j) = algebraMap k L (t j)) :
    ∃ w : σ → k, F.IsSol w ∧ ∀ j, aeval w (g j) = t j := by
  classical
  let G : New.Variety.AffSys k σ := ⟨F.eqns ∪ Finset.univ.image fun j ↦ g j - C (t j)⟩
  have hG : G.IsSol v := fun q hq ↦ by
    rcases Finset.mem_union.1 hq with hq | hq
    · exact hv q hq
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      rw [map_sub, aeval_C, ht, sub_self]
  obtain ⟨w, hw, -⟩ := exists_section_mem G 1 v hG (by simp)
  refine ⟨w, fun q hq ↦ hw q (Finset.mem_union_left _ hq), fun j ↦ ?_⟩
  have := hw _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  simpa [sub_eq_zero] using this

/-! ## Density -/

/-- Dense in the fibres over a dense set, for an open map, is dense. -/
lemma IsDenseFamily.of_fibres {X S : Type*} [TopologicalSpace X] [TopologicalSpace S]
    {p : X → S} (hp : IsOpenMap p) {D : Set S} (hD : Dense D) {E : Set X}
    (h : ∀ x, p x ∈ D → x ∈ closure E) : Dense E :=
  dense_closure.1 ((hD.preimage hp).mono h)

/-- `D` is dense in `X` for polynomials: whatever vanishes on `D` vanishes on `X`. -/
def IsZeroDense {K : Type*} [CommRing K] (D X : Set (σ → K)) : Prop :=
  D ⊆ X ∧ ∀ p : MvPolynomial σ K, (∀ v ∈ D, eval v p = 0) → ∀ v ∈ X, eval v p = 0

/-- Freezing the first block of variables. -/
lemma eval_specialise_left {K : Type*} [CommRing K] (F : MvPolynomial (σ ⊕ τ) K) (x : σ → K)
    (y : τ → K) :
    eval y (aeval (Sum.elim (fun i ↦ C (x i)) X) F) = eval (Sum.elim x y) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    rcases j with j | j <;> simp

lemma eval_specialise_right {K : Type*} [CommRing K] (F : MvPolynomial (σ ⊕ τ) K) (x : σ → K)
    (y : τ → K) :
    eval x (aeval (Sum.elim X fun j ↦ C (y j)) F) = eval (Sum.elim x y) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    rcases j with j | j <;> simp

/-- **Products of dense families are dense**: apply density one block of variables at a time. -/
theorem IsSeparatingFamily.prod {K : Type*} [CommRing K] {D X : Set (σ → K)}
    {E Y : Set (τ → K)} (hD : IsZeroDense D X) (hE : IsZeroDense E Y) :
    IsZeroDense {v : σ ⊕ τ → K | v ∘ Sum.inl ∈ D ∧ v ∘ Sum.inr ∈ E}
      {v | v ∘ Sum.inl ∈ X ∧ v ∘ Sum.inr ∈ Y} := by
  refine ⟨fun v hv ↦ ⟨hD.1 hv.1, hE.1 hv.2⟩, fun F hF v hv ↦ ?_⟩
  have h1 : ∀ x ∈ D, ∀ y ∈ Y, eval (Sum.elim x y) F = 0 := fun x hx y hy ↦ by
    rw [← eval_specialise_left]
    refine hE.2 _ (fun z hz ↦ ?_) y hy
    rw [eval_specialise_left]
    exact hF _ ⟨by simpa using hx, by simpa using hz⟩
  have h2 : eval (v ∘ Sum.inl)
      (aeval (Sum.elim MvPolynomial.X fun j ↦ C (v (Sum.inr j))) F) = 0 := by
    refine hD.2 _ (fun x hx ↦ ?_) _ hv.1
    rw [eval_specialise_right]
    exact h1 x hx _ hv.2
  rwa [eval_specialise_right, show Sum.elim (v ∘ Sum.inl) (fun j ↦ v (Sum.inr j)) = v from
    Sum.elim_comp_inl_inr v] at h2

/-- A property invariant under translations that holds somewhere holds everywhere: local properties
of a group variety can be checked on any nonempty open set. -/
lemma AddObj.property_of_isOpenImmersion {G : Type*} [AddGroup G] {P : G → Prop}
    (h : ∀ g x, P x → P (g + x)) (hne : ∃ x, P x) (y : G) : P y := by
  obtain ⟨x, hx⟩ := hne
  simpa using h (y + -x) x hx

/-! ## Irreducibility through an analytic parametrisation -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A polynomial in analytic functions is analytic. -/
lemma analyticOnNhd_eval_comp (u : E → σ → ℂ) (hu : ∀ i, AnalyticOnNhd ℂ (fun z ↦ u z i) Set.univ)
    (p : MvPolynomial σ ℂ) : AnalyticOnNhd ℂ (fun z ↦ eval (u z) p) Set.univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using analyticOnNhd_const
  | add p q hp hq => simpa only [map_add] using! hp.fun_add hq
  | mul_X p j hp => simpa only [map_mul, eval_X] using! hp.mul (hu j)

/-- **Irreducibility.** If a set of points is the image of an entire map (for a complex torus, its
theta uniformisation), a product of polynomials vanishes on it only if a factor does. -/
theorem isIntegral_of_uniformisation (u : E → σ → ℂ)
    (hu : ∀ i, AnalyticOnNhd ℂ (fun z ↦ u z i) Set.univ) (p q : MvPolynomial σ ℂ)
    (h : ∀ z, eval (u z) (p * q) = 0) : (∀ z, eval (u z) p = 0) ∨ ∀ z, eval (u z) q = 0 := by
  by_cases hp : ∀ z, eval (u z) p = 0
  · exact Or.inl hp
  push Not at hp
  obtain ⟨z₀, hz₀⟩ := hp
  have hcont : ContinuousAt (fun z ↦ eval (u z) p) z₀ :=
    (analyticOnNhd_eval_comp u hu p z₀ trivial).continuousAt
  have hq : (fun z ↦ eval (u z) q) =ᶠ[nhds z₀] 0 := by
    filter_upwards [hcont.eventually_ne hz₀] with z hz
    exact (mul_eq_zero.1 (by simpa using h z)).resolve_left hz
  exact Or.inr fun z ↦ (analyticOnNhd_eval_comp u hu q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ z₀) hq (Set.mem_univ z)

/-! ## Smooth points -/

/-- A nonconstant irreducible polynomial in characteristic zero does not divide all its partial
derivatives. -/
lemma exists_not_dvd_pderiv {K : Type} [Field K] [CharZero K] [Finite σ] {F : MvPolynomial σ K}
    (hF : Irreducible F) : ∃ i, ¬F ∣ pderiv i F := by
  sorry -- F is nonconstant, so some `pderiv i F` is nonzero and of smaller total degree than `F`

/-- **The smooth locus of an irreducible hypersurface is nonempty**: by the Nullstellensatz a
gradient vanishing on all of `F = 0` would be divisible by `F`. -/
theorem dense_smoothLocus_of_isDenseFamily {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Finite σ] {F : MvPolynomial σ K} (hF : Irreducible F) :
    ∃ (w : σ → K) (i : σ), aeval w F = 0 ∧ aeval w (pderiv i F) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_not_dvd_pderiv hF
  have hprime : (Ideal.span {F}).IsPrime :=
    (Ideal.span_singleton_prime hF.ne_zero).2 (UniqueFactorizationMonoid.irreducible_iff_prime.1 hF)
  have h : pderiv i F ∉ (Ideal.span {F}).radical := by
    rw [hprime.radical, Ideal.mem_span_singleton]
    exact hi
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff] at h
  push Not at h
  obtain ⟨w, hw, hw0⟩ := h
  exact ⟨w, i, mem_zeroLocus_iff.1 hw F (Ideal.mem_span_singleton_self F), hw0⟩

end New

/-! ## Specialisation to geometric points -/

namespace New.Variety

/-- Every solution specialises to a geometric solution with the property `Q`: all polynomials
vanishing at the first vanish at the second. -/
def AllSpecializeTo {k σ : Type} [CommRing k] (F : AffSys k σ)
    (Q : ∀ (L : Type) [Field L] [Algebra k L], (σ → L) → Prop) : Prop :=
  ∀ (K : Type) [Field K] [Algebra k K] (s : σ → K), F.IsSol s →
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : IsAlgClosed L) (t : σ → L),
      F.IsSol t ∧ Q L t ∧ ∀ p : MvPolynomial σ k, aeval s p = 0 → aeval t p = 0

end New.Variety

end
