import Lib.General.Geometry.EtaleCharts

/-!
# Points of projective zero sets: affine charts, rescaling, compactness, descent

Model. A proper space is a projective zero set. Properness is the fact that a coordinate vector can
be rescaled so that all entries are integral and one of them is `1`; over `ℂ` it is compactness of
the solutions on the unit sphere.
-/

noncomputable section

open MvPolynomial

namespace New.Variety

variable {k : Type} [CommRing k] {ι σ : Type} {d n : ℕ}

/-! ## Affine charts -/

open scoped Classical in
/-- The `i`-th affine chart: the equations of `V` together with `X_i = 1`. -/
def affineChart (V : ProjVar k ι) (i : ι) : AffSys k ι :=
  ⟨insert (X i - 1) (V.eqns.image Form.poly)⟩

lemma affineChart_isSol {A : Type*} [CommRing A] [Algebra k A] (V : ProjVar k ι) (i : ι)
    (v : ι → A) : (affineChart V i).IsSol v ↔ V.IsSol v ∧ v i = 1 := by
  classical
  simp only [AffSys.IsSol, affineChart, Finset.forall_mem_insert, Finset.forall_mem_image,
    map_sub, aeval_X, map_one, sub_eq_zero]
  exact and_comm

/-- Over a local ring every point is, after rescaling, a solution of one of the affine charts. -/
lemma exists_affineChart_representative {A : Type*} [CommRing A] [Algebra k A] {V : ProjVar k ι}
    {v : ι → A} (hv : V.IsPoint v) :
    ∃ (i : ι) (w : ι → A), Proportional v w ∧ (affineChart V i).IsSol w := by
  obtain ⟨i, hi⟩ := hv.2
  obtain ⟨w, hw, h1, hp⟩ := V.exists_affine_representative hv hi
  exact ⟨i, w, hw, (affineChart_isSol V i w).2 ⟨hp.1, h1⟩⟩

/-! ## One ring through which all local points factor -/

/-- The coordinate ring of the `i`-th affine chart. -/
abbrev chartRing (V : ProjVar k ι) (i : ι) :=
  MvPolynomial ι k ⧸ Ideal.span ((affineChart V i).eqns : Set (MvPolynomial ι k))

/-- Product of the chart rings: the functions on the disjoint union of the affine charts. -/
abbrev coveringRing (V : ProjVar k ι) := ∀ i : ι, chartRing V i

/-- The universal vector: in the `i`-th factor, the coordinate functions of the `i`-th chart. -/
def universalPoint (V : ProjVar k ι) : ι → coveringRing V :=
  fun j _ ↦ Ideal.Quotient.mk _ (X j)

/-- A solution of the `i`-th chart is a homomorphism from its coordinate ring. -/
def chartEval {A : Type*} [CommRing A] [Algebra k A] (V : ProjVar k ι) (i : ι) (w : ι → A)
    (hw : (affineChart V i).IsSol w) : chartRing V i →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ (aeval w) fun p hp ↦ by
    have : Ideal.span ((affineChart V i).eqns : Set (MvPolynomial ι k)) ≤
        RingHom.ker (aeval (R := k) w).toRingHom := Ideal.span_le.2 fun q hq ↦ hw q hq
    exact this hp

lemma chartEval_mk_X {A : Type*} [CommRing A] [Algebra k A] (V : ProjVar k ι) (i : ι)
    (w : ι → A) (hw : (affineChart V i).IsSol w) (j : ι) :
    chartEval V i w hw (Ideal.Quotient.mk _ (X j)) = w j := aeval_X w j

/-- Every point with values in a local ring comes from the universal vector. -/
theorem exists_algHom_coveringRing {A : Type*} [CommRing A] [Algebra k A] {V : ProjVar k ι}
    {v : ι → A} (hv : V.IsPoint v) :
    ∃ u : coveringRing V →ₐ[k] A, Proportional v fun j ↦ u (universalPoint V j) := by
  obtain ⟨i, w, hp, hw⟩ := exists_affineChart_representative hv
  refine ⟨(chartEval V i w hw).comp (Pi.evalAlgHom k (chartRing V) i), ?_⟩
  have : (fun j ↦ ((chartEval V i w hw).comp (Pi.evalAlgHom k (chartRing V) i))
      (universalPoint V j)) = w := funext fun j ↦ chartEval_mk_X V i w hw j
  rwa [this]

/-! ## Rescaling: the valuative criterion -/

/-- **Valuative criterion.** A point over a field can be rescaled to have all entries in a given
valuation ring and one entry equal to `1`: divide by a coordinate of largest size. -/
theorem exists_integral_representative [Finite ι] {K : Type*} [Field K] (O : ValuationSubring K)
    (v : ι → K) (hv : ∃ i, v i ≠ 0) :
    ∃ (i : ι) (w : ι → K), Proportional v w ∧ w i = 1 ∧ ∀ j, w j ∈ O := by
  have := Fintype.ofFinite ι
  obtain ⟨i₀, h₀⟩ := hv
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ O.valuation (v j))
    ⟨i₀, Finset.mem_univ _⟩
  have hne : v i ≠ 0 := fun h ↦ by
    have := hi i₀ (Finset.mem_univ _)
    rw [h, map_zero, le_zero_iff, map_eq_zero] at this
    exact h₀ this
  refine ⟨i, fun j ↦ (v i)⁻¹ * v j, ⟨_, (inv_ne_zero hne).isUnit, rfl⟩, inv_mul_cancel₀ hne,
    fun j ↦ (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_mul, map_inv₀]
  have hpos : O.valuation (v i) ≠ 0 := (map_ne_zero _).2 hne
  calc (O.valuation (v i))⁻¹ * O.valuation (v j)
      ≤ (O.valuation (v i))⁻¹ * O.valuation (v i) :=
        mul_le_mul_right (hi j (Finset.mem_univ _)) _
    _ = 1 := inv_mul_cancel₀ hpos

/-- Properness: a point over a field, with the ground ring integral, is the image of the universal
vector under a homomorphism with values in the valuation ring. -/
theorem exists_algHom_coveringRing_mem [Finite ι] {K : Type*} [Field K] [Algebra k K]
    (O : ValuationSubring K) (hk : ∀ c : k, algebraMap k K c ∈ O) {V : ProjVar k ι} {v : ι → K}
    (hv : V.IsPoint v) :
    ∃ u : coveringRing V →ₐ[k] K, (∀ t, u t ∈ O) ∧
      Proportional v fun j ↦ u (universalPoint V j) := by
  obtain ⟨i₀, h₀⟩ := hv.2
  obtain ⟨i, w, hp, h1, hO⟩ := exists_integral_representative O v ⟨i₀, h₀.ne_zero⟩
  have hw : (affineChart V i).IsSol w :=
    (affineChart_isSol V i w).2 ⟨(hv.of_proportional hp).1, h1⟩
  refine ⟨(chartEval V i w hw).comp (Pi.evalAlgHom k (chartRing V) i), fun t ↦ ?_, ?_⟩
  · have hval (p : MvPolynomial ι k) : aeval w p ∈ O := by
      induction p using MvPolynomial.induction_on with
      | C a => rw [aeval_C]; exact hk a
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)
    obtain ⟨p, hp'⟩ := Ideal.Quotient.mk_surjective (t i)
    change chartEval V i w hw (t i) ∈ O
    rw [← hp']
    exact hval p
  · have : (fun j ↦ ((chartEval V i w hw).comp (Pi.evalAlgHom k (chartRing V) i))
        (universalPoint V j)) = w := funext fun j ↦ chartEval_mk_X V i w hw j
    rwa [this]

/-! ## Compactness over `ℂ` -/

/-- Limits of solutions are solutions. -/
lemma isClosed_setOf_isSol [Algebra k ℂ] (V : ProjVar k ι) :
    IsClosed {v : ι → ℂ | V.IsSol v} := by
  have h : {v : ι → ℂ | V.IsSol v} =
      ⋂ q ∈ V.eqns, {v | MvPolynomial.eval v (MvPolynomial.map (algebraMap k ℂ) q.poly) = 0} := by
    ext v
    simp [ProjVar.IsSol, Form.eval, MvPolynomial.eval_map, aeval_def]
  rw [h]
  exact isClosed_biInter fun q _ ↦ isClosed_eq (MvPolynomial.continuous_eval _) continuous_const

/-- A projective zero set is compact: its solutions on the unit sphere. -/
theorem isCompact_unit_solutions [Algebra k ℂ] [Fintype ι] (V : ProjVar k ι) :
    IsCompact (Metric.sphere (0 : ι → ℂ) 1 ∩ {v | V.IsSol v}) :=
  (isCompact_sphere 0 1).inter_right (isClosed_setOf_isSol V)

/-! ## Closed subsystems -/

/-- Membership of the image of a point in a closed subsystem is the vanishing of an ideal. -/
lemma exists_ideal_le_ker_iff_isSol {S : Type*} [CommRing S] [Algebra k S] (Z : AffSys k σ)
    (x : σ → S) : ∃ I : Ideal S, I.FG ∧ ∀ (T : Type) [CommRing T] [Algebra k T] (φ : S →ₐ[k] T),
      I ≤ RingHom.ker φ ↔ Z.IsSol fun i ↦ φ (x i) := by
  classical
  refine ⟨Ideal.span ((fun q ↦ aeval x q) '' (Z.eqns : Set (MvPolynomial σ k))),
    Submodule.fg_span (Z.eqns.finite_toSet.image _), fun T _ _ φ ↦ ?_⟩
  have h (q : MvPolynomial σ k) : aeval (fun i ↦ φ (x i)) q = φ (aeval x q) :=
    (DFunLike.congr_fun (comp_aeval x φ) q).symm
  simp only [Ideal.span_le, Set.image_subset_iff, AffSys.IsSol, h]
  rfl

/-! ## Atlases of smooth zero sets -/

/-- A projective zero set whose affine charts satisfy the Jacobian criterion has a finite atlas on
each of them. -/
theorem hasAtlas_affineChart (V : ProjVar k (Fin n))
    (h : ∀ i, IsChartCovered d (affineChart V i)) (i : Fin n) : HasAtlas d (affineChart V i) :=
  (h i).hasAtlas

/-! ## Descent -/

/-- A homomorphism defined through a relation: if the additive relation `R` reaches every `y` and `f`
kills what is related to `0`, then `f` factors through `R`. -/
theorem exists_hom_of_rel {W A B : Type*} [AddCommGroup W] [AddCommGroup A] [AddCommGroup B]
    (f : W →+ B) (R : AddSubgroup (W × A)) (h_ker : ∀ x, (x, 0) ∈ R → f x = 0)
    (h_total : ∀ y, ∃ x, (x, y) ∈ R) : ∃ F : A →+ B, ∀ x y, (x, y) ∈ R → F y = f x := by
  choose g hg using h_total
  have same (x x' : W) (y : A) (h : (x, y) ∈ R) (h' : (x', y) ∈ R) : f x = f x' := by
    rw [← sub_eq_zero, ← map_sub]
    exact h_ker _ (by simpa using R.sub_mem h h')
  refine ⟨AddMonoidHom.mk' (fun y ↦ f (g y)) fun a b ↦ ?_, fun x y h ↦ same _ _ _ (hg y) h⟩
  rw [← map_add]
  exact same _ _ _ (hg (a + b)) (by simpa using R.add_mem (hg a) (hg b))

/-- A vector over a faithfully flat cover whose two pull-backs agree comes from the base. -/
lemma exists_vector_of_tmul_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] (v : σ → B)
    (h : ∀ i, TensorProduct.tmul A (v i) (1 : B) = TensorProduct.tmul A (1 : B) (v i)) :
    ∃ u : σ → A, ∀ i, algebraMap A B (u i) = v i := by
  choose u hu using fun i ↦ mem_range_algebraMap_of_tmul_eq (v i) (h i)
  exact ⟨u, hu⟩

end New.Variety

end
