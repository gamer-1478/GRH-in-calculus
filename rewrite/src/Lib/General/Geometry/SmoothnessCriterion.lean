import Lib.General.Analysis.HolomorphicIntegrals
import Lib.General.Geometry.PointsOfProperSchemes
import Mathlib

/-!
# Smoothness near an arc: constant rank of the Jacobian and the implicit function theorem

Model. `F` is a finite polynomial system over a normal domain `R ⊆ ℂ`; an arc is a solution `a` with
values in a valuation ring `V ⊆ ℂ`; its closed point is `ϑ ∘ a` over a field `k`; the tangent space
there is the kernel of the Jacobian matrix. If that kernel has dimension at most `d` and an analytic
immersion `ξ : ℂᵈ → ℂⁿ` of solutions passes through `a`, then `n - d` equations have an invertible
minor of the Jacobian, the other `d` coordinates of `ξ` are local parameters (inverse function
theorem), and `a` lies in an étale chart of dimension `d`.
-/

noncomputable section

open MvPolynomial Matrix Filter Topology

namespace New.Variety

/-- `ξ` is analytic at `w₀` and its derivative there has zero kernel. -/
def IsImmersiveFamily {d n : ℕ} (ξ : (Fin d → ℂ) → Fin n → ℂ) (w₀ : Fin d → ℂ) : Prop :=
  AnalyticAt ℂ ξ w₀ ∧ Function.Injective (fderiv ℂ ξ w₀)

/-- The Jacobian matrix of the system at `v`: its kernel is the tangent space. -/
def jacobianAt {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {n : ℕ}
    (F : AffSys R (Fin n)) (v : Fin n → K) : Matrix F.eqns (Fin n) K :=
  Matrix.of fun q i ↦ aeval v (pderiv i q.1)

/-- The derivative of a polynomial function is the row of its partial derivatives. -/
lemma hasFDerivAt_aeval {R : Type*} [CommRing R] [Algebra R ℂ] {n : ℕ}
    (q : MvPolynomial (Fin n) R) (x : Fin n → ℂ) :
    HasFDerivAt (fun y : Fin n → ℂ ↦ aeval y q)
      (∑ i, aeval x (pderiv i q) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) i)
      x := by
  classical
  induction q using MvPolynomial.induction_on with
  | C c => simpa using hasFDerivAt_const (algebraMap R ℂ c) x
  | add p q hp hq =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p j hp =>
    have h := hp.mul (hasFDerivAt_apply (𝕜 := ℂ) j x)
    simp only [map_mul, aeval_X]
    refine h.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hs : ∑ i, aeval x (pderiv i (p * X j)) * v i =
        (∑ i, aeval x (pderiv i p) * v i) * x j + aeval x p * v j := by
      have hX : ∑ i, aeval x (pderiv i (X j : MvPolynomial (Fin n) R)) * v i = v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          rw [pderiv_X_of_ne hi.symm, map_zero, zero_mul]
        · simp
      conv_rhs => rw [← hX]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [pderiv_mul, map_add, map_mul, aeval_X]
      ring
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      hs]
    ring

/-- Among vectors spanning at least `m` dimensions, `m` are independent. -/
lemma exists_linearIndependent_comp {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W]
    [Finite ι] (v : ι → W) {m : ℕ} (hm : m ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ f : Fin m → ι, LinearIndependent K (v ∘ f) := by
  obtain ⟨κ, b, hb, hspan, hli⟩ := exists_linearIndependent' K v
  have : Finite κ := Finite.of_injective b hb
  have := Fintype.ofFinite κ
  rw [← hspan, finrank_span_eq_card hli] at hm
  obtain ⟨e⟩ : Nonempty (Fin m ↪ κ) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hm)
  exact ⟨b ∘ e, hli.comp e e.injective⟩

/-- A matrix of rank at least `m` has a nonzero `m × m` minor. -/
lemma exists_minor_ne_zero {K E : Type*} [Field K] [Fintype E] {n m : ℕ}
    (M : Matrix E (Fin n) K) (hm : m ≤ M.rank) :
    ∃ (f : Fin m → E) (g : Fin m → Fin n), (M.submatrix f g).det ≠ 0 := by
  rw [rank_eq_finrank_span_row] at hm
  obtain ⟨f, hf⟩ := exists_linearIndependent_comp M.row hm
  set N : Matrix (Fin m) (Fin n) K := M.submatrix f id with hN
  have hrank : N.rank = m := by
    rw [LinearIndependent.rank_matrix (show LinearIndependent K N.row from hf), Fintype.card_fin]
  have hcol : m ≤ Module.finrank K (Submodule.span K (Set.range N.col)) := by
    rw [← rank_eq_finrank_span_cols, hrank]
  obtain ⟨g, hg⟩ := exists_linearIndependent_comp N.col hcol
  refine ⟨f, g, ?_⟩
  have h : LinearIndependent K (M.submatrix f g).col := hg
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 h)).ne_zero

/-- A polynomial over `R ⊆ ℂ` vanishing on a neighbourhood is zero. -/
lemma eq_zero_of_eventually_aeval_eq_zero {R : Type*} [CommRing R] [Algebra R ℂ]
    (hR : Function.Injective (algebraMap R ℂ)) {d : ℕ} {Q : MvPolynomial (Fin d) R}
    {y₀ : Fin d → ℂ} (h : ∀ᶠ y in 𝓝 y₀, aeval y Q = 0) : Q = 0 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine MvPolynomial.map_injective _ hR ?_
  rw [map_zero]
  refine MvPolynomial.funext_set (fun i ↦ Metric.ball (y₀ i) ε)
    (fun i ↦ infinite_of_mem_nhds (y₀ i) (Metric.ball_mem_nhds _ hε)) fun y hy ↦ ?_
  have hy' : y ∈ Metric.ball y₀ ε := by
    rw [ball_pi y₀ hε]
    exact hy
  rw [map_zero, eval_map, ← aeval_def]
  exact hball y hy'

/-- **Normality step.** Let `n - d` equations be solved with invertible Jacobian along the arc, and
let the remaining coordinates be algebraically independent. Then, after inverting a function that is
a unit on the arc, these equations generate all the others. -/
lemma exists_generates_away {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    {n m d : ℕ} {V : Type} [CommRing V] [IsDomain V] [IsLocalRing V] [Algebra R V]
    (F : AffSys R (Fin n)) (a : Fin n → V) (ha : F.IsSol a)
    (free : Fin d → Fin n) (solved : Fin m → Fin n)
    (split : Function.Bijective (Sum.elim free solved))
    (rows : Fin m → MvPolynomial (Fin n) R) (rows_mem : ∀ r, rows r ∈ F.eqns)
    (hdet : IsUnit (Matrix.of fun r c ↦ aeval a (pderiv (solved c) (rows r))).det)
    (hfree : ∀ Q : MvPolynomial (Fin d) R, aeval (a ∘ free) Q = 0 → Q = 0) :
    ∃ g : MvPolynomial (Fin n) R, IsUnit (aeval a g) ∧
      ∀ q ∈ F.eqns, ∃ N : ℕ, g ^ N * q ∈ Ideal.span (Set.range rows) := by
  sorry -- R[free] normal ⇒ the étale algebra (R[X]/rows)_det is normal; q dies on the arc's component

/-- **Smoothness criterion.** A tangent space of dimension at most `d` at the closed point of an arc,
and a `d`-dimensional analytic immersion of solutions through the arc whose generic points
specialise from it, put the arc in an étale chart of dimension `d`. -/
theorem exists_landsIn_smoothOfRelativeDimension {R k : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field k] [Algebra R ℂ] [Algebra R k]
    (hR : Function.Injective (algebraMap R ℂ)) (V : ValuationSubring ℂ) [Algebra R V]
    [IsScalarTower R V ℂ] (ϑ : V →ₐ[R] k) [IsLocalHom ϑ]
    {n d : ℕ} (F : AffSys R (Fin n)) (a : Fin n → V) (ha : F.IsSol a)
    (ξ : (Fin d → ℂ) → Fin n → ℂ) (w₀ : Fin d → ℂ) (h_imm : IsImmersiveFamily ξ w₀)
    (h_arc : ξ w₀ = fun i ↦ (a i : ℂ)) (h_sol : ∀ w, F.IsSol (ξ w))
    (h_spec : ∀ q : MvPolynomial (Fin n) R, aeval (ξ w₀) q = 0 → ∀ᶠ w in 𝓝 w₀, aeval (ξ w) q = 0)
    (h_tangent : Module.finrank k
      (LinearMap.ker (jacobianAt F fun i ↦ ϑ (a i)).mulVecLin) ≤ d) :
    ∃ c : EtaleChart d F, c.Mem a := by
  classical
  obtain ⟨h_an, h_inj⟩ := h_imm
  set L := fderiv ℂ ξ w₀ with hL
  have hdn : d ≤ n := by
    have := LinearMap.finrank_le_finrank_of_injective (f := (L : (Fin d → ℂ) →ₗ[ℂ] Fin n → ℂ)) h_inj
    simpa using this
  -- rank-nullity: the Jacobian at the closed point has rank at least `n - d`
  have hrank : n - d ≤ (jacobianAt F fun i ↦ ϑ (a i)).rank := by
    have h := LinearMap.finrank_range_add_finrank_ker
      (jacobianAt F fun i ↦ ϑ (a i)).mulVecLin
    rw [Module.finrank_fin_fun] at h
    change _ ≤ Module.finrank k (LinearMap.range (jacobianAt F fun i ↦ ϑ (a i)).mulVecLin)
    omega
  obtain ⟨f, solved, hminor⟩ := exists_minor_ne_zero _ hrank
  have hsolved : Function.Injective solved := by
    intro x y hxy
    by_contra hne
    exact hminor (det_zero_of_column_eq hne fun r ↦ by simp [hxy])
  set C : Finset (Fin n) := (Finset.univ.image solved)ᶜ with hC
  have hcard : C.card = d := by
    rw [hC, Finset.card_compl, Finset.card_image_of_injective _ hsolved, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega
  set free : Fin d → Fin n := ⇑(C.orderEmbOfFin hcard) with hfreeDef
  have split : Function.Bijective (Sum.elim free solved) := by
    have inj : Function.Injective (Sum.elim free solved) := by
      refine (C.orderEmbOfFin hcard).injective.sumElim hsolved fun x y h ↦ ?_
      have hx : (C.orderEmbOfFin hcard) x ∈ C := C.orderEmbOfFin_mem hcard x
      rw [h, hC, Finset.mem_compl] at hx
      exact hx (Finset.mem_image_of_mem _ (Finset.mem_univ y))
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨inj, ?_⟩
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  set rows : Fin (n - d) → MvPolynomial (Fin n) R := fun r ↦ (f r).1 with hrows
  -- the minor is a unit on the arc
  set Jm : Matrix (Fin (n - d)) (Fin (n - d)) V :=
    Matrix.of fun r c ↦ aeval a (pderiv (solved c) (rows r)) with hJm
  have hdet : IsUnit Jm.det := by
    refine isUnit_of_map_unit ϑ _ (isUnit_iff_ne_zero.2 ?_)
    rw [AlgHom.map_det]
    have : ϑ.mapMatrix Jm = (jacobianAt F fun i ↦ ϑ (a i)).submatrix f solved := by
      ext r c
      exact (DFunLike.congr_fun (comp_aeval a ϑ) (pderiv (solved c) (rows r)))
    rwa [this]
  have coe_ev (p : MvPolynomial (Fin n) R) : ((aeval a p : V) : ℂ) = aeval (ξ w₀) p := by
    rw [h_arc]
    exact DFunLike.congr_fun (comp_aeval a (IsScalarTower.toAlgHom R V ℂ)) p
  -- the free coordinates of the family have injective derivative
  set t : (Fin d → ℂ) → Fin d → ℂ := fun w i ↦ ξ w (free i) with ht
  set P : (Fin n → ℂ) →L[ℂ] Fin d → ℂ :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (free i) with hP
  have ht_strict : HasStrictFDerivAt t (P.comp L) w₀ :=
    P.hasStrictFDerivAt.comp w₀ h_an.hasStrictFDerivAt
  have ht_inj : Function.Injective (P.comp L) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ h_inj ?_
    rw [map_zero]
    have hfree0 (i : Fin d) : L v (free i) = 0 := congrFun hv i
    have hrow (r : Fin (n - d)) : ∑ i, aeval (ξ w₀) (pderiv i (rows r)) * L v i = 0 := by
      have h1 := (hasFDerivAt_aeval (rows r) (ξ w₀)).comp w₀ h_an.differentiableAt.hasFDerivAt
      have h2 : ((fun y : Fin n → ℂ ↦ aeval y (rows r)) ∘ ξ) = fun _ ↦ 0 :=
        funext fun w ↦ h_sol w _ (f r).2
      rw [h2] at h1
      have h3 := DFunLike.congr_fun (h1.unique (hasFDerivAt_const (0 : ℂ) w₀)) v
      simpa using h3
    have hM : (Matrix.of fun r c ↦ aeval (ξ w₀) (pderiv (solved c) (rows r))).det ≠ 0 := by
      have hmap : (Matrix.of fun r c ↦ aeval (ξ w₀) (pderiv (solved c) (rows r))) =
          V.subtype.mapMatrix Jm := by
        ext r c
        exact (coe_ev _).symm
      rw [hmap, ← RingHom.map_det]
      exact fun h ↦ hdet.ne_zero (Subtype.ext h)
    have hs : (fun c ↦ L v (solved c)) = 0 := by
      refine eq_zero_of_mulVec_eq_zero hM (funext fun r ↦ ?_)
      have h := hrow r
      rw [← Equiv.sum_comp (Equiv.ofBijective _ split), Fintype.sum_sum_type] at h
      simp only [Equiv.ofBijective_apply, Sum.elim_inl, Sum.elim_inr, hfree0, mul_zero,
        Finset.sum_const_zero, zero_add] at h
      exact h
    funext i
    obtain ⟨x, rfl⟩ := split.2 i
    rcases x with x | x
    · exact hfree0 x
    · exact congrFun hs x
  -- inverse function theorem: the free coordinates fill a neighbourhood
  have ht_open : Filter.map t (𝓝 w₀) = 𝓝 (t w₀) := by
    refine ht_strict.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 ?_)
    exact LinearMap.injective_iff_surjective.1
      (show Function.Injective ((P.comp L : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) :
        (Fin d → ℂ) →ₗ[ℂ] Fin d → ℂ) from ht_inj)
  -- so the free coordinates are algebraically independent on the arc
  have hfree (Q : MvPolynomial (Fin d) R) (hQ : aeval (a ∘ free) Q = 0) : Q = 0 := by
    have h0 : aeval (ξ w₀) (rename free Q) = 0 := by
      rw [← coe_ev, aeval_rename, hQ]
      rfl
    refine eq_zero_of_eventually_aeval_eq_zero hR (y₀ := t w₀) ?_
    rw [← ht_open, eventually_map]
    filter_upwards [h_spec _ h0] with w hw
    rwa [aeval_rename] at hw
  obtain ⟨g, hg, hgen⟩ := exists_generates_away F a ha free solved split rows (fun r ↦ (f r).2)
    hdet hfree
  let c : EtaleChart d F :=
    { m := n - d
      free := free
      solved := solved
      split := split
      rows := rows
      rows_mem := fun r ↦ (f r).2
      mult := g
      generates := hgen }
  refine ⟨c, ha, ?_⟩
  have hjac : aeval a c.jacobian.det = Jm.det := by
    rw [AlgHom.map_det]
    rfl
  change IsUnit (aeval a (g * c.jacobian.det))
  rw [map_mul, hjac]
  exact hg.mul hdet

/-- The same criterion in a standard affine chart `Xᵢ = 1` of a projective zero set: the arc lands in
`D(Xᵢ)` and in an étale chart there. -/
theorem exists_etaleChart_of_projVar {R k : Type} [CommRing R] [IsDomain R]
    [IsIntegrallyClosed R] [Field k] [Algebra R ℂ] [Algebra R k]
    (hR : Function.Injective (algebraMap R ℂ)) (V : ValuationSubring ℂ) [Algebra R V]
    [IsScalarTower R V ℂ] (ϑ : V →ₐ[R] k) [IsLocalHom ϑ]
    {n d : ℕ} (X : ProjVar R (Fin n)) (i : Fin n) (a : Fin n → V)
    (ha : (affineChart X i).IsSol a)
    (ξ : (Fin d → ℂ) → Fin n → ℂ) (w₀ : Fin d → ℂ) (h_imm : IsImmersiveFamily ξ w₀)
    (h_arc : ξ w₀ = fun j ↦ (a j : ℂ)) (h_sol : ∀ w, (affineChart X i).IsSol (ξ w))
    (h_spec : ∀ q : MvPolynomial (Fin n) R, aeval (ξ w₀) q = 0 → ∀ᶠ w in 𝓝 w₀, aeval (ξ w) q = 0)
    (h_tangent : Module.finrank k
      (LinearMap.ker (jacobianAt (affineChart X i) fun j ↦ ϑ (a j)).mulVecLin) ≤ d) :
    ∃ c : EtaleChart d (affineChart X i), c.Mem a :=
  exists_landsIn_smoothOfRelativeDimension hR V ϑ _ a ha ξ w₀ h_imm h_arc h_sol h_spec h_tangent

end New.Variety

end
