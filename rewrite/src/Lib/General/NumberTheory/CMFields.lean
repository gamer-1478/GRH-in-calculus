import Lib.Adelic.Adeles.IdeleModulus

/-!
# Criteria for CM fields, checked on generators

Model. "CM" means: totally complex, and complex conjugation of the vector of embeddings is induced
by an operation on the field itself. A field with such a conjugation is quadratic over its real part
because every `x` solves the real quadratic equation `t² − (x + x̄) t + x x̄ = 0`. The set of `x`
with a conjugate is closed under `+` and `·`, so it suffices to find conjugates of generators.
Finite adeles of `E[X]/(P)` are coordinate vectors on the powers of the root.
-/

/-! ## A CM criterion via a conjugation on the field -/

section CMCriterion

open NumberField InfinitePlace Module Polynomial IntermediateField

/-- If `L` contains a totally complex field and every `x ∈ L` has a `y ∈ L` with `φ y = conj (φ x)`
in all embeddings `φ`, then `L` is a CM field. -/
lemma New.isCMField_of_forall_exists_conj (E : Type*) {L : Type*} [Field E] [IsTotallyComplex E]
    [Field L] [Algebra E L] [NumberField L]
    (h_conj : ∀ x : L, ∃ y : L, ∀ φ : L →+* ℂ, φ y = star (φ x)) :
    IsCMField L := by
  have : IsTotallyComplex L := isTotallyComplex_of_algebra E L
  set K : Subfield L := maximalRealSubfield L with hK
  have h_quad (x : L) : ∃ s t : K, x ^ 2 - (s : L) * x + (t : L) = 0 := by
    obtain ⟨y, hy⟩ := h_conj x
    have hy' (φ : L →+* ℂ) : (starRingEnd ℂ) (φ y) = φ x := by
      rw [hy φ, starRingEnd_apply, star_star]
    have hs : x + y ∈ K := fun φ ↦ by
      change (starRingEnd ℂ) (φ (x + y)) = φ (x + y)
      rw [map_add, map_add, hy' φ, hy φ, starRingEnd_apply, add_comm]
    have ht : x * y ∈ K := fun φ ↦ by
      change (starRingEnd ℂ) (φ (x * y)) = φ (x * y)
      rw [map_mul, map_mul, hy' φ, hy φ, starRingEnd_apply, mul_comm]
    exact ⟨⟨_, hs⟩, ⟨_, ht⟩, by
      change x ^ 2 - (x + y) * x + x * y = 0
      ring⟩
  have h_le : finrank K L ≤ 2 := by
    obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
    obtain ⟨s, t, h⟩ := h_quad α
    have h_monic : (X ^ 2 - C s * X + C t : K[X]).Monic := by monicity!
    have h_root : aeval α (X ^ 2 - C s * X + C t : K[X]) = 0 := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      exact h
    have h_deg := natDegree_le_natDegree (minpoly.min K α h_monic h_root)
    have h_two : (X ^ 2 - C s * X + C t : K[X]).natDegree = 2 := by compute_degree!
    have h_rank : finrank K L = (minpoly K α).natDegree := by
      rw [← adjoin.finrank (.of_finite K α), hα, finrank_top']
    omega
  have h_ne : finrank K L ≠ 1 := fun h_one ↦ by
    obtain ⟨φ⟩ : Nonempty (L →+* ℂ) := inferInstance
    refine IsTotallyComplex.complexEmbedding_not_isReal φ (RingHom.ext fun x ↦ ?_)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : L) one_ne_zero).1 h_one x
    have hx : x ∈ K := by
      rw [← hc, show c • (1 : L) = (c : L) from mul_one _]
      exact c.2
    exact hx φ
  have h_pos : 0 < finrank K L := finrank_pos
  exact { is_quadratic := ⟨show finrank K L = 2 by omega⟩ }

end CMCriterion

/-! ## CM fields obtained by adjoining a root, and their finite adeles -/

section CMAdjoinRoot

open NumberField Polynomial AdjoinRoot Algebra ComplexConjugate Finset

namespace New

variable {E : Type*} [Field E] [NumberField E] {P : E[X]} [Fact (Irreducible P)]

/-- Adjoining a root of an irreducible polynomial to a number field gives a number field. -/
instance : NumberField (AdjoinRoot P) :=
  have : Module.Finite E (AdjoinRoot P) := (powerBasis (Fact.out : Irreducible P).ne_zero).finite
  of_module_finite E (AdjoinRoot P)

omit [NumberField E] in
/-- If all complex roots of `P` satisfy `r r̄ = ν`, so does the root in every embedding. -/
lemma adjoinRoot_embedding_root_mul_star {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ))
    (φ : AdjoinRoot P →+* ℂ) : φ (root P) * star (φ (root P)) = ν := by
  refine hν (φ.comp (of P)) _ ((mem_roots_map (Fact.out : Irreducible P).ne_zero).2 ?_)
  rw [← hom_eval₂, eval₂_root, map_zero]

/-- If all complex roots of `P` over the CM field `E` have the same rational square absolute value
`ν`, then `E[X]/(P)` is a CM field: conjugates of the generators are `ā` and `ν / root`. -/
lemma isCMField_adjoinRoot_of_forall_root_mul_star_eq [IsCMField E] {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    IsCMField (AdjoinRoot P) := by
  refine isCMField_of_forall_exists_conj E fun x ↦ ?_
  have h_of (a : E) : ∃ y : AdjoinRoot P, ∀ φ : AdjoinRoot P →+* ℂ, φ y = star (φ (of P a)) :=
    ⟨of P (conj a), fun φ ↦ map_star_complex (φ.comp (of P)) a⟩
  have h_root : ∃ y : AdjoinRoot P, ∀ φ : AdjoinRoot P →+* ℂ, φ y = star (φ (root P)) := by
    refine ⟨ν / root P, fun φ ↦ ?_⟩
    have h := adjoinRoot_embedding_root_mul_star hν φ
    rw [map_div₀, map_ratCast]
    rcases eq_or_ne (φ (root P)) 0 with h0 | h0
    · rw [h0, div_zero, star_zero]
    · rw [← h, mul_div_cancel_left₀ _ h0]
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
  induction q using Polynomial.induction_on with
  | C a => exact h_of a
  | add p r hp hr =>
    obtain ⟨y, hy⟩ := hp
    obtain ⟨z, hz⟩ := hr
    exact ⟨y + z, fun φ ↦ by rw [map_add, map_add, map_add, star_add, hy, hz]⟩
  | monomial n a ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨z, hz⟩ := h_root
    refine ⟨y * z, fun φ ↦ ?_⟩
    have h_succ : AdjoinRoot.mk P (C a * X ^ (n + 1)) =
        AdjoinRoot.mk P (C a * X ^ n) * root P := by
      rw [pow_succ, ← mul_assoc, map_mul, mk_X]
    rw [h_succ, map_mul, map_mul, star_mul', hy, hz]

/-- The root of `P` in the CM field `E[X]/(P)` times its conjugate is `ν`: an identity of
embedding vectors. -/
lemma adjoinRoot_root_mul_star [IsCMField (AdjoinRoot P)] {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    root P * star (root P) = ν := by
  obtain ⟨φ⟩ : Nonempty (AdjoinRoot P →+* ℂ) := inferInstance
  refine φ.injective ?_
  rw [map_mul, map_ratCast,
    show φ (star (root P)) = star (φ (root P)) from IsCMField.complexEmbedding_complexConj φ _]
  exact adjoinRoot_embedding_root_mul_star hν φ

/-- Evaluation at the root agrees in the field and in its finite adeles. -/
lemma aeval_root_finAdele_map (q : E[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) (q.map (algebraMap E (𝔸f E))) =
      (AdjoinRoot.mk P q : 𝔸f (AdjoinRoot P)) := by
  rw [aeval_map_algebraMap, ← aeval_eq, aeval_algebraMap_apply]

/-- The powers of the root are a basis of the finite adeles of `E[X]/(P)` over those of `E`. -/
noncomputable def adjoinRootAdelePowerBasis (hP : P.Monic) :
    PowerBasis (𝔸f E) (𝔸f (AdjoinRoot P)) where
  gen := (root P : 𝔸f (AdjoinRoot P))
  dim := (powerBasis' hP).dim
  basis := adeleBasis (powerBasis' hP).basis
  basis_eq_pow := by simp [adeleBasis]

/-- Every finite adele of `E[X]/(P)` is a polynomial in the root: read off its coordinates. -/
lemma aeval_root_finAdele_surjective (hP : P.Monic) :
    Function.Surjective (aeval (R := 𝔸f E) (root P : 𝔸f (AdjoinRoot P))) := by
  intro z
  set B := adjoinRootAdelePowerBasis hP
  refine ⟨∑ i, C (B.basis.repr z i) * X ^ (i : ℕ), ?_⟩
  conv_rhs => rw [← B.basis.sum_repr z]
  rw [map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, aeval_C, aeval_X_pow, Algebra.smul_def, B.basis_eq_pow]
  rfl

/-- A polynomial over `𝔸f E` vanishes at the root exactly when `P` divides it: divide with
remainder and use linear independence of the powers. -/
lemma aeval_root_finAdele_eq_zero_iff (hP : P.Monic) (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q := by
  set B := adjoinRootAdelePowerBasis hP with hB
  set Q := P.map (algebraMap E (𝔸f E)) with hQ
  have hQ_monic : Q.Monic := hP.map _
  have hQ_root : aeval (root P : 𝔸f (AdjoinRoot P)) Q = 0 := by
    rw [hQ, aeval_root_finAdele_map, mk_self, map_zero]
  have h_red : aeval (root P : 𝔸f (AdjoinRoot P)) (q %ₘ Q) =
      aeval (root P : 𝔸f (AdjoinRoot P)) q := by
    conv_rhs => rw [← modByMonic_add_div q Q]
    rw [map_add, map_mul, hQ_root, zero_mul, add_zero]
  rw [← modByMonic_eq_zero_iff_dvd hQ_monic]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h_red, h, map_zero]⟩
  rcases subsingleton_or_nontrivial (𝔸f E) with _ | _
  · exact Subsingleton.elim _ _
  have h_deg : (q %ₘ Q).degree < (B.dim : ℕ) := by
    refine (degree_modByMonic_lt q hQ_monic).trans_eq ?_
    rw [degree_eq_natDegree hQ_monic.ne_zero, hQ, hP.natDegree_map]
    exact congrArg _ (powerBasis'_dim hP).symm
  have h_sum : ∑ i : Fin B.dim, (q %ₘ Q).coeff i • B.basis i = 0 := by
    have h_eval : aeval B.gen (q %ₘ Q) = 0 := h_red.trans h
    have h_nat : (q %ₘ Q).natDegree < B.dim ∨ q %ₘ Q = 0 := by
      rcases eq_or_ne (q %ₘ Q) 0 with h0 | h0
      · exact .inr h0
      · exact .inl ((natDegree_lt_iff_degree_lt h0).2 h_deg)
    rcases h_nat with h_lt | h0
    · rw [aeval_eq_sum_range' h_lt, ← Fin.sum_univ_eq_sum_range] at h_eval
      simpa only [B.basis_eq_pow] using h_eval
    · simp [h0]
  have h_coeff := Fintype.linearIndependent_iff.1 B.basis.linearIndependent _ h_sum
  ext n
  rw [coeff_zero]
  by_cases hn : n < B.dim
  · exact h_coeff ⟨n, hn⟩
  · exact coeff_eq_zero_of_degree_lt (h_deg.trans_le (by exact_mod_cast not_lt.1 hn))

variable [IsCMField E]

/-- If `c` represents the conjugate of the root, conjugating coefficients and substituting `c`
conjugates the value: two ring maps that agree on constants and on `X`. -/
lemma aeval_root_finAdele_map_conj_comp [IsCMField (AdjoinRoot P)] {c : E[X]}
    (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    aeval (root P : 𝔸f (AdjoinRoot P)) ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) =
      star (aeval (root P : 𝔸f (AdjoinRoot P)) q) := by
  set c' := c.map (algebraMap E (𝔸f E))
  let lhs : (𝔸f E)[X] →+* 𝔸f (AdjoinRoot P) :=
    (aeval (root P : 𝔸f (AdjoinRoot P))).toRingHom.comp
      ((compRingHom c').comp (mapRingHom (starRingEnd (𝔸f E))))
  let rhs : (𝔸f E)[X] →+* 𝔸f (AdjoinRoot P) :=
    (starRingEnd _).comp (aeval (root P : 𝔸f (AdjoinRoot P))).toRingHom
  have h : lhs = rhs := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · have h_incl : algebraMap (𝔸f E) (𝔸f (AdjoinRoot P)) = adeleMap (of P) :=
        algebraMap_eq_finAdeleIncl
      simp [lhs, rhs, h_incl, ← adeleMap_star, starRingEnd_apply]
    · have h_star : aeval (root P : 𝔸f (AdjoinRoot P)) c' =
          star (root P : 𝔸f (AdjoinRoot P)) := by
        rw [aeval_root_finAdele_map, hc, star_algebraMap_finAdele]
      simp [lhs, rhs, h_star, starRingEnd_apply]
  exact DFunLike.congr_fun h q

/-- A map from polynomials over `𝔸f E` presents `𝔸f L` as `(𝔸f E)[X]/(P)`, compatibly with
`E[X] → L` and with complex conjugation. -/
structure IsFinAdelePresentation (P : E[X]) [Fact (Irreducible P)] [IsCMField (AdjoinRoot P)]
    (ε : (𝔸f E)[X] →ₐ[𝔸f E] 𝔸f (AdjoinRoot P)) : Prop where
  /-- Every finite adele of `L` is a value of `ε`. -/
  surjective : Function.Surjective ε
  /-- The kernel of `ε` consists of the multiples of `P`. -/
  eq_zero_iff (q : (𝔸f E)[X]) : ε q = 0 ↔ P.map (algebraMap E (𝔸f E)) ∣ q
  /-- On polynomials over `E`, the map `ε` agrees with `E[X] → L`. -/
  apply_map (q : E[X]) : ε (q.map (algebraMap E (𝔸f E))) = AdjoinRoot.mk P q
  /-- Compatibility with conjugation. -/
  apply_map_conj_comp {c : E[X]} (hc : AdjoinRoot.mk P c = star (root P)) (q : (𝔸f E)[X]) :
    ε ((q.map conj).comp (c.map (algebraMap E (𝔸f E)))) = star (ε q)

/-- The CM property, the norm of the root and the adelic presentation in one statement. -/
lemma adjoinRoot_cm_presentation (hP : P.Monic) {ν : ℚ}
    (hν : ∀ σ : E →+* ℂ, ∀ r ∈ (P.map σ).roots, r * star r = (ν : ℂ)) :
    ∃ _ : IsCMField (AdjoinRoot P),
      root P * star (root P) = ν ∧
      IsFinAdelePresentation P (aeval (root P : 𝔸f (AdjoinRoot P))) := by
  have : IsCMField (AdjoinRoot P) := isCMField_adjoinRoot_of_forall_root_mul_star_eq hν
  exact ⟨this, adjoinRoot_root_mul_star hν,
    ⟨aeval_root_finAdele_surjective hP, aeval_root_finAdele_eq_zero_iff hP,
      aeval_root_finAdele_map, aeval_root_finAdele_map_conj_comp⟩⟩

end New

end CMAdjoinRoot
