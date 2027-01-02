import Lib.GLn.SchurModule.MinorBasis
import Lib.General.Groups.CongruenceSubgroups

/-!
# The standard basis of semi-invariants and Schur matrices

`b_i = New.nablaBasis` are products of minors, a basis of the semi-invariants `New.nablaFamily`.
The Schur matrix `New.schur κ z` is the matrix of the linear map `f ↦ f(z y)` in these bases, so
multiplicativity is composition of substitutions, the diagonal case is a list of eigenvalues, and
Weyl's character formula is a trace. Integral coordinates come from an integer left inverse of the
coefficient matrix (independence modulo every prime). `New.weylRep` twists by determinants.
-/

namespace New

open MvPolynomial Finset Matrix «GL» Submodule Equiv Fintype Function Sigma

variable {Φ : Type}
  {R S F : Type _} [CommRing R] [CommRing S] [Fintype Φ]
  {n n' : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] {κ : Φ → ℕ → ℕ}
  (e : Φ → ℕ) (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) (x : ∀ τ : Φ, n τ → R)

/-! ### The standard basis -/

omit [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- A product of minor products, one filling for each colour `τ`, is a semi-invariant of weight
`diagramWeight M κ`: weights of minors add. -/
lemma prod_tableauPoly_mem_nabla [DecidableEq Φ]
    {M : Φ → ℕ} {T : ∀ τ : Φ, Tableau (n' τ) (M τ) (κ τ)} :
    ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (T τ) ∈ nabla R Sigma.fst (diagramWeight M κ) := by
  have h_weight : diagramWeight M κ =
      ∑ τ : Φ, ∑ h : Fin (M τ), ∑ _j : Fin (κ τ h), ∑ i ∈ range h, Finsupp.single (τ, i) 1 := by
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← Fin.sum_univ_eq_sum_range fun h ↦ κ τ h • ∑ i ∈ range h, Finsupp.single (τ, i) 1]
    exact sum_congr rfl fun h _ ↦ by rw [sum_const, card_univ, Fintype.card_fin]
  rw [h_weight]
  exact SetLike.prod_mem_graded _ _ _ fun τ _ ↦ SetLike.prod_mem_graded _ _ _ fun h _ ↦
    SetLike.prod_mem_graded _ _ _ fun j _ ↦ minor_mem_nabla fun _ ↦ rfl

/-- Some finite set of fillings is a standard set. -/
lemma exists_isTableauBasis {ι : Type} [Fintype ι] {M : ℕ} {k : ℕ → ℕ} :
    ∃ s : Finset (Tableau ι M k), IsTableauBasis s := by
  classical
  -- one colour, `k h` columns of each height `h`
  obtain ⟨α, hα, I, hI⟩ := exists_isStdMinorFamily (J := Σ _ : Unit, Σ h : Fin M, Fin (k h))
    (m := ι) (fun _ ↦ ()) (fun j ↦ j.1) (fun j ↦ j.2.1)
  let U (a : α) : Tableau ι M k := fun h j s ↦ (I a ⟨(), h, j⟩ s).1
  have h_cols (R : Type) [CommRing R] (C' : ColouredTableau (J := Σ _ : Unit, Σ h : Fin M, Fin (k h))
      (fun _ : ι ↦ ()) (fun j ↦ j.1) (fun j ↦ j.2.1)) :
      minorProduct R C' = tableauPoly R id fun h j s ↦ (C' ⟨(), h, j⟩ s).1 := by
    rw [minorProduct, Fintype.prod_sigma, Fintype.prod_unique, Fintype.prod_sigma]
    rfl
  have h_fun (R : Type) [CommRing R] :
      (fun a ↦ tableauPoly R id (U a)) = fun a ↦ minorProduct R (I a) :=
    funext fun a ↦ (h_cols R (I a)).symm
  have h_indep (R : Type) [CommRing R] : LinearIndependent R fun a ↦ tableauPoly R id (U a) := by
    rw [h_fun R]
    exact hI.linearIndependent R
  have h_inj : Injective U := fun a b h ↦ (h_indep ℤ).injective (by rw [h])
  have h_image (R : Type) [CommRing R] :
      tableauPoly R id '' ((univ.image U : Finset (Tableau ι M k)) : Set (Tableau ι M k)) =
        Set.range fun a ↦ minorProduct R (I a) := by
    rw [coe_image, coe_univ, Set.image_univ, ← Set.range_comp, ← h_fun R]
    rfl
  refine ⟨univ.image U,
    .of_linearIndepOn_of_mem_span_of_character (fun R _ ↦ ?_) (fun R _ T ↦ ?_) fun N f z ↦ ?_⟩
  · rw [coe_image, coe_univ, Set.image_univ]
    exact (linearIndepOn_range_iff h_inj _).mpr (h_indep R)
  · rw [h_image R]
    let C' : ColouredTableau (J := Σ _ : Unit, Σ h : Fin M, Fin (k h))
        (fun _ : ι ↦ ()) (fun j ↦ j.1) (fun j ↦ j.2.1) := fun j s ↦ ⟨T j.2.1 j.2.2 s, rfl⟩
    have h_T : tableauPoly R id T = minorProduct R C' := (h_cols R C').symm
    rw [h_T]
    exact hI.nabla_le_span R (minorProduct_mem_nabla C')
  · have h_weight : (fun i : ℕ ↦ ∑ h ∈ Ioo i M, k h) =
        fun i : ℕ ↦ columnWeight (fun j : Σ _ : Unit, Σ h : Fin M, Fin (k h) ↦ j.1)
          (fun j ↦ (j.2.1 : ℕ)) ((), i) := by
      funext i
      rw [← diagramWeight_eq_columnWeight (fun _ : Unit ↦ M) (fun _ ↦ k), diagramWeight_apply]
    have h_entries (a : α) : ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, z (U a h j s) =
        ∏ j : Σ _ : Unit, Σ h : Fin M, Fin (k h), ∏ s : Fin j.2.1, z (I a j s).1 := by
      rw [Fintype.prod_sigma, Fintype.prod_unique (ι := Unit), Fintype.prod_sigma]
    rw [sum_image fun a _ b _ h ↦ h_inj h, sum_congr rfl fun a _ ↦ h_entries a, h_weight]
    exact hI.character () N f z

/-- The set of fillings chosen by `Classical.epsilon` is a standard set. -/
lemma isTableauBasis_epsilon {ι : Type} [Fintype ι] {M : ℕ} {k : ℕ → ℕ} :
    IsTableauBasis (Classical.epsilon IsTableauBasis : Finset (Tableau ι M k)) :=
  Classical.epsilon_spec exists_isTableauBasis

/-- The minor products of the chosen fillings are linearly independent over every ring. -/
lemma linearIndependent_basisTableau {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {k : ℕ → ℕ}
    (R : Type) [CommRing R] :
    LinearIndependent R fun T : BasisTableau ι M k ↦ tableauPoly R id T.val :=
  (isTableauBasis_epsilon (ι := ι) (M := M) (k := k)).linearIndepOn R

/-- The minor product of any filling is a linear combination of those of the standard fillings. -/
lemma exists_sum_basisTableau_smul_eq {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {k : ℕ → ℕ}
    (R : Type) [CommRing R] (T : Tableau ι M k) :
    ∃ c : BasisTableau ι M k → R,
      ∑ U : BasisTableau ι M k, c U • tableauPoly R id U.val = tableauPoly R id T :=
  (mem_span_image_finset_iff_exists_fun R).mp (isTableauBasis_epsilon.mem_span R T)

/-- The character formula for the standard fillings. -/
lemma sum_basisTableau_mul_alternant {ι : Type} [Fintype ι] [DecidableEq ι] {M : ℕ} {k : ℕ → ℕ}
    {a : ℕ} (e : Fin a ≃ ι) (x : ι → ℂ) :
    (∑ T : BasisTableau ι M k, ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, x (T.val h j s)) *
        alternant (x ∘ e) 0 =
      alternant (x ∘ e) fun i : ℕ ↦ ∑ h ∈ Finset.Ioo i M, k h := by
  rw [← isTableauBasis_epsilon.weyl_character_formula a e x]
  congr 1
  exact sum_coe_sort (Classical.epsilon IsTableauBasis : Finset (Tableau ι M k))
    fun T ↦ ∏ h : Fin M, ∏ j : Fin (k h), ∏ s : Fin h, x (T h j s)

/-- A Kronecker product of matrices with independent columns has independent columns. -/
private lemma eq_zero_of_sum_mul_prod_eq_zero {Φ R : Type*} [CommRing R] [Fintype Φ]
    [DecidableEq Φ] {ι κ : Φ → Type*} [∀ τ, Fintype (ι τ)] [∀ τ, DecidableEq (ι τ)]
    (A : ∀ τ, ι τ → κ τ → R)
    (hA : ∀ τ (g : ι τ → R), (∀ d, ∑ j, g j * A τ j d = 0) → ∀ j, g j = 0)
    (c : (∀ τ, ι τ) → R) (hc : ∀ d : ∀ τ, κ τ, ∑ i, c i * ∏ τ, A τ (i τ) (d τ) = 0)
    (i₀ : ∀ τ, ι τ) : c i₀ = 0 := by
  -- remove one factor at a time, keeping the indices of the removed factors fixed
  have key : ∀ s : Finset Φ, (∀ (i₁ : ∀ τ, ι τ) (d : ∀ τ, κ τ),
      ∑ i with ∀ τ ∉ s, i τ = i₁ τ, c i * ∏ τ ∈ s, A τ (i τ) (d τ) = 0) → ∀ i, c i = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro h i
      rcases isEmpty_or_nonempty (∀ τ, κ τ) with hκ | ⟨⟨d⟩⟩
      · -- a factor with no rows and independent columns forces the zero ring
        obtain ⟨τ, hτ⟩ := isEmpty_pi.mp hκ
        have h1 : (1 : R) = 0 := hA τ (fun _ ↦ 1) (fun d ↦ isEmptyElim d) (i τ)
        have : Subsingleton R := subsingleton_of_zero_eq_one h1.symm
        exact Subsingleton.elim _ _
      · have h_one : univ.filter (fun j : ∀ τ, ι τ ↦ ∀ τ, j τ = i τ) = {i} := by
          ext j
          simp [funext_iff]
        simpa [h_one] using h i d
    | insert a s ha ih =>
      intro h
      refine ih fun i₁ d ↦ ?_
      let v (j : ι a) : R :=
        ∑ i with ∀ τ ∉ s, i τ = update i₁ a j τ, c i * ∏ τ ∈ s, A τ (i τ) (d τ)
      have h_v : ∀ j, v j = 0 := by
        refine hA a v fun d' ↦ ?_
        rw [← h i₁ (update d a d'),
          ← Finset.sum_fiberwise (univ.filter fun i : ∀ τ, ι τ ↦ ∀ τ ∉ insert a s, i τ = i₁ τ)
            (fun i ↦ i a)]
        refine sum_congr rfl fun j _ ↦ ?_
        have h_set : (univ.filter fun i : ∀ τ, ι τ ↦ ∀ τ ∉ insert a s, i τ = i₁ τ).filter
            (fun i ↦ i a = j) = univ.filter fun i ↦ ∀ τ ∉ s, i τ = update i₁ a j τ := by
          ext i
          simp only [mem_filter, mem_univ, true_and, mem_insert, not_or]
          constructor
          · rintro ⟨h1, h2⟩ τ hτ
            by_cases hτa : τ = a
            · subst hτa
              rw [update_self, h2]
            · rw [update_of_ne hτa, h1 τ ⟨hτa, hτ⟩]
          · intro h1
            refine ⟨fun τ hτ ↦ ?_, ?_⟩
            · rw [h1 τ hτ.2, update_of_ne hτ.1]
            · rw [h1 a ha, update_self]
        rw [h_set, sum_mul]
        refine sum_congr rfl fun i hi ↦ ?_
        have h_ia : i a = j := by
          rw [(mem_filter.mp hi).2 a ha, update_self]
        have h_rest : ∏ τ ∈ s, A τ (i τ) (update d a d' τ) = ∏ τ ∈ s, A τ (i τ) (d τ) :=
          prod_congr rfl fun τ hτ ↦ by rw [update_of_ne (ne_of_mem_of_not_mem hτ ha)]
        rw [prod_insert ha, update_self, h_rest, h_ia]
        ring
      have h_self := h_v (i₁ a)
      simpa only [v, update_eq_self] using h_self
  refine key univ (fun i₁ d ↦ ?_) i₀
  have h_all : (univ.filter fun i : ∀ τ, ι τ ↦ ∀ τ ∉ (univ : Finset Φ), i τ = i₁ τ) = univ :=
    filter_true_of_mem fun i _ τ hτ ↦ absurd (mem_univ τ) hτ
  rw [h_all]
  exact hc d

/-- Coefficients of a product of polynomials in disjoint sets of variables. -/
private lemma coeff_prod_rename {Φ β R : Type*} [CommRing R] [Fintype Φ] {σ : Φ → Type*}
    (ι : ∀ τ, σ τ → β) (hι : ∀ τ, Injective (ι τ))
    (h_disj : ∀ τ τ' s s', ι τ s = ι τ' s' → τ = τ')
    (f : ∀ τ, MvPolynomial (σ τ) R) (d : ∀ τ, σ τ →₀ ℕ) :
    (∏ τ, rename (ι τ) (f τ)).coeff (∑ τ, (d τ).mapDomain (ι τ)) = ∏ τ, (f τ).coeff (d τ) := by
  classical
  have h_at (g : ∀ τ, σ τ →₀ ℕ) (τ : Φ) (s : σ τ) :
      (∑ τ', (g τ').mapDomain (ι τ')) (ι τ s) = g τ s := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single τ]
    · exact Finsupp.mapDomain_apply_of_injective (hι τ) _ _
    · intro τ' _ hτ'
      refine Finsupp.mapDomain_notin_range _ _ fun ⟨s', hs'⟩ ↦ hτ' ?_
      exact h_disj _ _ _ _ hs'
    · exact fun h ↦ absurd (mem_univ τ) h
  have h_eq (g : ∀ τ, σ τ →₀ ℕ) :
      (∑ τ, (g τ).mapDomain (ι τ)) = ∑ τ, (d τ).mapDomain (ι τ) ↔ g = d := by
    refine ⟨fun h ↦ funext fun τ ↦ Finsupp.ext fun s ↦ ?_, fun h ↦ by rw [h]⟩
    rw [← h_at g τ s, h, h_at d τ s]
  have h_ren (τ : Φ) : rename (ι τ) (f τ) =
      ∑ m ∈ (f τ).support, monomial (m.mapDomain (ι τ)) ((f τ).coeff m) := by
    conv_lhs => rw [(f τ).as_sum]
    rw [map_sum]
    exact sum_congr rfl fun m _ ↦ rename_monomial _ _ _
  rw [prod_congr rfl fun τ _ ↦ h_ren τ, prod_univ_sum, MvPolynomial.coeff_sum]
  simp only [← monomial_sum_prod, coeff_monomial, h_eq]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Fintype.mem_piFinset, not_forall] at h
    obtain ⟨τ, hτ⟩ := h
    exact (prod_eq_zero (mem_univ τ) (notMem_support_iff.mp hτ)).symm

private lemma rename_minor {m m' R : Type} [CommRing R] (f : m → m') {h : ℕ} (I : Fin h → m) :
    rename (Prod.map f id) (minor R I) = minor R (f ∘ I) := by
  rw [minor, minor, AlgHom.map_det]
  congr 1
  ext a b : 1
  simp

private lemma tableauPoly_sigmaMk {Φ R : Type} [CommRing R] {n : Φ → Type} (τ : Φ) {N : ℕ}
    {k : ℕ → ℕ} (T : Tableau (n τ) N k) :
    tableauPoly R (Sigma.mk τ : n τ → Σ τ, n τ) T =
      rename (Prod.map (Sigma.mk τ) id) (tableauPoly R id T) := by
  simp only [tableauPoly, map_prod, rename_minor]
  rfl

/-- The products `nablaBasis R n κ` are linearly independent over every commutative ring. -/
lemma linearIndependent_nablaBasis [DecidableEq Φ] : LinearIndependent R (nablaBasis R n κ) := by
  classical
  refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
  let ι (τ : Φ) : n τ × ℕ → (Σ τ, n τ) × ℕ := Prod.map (Sigma.mk τ) id
  have h_nb (i : WeylIndexFamily n κ) : nablaBasis R n κ i =
      ∏ τ, rename (ι τ) (tableauPoly R id (i τ).val) :=
    prod_congr rfl fun τ _ ↦ tableauPoly_sigmaMk τ (i τ).val
  -- the coefficient matrix of the basis is a Kronecker product over the places
  refine fun i₀ ↦ eq_zero_of_sum_mul_prod_eq_zero
    (ι := fun τ ↦ BasisTableau (n τ) (rankAt n τ) (κ τ)) (κ := fun τ ↦ n τ × ℕ →₀ ℕ)
    (fun τ U d ↦ (tableauPoly R id U.val).coeff d) (fun τ g hg ↦ ?_) c (fun d ↦ ?_) i₀
  · have h_ind : LinearIndependent R
        fun U : BasisTableau (n τ) (rankAt n τ) (κ τ) ↦ tableauPoly R id U.val :=
      linearIndependent_basisTableau R
    refine Fintype.linearIndependent_iff.mp h_ind g ?_
    ext d
    rw [MvPolynomial.coeff_sum]
    show _ = (0 : R)
    rw [← hg d]
    exact sum_congr rfl fun U _ ↦ coeff_smul _ _ _
  · have h := congrArg (fun p : MatrixPoly (Σ τ, n τ) R ↦ p.coeff (∑ τ, (d τ).mapDomain (ι τ))) hc
    simp only [MvPolynomial.coeff_sum, coeff_smul, smul_eq_mul, MvPolynomial.coeff_zero] at h
    change _ = (0 : R) at h
    rw [← h]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [h_nb, coeff_prod_rename ι]
    · intro τ a b hab
      simp only [ι, Prod.ext_iff, Prod.map_fst, Prod.map_snd, id_eq] at hab ⊢
      exact ⟨sigma_mk_injective hab.1, hab.2⟩
    · intro τ τ' s s' h_eq
      exact congrArg (fun p : (Σ τ, n τ) × ℕ ↦ p.1.1) h_eq

omit [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
private lemma eval_minor {m R : Type} [CommRing R] (y : m × ℕ → R) {h : ℕ} (I : Fin h → m) :
    eval y (minor R I) = det (of fun a b : Fin h ↦ y (I a, b)) := by
  rw [minor, RingHom.map_det]
  congr 1
  ext a b
  simp

/-- The product of determinants is not a zero divisor: after translating by the identity matrices
it has constant term `1`, so it is invertible among power series. -/
lemma isRegular_detPow {e : Φ → ℕ} : IsRegular (detPow R n e) := by
  let E : (Σ τ, n τ) × ℕ → R := permArray fun τ a ↦ rowEquivFin n τ a
  let T : MatrixPoly (Σ τ, n τ) R →ₐ[R] MatrixPoly (Σ τ, n τ) R := aeval fun z ↦ X z + C (E z)
  let T' : MatrixPoly (Σ τ, n τ) R →ₐ[R] MatrixPoly (Σ τ, n τ) R := aeval fun z ↦ X z - C (E z)
  have h_inv (p : MatrixPoly (Σ τ, n τ) R) : T' (T p) = p := by
    have h : T'.comp T = AlgHom.id R _ := algHom_ext fun z ↦ by
      have h_C : T' (C (E z)) = C (E z) := T'.commutes _
      simp only [AlgHom.comp_apply, T, aeval_X, map_add, h_C, AlgHom.id_apply]
      simp [T']
    exact DFunLike.congr_fun h p
  have h_const : constantCoeff (T (detPow R n e)) = 1 := by
    have h : (constantCoeff).comp T.toRingHom = MvPolynomial.eval E := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun z ↦ ?_
      · have h_C : T (C r) = C r := T.commutes r
        change constantCoeff (T (C r)) = eval E (C r)
        rw [h_C, constantCoeff_C, eval_C]
      · change constantCoeff (T (X z)) = eval E (X z)
        simp [T]
    change (constantCoeff.comp T.toRingHom) (detPow R n e) = 1
    rw [h, detPow, map_prod]
    refine prod_eq_one fun τ _ ↦ ?_
    have h_one : (of fun a b : Fin (Fintype.card (n τ)) ↦
        E ((⟨τ, (Fintype.equivFin (n τ)).symm a⟩ : Σ τ, n τ), (b : ℕ))) = 1 := by
      ext a b
      simp [E, permArray, Matrix.one_apply, Fin.val_inj]
    rw [map_pow, eval_minor, h_one, det_one, one_pow]
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_right]
  intro p hp
  have h_unit : IsUnit (T (detPow R n e) : MvPowerSeries ((Σ τ, n τ) × ℕ) R) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    have h_cc : MvPowerSeries.constantCoeff
        ((T (detPow R n e) : MvPolynomial ((Σ τ, n τ) × ℕ) R) : MvPowerSeries ((Σ τ, n τ) × ℕ) R)
          = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq, h_const]
    rw [h_cc]
    exact isUnit_one
  have h_zero : (T p : MvPowerSeries ((Σ τ, n τ) × ℕ) R) = 0 := by
    refine h_unit.mul_left_eq_zero.mp ?_
    rw [← MvPolynomial.coe_mul, ← map_mul, hp, map_zero, MvPolynomial.coe_zero]
  rw [MvPolynomial.coe_eq_zero_iff] at h_zero
  rw [← h_inv p, h_zero, map_zero]

omit [Fintype Φ]
  [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- A minor of full height is carried by `y ↦ z y` to `det (z τ [I, ·])` times the full minor. -/
lemma GL.rowSubst_minor (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (τ : Φ)
    (I : Fin (Fintype.card (n τ)) → n' τ) :
    rowSubst z (minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, I a⟩) =
      det ((z τ).submatrix I (rowEquivFin n τ).symm) •
        minor R fun a : Fin (Fintype.card (n τ)) ↦ ⟨τ, (rowEquivFin n τ).symm a⟩ := by
  rw [minor, minor, AlgHom.map_det, smul_eq_C_mul, RingHom.map_det C, ← det_mul]
  congr 1
  ext a b : 1
  simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.mul_apply, map_apply,
    of_apply, rowSubst, aeval_X, submatrix_apply, smul_eq_C_mul]
  exact Fintype.sum_equiv (rowEquivFin n τ) _ _ fun x ↦ by rw [Equiv.symm_apply_apply]

/-- `y ↦ g y` multiplies `∏ det(y_τ)^{e_τ}` by `∏ det(g_τ)^{e_τ}`. -/
@[simp]
lemma rowSubst_detPow : rowSubst g (detPow R n e) = (∏ τ : Φ, (g τ).det ^ e τ) • detPow R n e := by
  rw [detPow, map_prod, ← prod_smul]
  refine prod_congr rfl fun τ _ ↦ ?_
  have h := rowSubst_minor g τ (rowEquivFin n τ).symm
  rw [det_submatrix_equiv_self] at h
  rw [map_pow, ← smul_pow]
  exact congrArg (· ^ e τ) h

variable [DecidableEq Φ]

/-- A product of minor products over the places lies in the span of the standard products. -/
private lemma prod_tableauPoly_mem_span {R : Type} [CommRing R]
    (T : ∀ τ : Φ, Tableau (n τ) (rankAt n τ) (κ τ)) :
    ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (T τ) ∈ span R (Set.range (nablaBasis R n κ)) := by
  choose a ha using fun τ ↦ exists_sum_basisTableau_smul_eq (k := κ τ) R (T τ)
  have h_one (τ : Φ) : tableauPoly R (Sigma.mk τ) (T τ) =
      ∑ U : BasisTableau (n τ) (rankAt n τ) (κ τ), a τ U • tableauPoly R (Sigma.mk τ) U.val := by
    simp only [tableauPoly_sigmaMk, ← ha τ, map_sum, map_smul]
  rw [prod_congr rfl fun τ _ ↦ h_one τ, Fintype.prod_sum]
  refine sum_mem fun U _ ↦ ?_
  rw [prod_smul]
  exact smul_mem _ _ (subset_span ⟨U, rfl⟩)

/-- Semi-invariants whose weight has `e τ` further full columns are combinations of the standard
products times `detPow R n e`. -/
lemma nabla_le_span_nablaBasis_mul_detPow (e : Φ → ℕ) :
    nabla R Sigma.fst (diagramWeight (rankAt n) κ +
        ∑ τ : Φ, e τ • ∑ i ∈ range (rankAt n τ), Finsupp.single (τ, i) 1) ≤
      (Fintype.linearCombination R fun U : WeylIndexFamily n κ ↦
        nablaBasis R n κ U * detPow R n e).range := by
  classical
  -- add the full height to the shape
  let κ' (τ : Φ) (h : ℕ) : ℕ := if h = rankAt n τ then e τ else κ τ h
  have h_low (τ : Φ) (h : Fin (rankAt n τ)) : κ' τ h.castSucc = κ τ h :=
    if_neg (Nat.ne_of_lt h.isLt)
  have h_full (τ : Φ) : κ' τ (Fin.last (rankAt n τ)) = e τ := if_pos rfl
  have h_weight : diagramWeight (fun τ ↦ rankAt n τ + 1) κ' = diagramWeight (rankAt n) κ +
      ∑ τ : Φ, e τ • ∑ i ∈ range (rankAt n τ), Finsupp.single (τ, i) 1 := by
    rw [diagramWeight, diagramWeight, ← sum_add_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun h hh ↦ ?_
      rw [show κ' τ h = κ τ h from if_neg (Nat.ne_of_lt (mem_range.mp hh))]
    · rw [show κ' τ (rankAt n τ) = e τ from if_pos rfl]
  obtain ⟨α, hα, I, hI⟩ := exists_isStdMinorFamily (m := Σ τ : Φ, n τ)
    (J := Σ τ : Φ, Σ h : Fin (rankAt n τ + 1), Fin (κ' τ h)) Sigma.fst (fun j ↦ j.1)
    (fun j ↦ (j.2.1 : ℕ))
  rw [← h_weight, diagramWeight_eq_columnWeight, Fintype.range_linearCombination]
  refine (hI.nabla_le_span R).trans (span_le.mpr (Set.range_subset_iff.mpr fun a ↦ ?_))
  have h_rows (j : Σ τ : Φ, Σ h : Fin (rankAt n τ + 1), Fin (κ' τ h)) (s : Fin (j.2.1 : ℕ)) :
      ∃ r : n j.1, (⟨j.1, r⟩ : Σ τ, n τ) = (I a j s).1 := by
    obtain ⟨⟨σ, r⟩, h⟩ := I a j s
    dsimp only at h
    subst h
    exact ⟨r, rfl⟩
  choose T hT using h_rows
  let U (τ : Φ) : Tableau (n τ) (rankAt n τ) (κ τ) := fun h j s ↦
    T ⟨τ, h.castSucc, finCongr (h_low τ h).symm j⟩ s
  -- the full columns are multiples of the determinant
  have h_det (τ : Φ) (K : Fin (rankAt n τ) → n τ) :
      minor R (fun s ↦ (⟨τ, K s⟩ : Σ τ, n τ)) =
        det ((1 : Matrix (n τ) (n τ) R).submatrix K (rowEquivFin n τ).symm) •
          minor R (fun s ↦ (⟨τ, (rowEquivFin n τ).symm s⟩ : Σ τ, n τ)) :=
    (rowSubst_one _).symm.trans (rowSubst_minor (R := R) (fun _ ↦ 1) τ K)
  let β (τ : Φ) : R := ∏ j : Fin (κ' τ (Fin.last (rankAt n τ))),
    det ((1 : Matrix (n τ) (n τ) R).submatrix
      (fun s : Fin (rankAt n τ) ↦ T ⟨τ, Fin.last _, j⟩ s) (rowEquivFin n τ).symm)
  have h_split : minorProduct R (I a) =
      (∏ τ, β τ) • ((∏ τ, tableauPoly R (Sigma.mk τ) (U τ)) * detPow R n e) := by
    have h_place (τ : Φ) :
        (∏ h : Fin (rankAt n τ + 1), ∏ j : Fin (κ' τ h),
          minor R fun s ↦ (I a ⟨τ, h, j⟩ s).1) =
        β τ • (tableauPoly R (Sigma.mk τ) (U τ) *
          minor R (fun s ↦ (⟨τ, (rowEquivFin n τ).symm s⟩ : Σ τ, n τ)) ^ e τ) := by
      have h_minor (h : Fin (rankAt n τ + 1)) (j : Fin (κ' τ h)) :
          (minor R fun s ↦ (I a ⟨τ, h, j⟩ s).1) =
            minor R fun s ↦ (⟨τ, T ⟨τ, h, j⟩ s⟩ : Σ τ, n τ) :=
        congrArg (minor R) (funext fun s ↦ (hT ⟨τ, h, j⟩ s).symm)
      rw [Fin.prod_univ_castSucc]
      simp only [h_minor]
      have h_tab : (∏ h : Fin (rankAt n τ), ∏ j : Fin (κ' τ h.castSucc),
          minor R fun s ↦ (⟨τ, T ⟨τ, h.castSucc, j⟩ s⟩ : Σ τ, n τ)) =
          tableauPoly R (Sigma.mk τ) (U τ) :=
        prod_congr rfl fun h _ ↦
          ((finCongr (h_low τ h).symm).prod_comp
            fun j ↦ minor R fun s ↦ (⟨τ, T ⟨τ, h.castSucc, j⟩ s⟩ : Σ τ, n τ)).symm
      have h_top : (∏ j : Fin (κ' τ (Fin.last (rankAt n τ))),
          minor R fun s ↦ (⟨τ, T ⟨τ, Fin.last _, j⟩ s⟩ : Σ τ, n τ)) =
          β τ • minor R (fun s ↦ (⟨τ, (rowEquivFin n τ).symm s⟩ : Σ τ, n τ)) ^ e τ := by
        refine (prod_congr rfl fun j _ ↦ h_det τ (T ⟨τ, Fin.last _, j⟩)).trans ?_
        rw [prod_smul, prod_const, card_univ, Fintype.card_fin]
        exact congrArg₂ (fun (a : R) (m : ℕ) ↦
          a • (minor R fun s ↦ (⟨τ, (rowEquivFin n τ).symm s⟩ : Σ τ, n τ)) ^ m) rfl (h_full τ)
      rw [h_tab, h_top, mul_smul_comm]
    rw [minorProduct, Fintype.prod_sigma]
    simp only [Fintype.prod_sigma]
    rw [prod_congr rfl fun τ _ ↦ h_place τ, prod_smul, prod_mul_distrib]
    rfl
  have h_mem := mem_map_of_mem (f := LinearMap.mulRight R (detPow R n e))
    (prod_tableauPoly_mem_span (R := R) (κ := κ) U)
  rw [map_span, ← Set.range_comp] at h_mem
  rw [h_split]
  exact smul_mem _ _ h_mem

/-- `New.GL.nablaCombination κ` is injective. -/
lemma GL.nablaCombination_injective : Injective (nablaCombination (R := R) (n := n) κ) :=
  linearIndependent_nablaBasis.fintypeLinearCombination_injective

/-- The range of `nablaCombination κ` is the module of semi-invariants `nablaFamily R n κ`. -/
lemma range_nablaCombination : (nablaCombination κ).range = nablaFamily R n κ := by
  apply le_antisymm
  · rw [Fintype.range_linearCombination]
    exact span_le.mpr (Set.range_subset_iff.mpr fun i ↦ prod_tableauPoly_mem_nabla)
  · have h := nabla_le_span_nablaBasis_mul_detPow (R := R) (n := n) (κ := κ) 0
    simp only [Pi.zero_apply, zero_smul, sum_const_zero, add_zero, detPow_zero, mul_one] at h
    exact h

/-- Coordinates chosen by `invFun` give back a semi-invariant. -/
lemma sum_coords_nablaBasis {f : MatrixPoly (Sigma n) R} (hf : f ∈ nablaFamily R n κ) :
    ∑ i : WeylIndexFamily n κ, invFun (nablaCombination κ) f i • nablaBasis R n κ i = f := by
  have h := invFun_eq (f := nablaCombination (R := R) (n := n) κ) (range_nablaCombination.ge hf)
  rwa [Fintype.linearCombination_apply] at h

/-- The products `b_i · detPow R n e` are linearly independent. -/
lemma GL.linearIndependent_nablaBasis_mul_detPow :
    LinearIndependent R fun i : WeylIndexFamily n κ ↦ nablaBasis R n κ i * detPow R n e :=
  linearIndependent_nablaBasis.map' (LinearMap.mulRight R (detPow R n e))
    (LinearMap.ker_eq_bot.mpr isRegular_detPow.right)

/-- An integer matrix whose columns are independent modulo every prime has an integer left
inverse: its cokernel is torsion free, hence free. -/
private lemma exists_int_leftInverse {D ι : Type*} [Finite D] [Finite ι]
    (M : (ι → ℤ) →ₗ[ℤ] (D → ℤ)) (h_inj : Injective M)
    (h_prime : ∀ p : ℕ, p.Prime → ∀ u : ι → ℤ, (∀ d, (p : ℤ) ∣ M u d) → ∀ i, (p : ℤ) ∣ u i) :
    ∃ r : (D → ℤ) →ₗ[ℤ] (ι → ℤ), ∀ u, r (M u) = u := by
  let Q := (D → ℤ) ⧸ LinearMap.range M
  have h_p (p : ℕ) (hp : p.Prime) (q : Q) (hq : (p : ℤ) • q = 0) : q = 0 := by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨u, hu⟩ := hq
    choose w hw using h_prime p hp u fun d ↦ ⟨v d, by rw [hu]; rfl⟩
    have h_uw : u = (p : ℤ) • w := funext hw
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨w, funext fun d ↦ ?_⟩
    have h := congrFun hu d
    rw [h_uw, map_smul, Pi.smul_apply, Pi.smul_apply] at h
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) h
  have h_tf (z : ℤ) : z ≠ 0 → ∀ q : Q, z • q = 0 → q = 0 := by
    induction z using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h ↦ absurd rfl h
    | h₂ z hz => exact fun _ q hq ↦ (hz.smul_eq_zero).mp hq
    | h₃ a p ha hp ih =>
      intro _ q hq
      rw [mul_smul] at hq
      refine ih ha q (h_p p.natAbs (Int.prime_iff_natAbs_prime.mp hp) _ ?_)
      rcases Int.natAbs_eq p with h | h
      · rw [← h]
        exact hq
      · rw [show (p.natAbs : ℤ) = -p by omega, neg_smul, hq, neg_zero]
  have : Module.IsTorsionFree ℤ Q := ⟨fun z hz q q' h ↦ sub_eq_zero.mp
    (h_tf z hz.ne_zero (q - q') (by rw [smul_sub]; exact sub_eq_zero.mpr h))⟩
  obtain ⟨s, hs⟩ := (LinearMap.range M).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ _)
  have h_mem (v : D → ℤ) :
      (LinearMap.id - s ∘ₗ (LinearMap.range M).mkQ : (D → ℤ) →ₗ[ℤ] (D → ℤ)) v ∈
        LinearMap.range M := by
    have h := DFunLike.congr_fun hs ((LinearMap.range M).mkQ v)
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, map_sub, h, sub_self]
  refine ⟨(LinearEquiv.ofInjective M h_inj).symm.toLinearMap ∘ₗ
    LinearMap.codRestrict (LinearMap.range M) _ h_mem, fun u ↦ ?_⟩
  refine (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext ?_)
  have h0 : (LinearMap.range M).mkQ (M u) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨u, rfl⟩
  simp only [LinearMap.codRestrict_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.comp_apply, h0, map_zero, sub_zero, LinearEquiv.ofInjective_apply]

/-- If all coefficients of a combination of the products `b_j · detPow R n e` lie in an additive
subgroup `A`, then so do its coordinates: they are integer combinations of the coefficients. -/
lemma GL.coord_mem_of_coeff_mem (A : AddSubgroup R) (e : Φ → ℕ) {f : MatrixPoly (Σ τ : Φ, n τ) R}
    {x : WeylIndexFamily n κ → R}
    (h_sum : ∑ j : WeylIndexFamily n κ, x j • (nablaBasis R n κ j * detPow R n e) = f)
    (h_coeff : ∀ d : (Σ τ : Φ, n τ) × ℕ →₀ ℕ, f.coeff d ∈ A) (i : WeylIndexFamily n κ) :
      x i ∈ A := by
  classical
  let v (j : WeylIndexFamily n κ) : MatrixPoly (Σ τ : Φ, n τ) ℤ :=
    nablaBasis ℤ n κ j * detPow ℤ n e
  have h_cast (T : Type) [CommRing T] (j : WeylIndexFamily n κ) (d : (Σ τ, n τ) × ℕ →₀ ℕ) :
      (nablaBasis T n κ j * detPow T n e).coeff d = ((v j).coeff d : T) := by
    have h : MvPolynomial.map (Int.castRingHom T) (v j) = nablaBasis T n κ j * detPow T n e := by
      simp only [v, map_mul, map_nablaBasis, map_detPow]
    rw [← h, coeff_map, eq_intCast]
  let D := univ.biUnion fun j ↦ (v j).support
  have h_out (j : WeylIndexFamily n κ) (d) (hd : d ∉ D) : (v j).coeff d = 0 :=
    notMem_support_iff.mp fun h ↦ hd (mem_biUnion.mpr ⟨j, mem_univ j, h⟩)
  let M : (WeylIndexFamily n κ → ℤ) →ₗ[ℤ] (D → ℤ) :=
    Fintype.linearCombination ℤ fun j (d : D) ↦ (v j).coeff d.1
  have h_M (u : WeylIndexFamily n κ → ℤ) (d : D) : M u d = ∑ j, u j * (v j).coeff d.1 := by
    simp only [M, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  -- independence modulo `p`, and over `ℤ`
  have h_zero (T : Type) [CommRing T] (u : WeylIndexFamily n κ → ℤ)
      (hu : ∀ d : D, ((M u d : ℤ) : T) = 0) (j) : (u j : T) = 0 := by
    refine Fintype.linearIndependent_iff.mp
      (linearIndependent_nablaBasis_mul_detPow (R := T) (n := n) (κ := κ) e)
      (fun j ↦ (u j : T)) ?_ j
    ext d
    simp only [MvPolynomial.coeff_sum, coeff_smul, smul_eq_mul, h_cast,
      MvPolynomial.coeff_zero]
    by_cases hd : d ∈ D
    · have h := hu ⟨d, hd⟩
      rw [h_M] at h
      push_cast at h
      exact h
    · exact sum_eq_zero fun j _ ↦ by rw [h_out j d hd, Int.cast_zero, mul_zero]
  have h_inj : Injective M := by
    refine (injective_iff_map_eq_zero M).mpr fun u hu ↦ funext fun j ↦ ?_
    have h := h_zero ℤ u (fun d ↦ by rw [hu]; rfl) j
    exact h
  obtain ⟨r, hr⟩ := exists_int_leftInverse M h_inj fun p _ u hu j ↦
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (h_zero (ZMod p) u (fun d ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hu d)) j)
  have h_f (d : D) : f.coeff d.1 = ∑ j, (v j).coeff d.1 • x j := by
    rw [← h_sum, MvPolynomial.coeff_sum]
    exact sum_congr rfl fun j _ ↦ by
      rw [coeff_smul, h_cast, smul_eq_mul, zsmul_eq_mul, mul_comm]
  have h_inv (j : WeylIndexFamily n κ) :
      ∑ d : D, (v j).coeff d.1 * r (Pi.single d 1) i = if i = j then 1 else 0 := by
    have h_Mj : M (Pi.single j 1) = fun d : D ↦ (v j).coeff d.1 := by
      funext d
      simp [h_M, Pi.single_apply]
    have h := congrFun (hr (Pi.single j 1)) i
    rw [h_Mj, LinearMap.pi_apply_eq_sum_univ r, Finset.sum_apply, Pi.single_apply] at h
    rw [← h]
    refine sum_congr rfl fun d _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul]
    congr 3
    exact congrArg (fun w ↦ r w i) (funext fun d' ↦ by simp [Pi.single_apply, eq_comm])
  have h_x : x i = ∑ d : D, r (Pi.single d 1) i • f.coeff d.1 := by
    simp only [h_f, smul_sum, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, mul_comm (r _ i), h_inv, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      mem_univ, if_true]
  rw [h_x]
  exact sum_mem fun d _ ↦ zsmul_mem (h_coeff _) _

/-! ### Characterisation of Schur matrices, diagonal matrices -/

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
@[simp]
lemma FitsRanks.refl : FitsRanks n n κ := fun τ ↦
  ⟨le_rfl, fun h hh ↦ by
    have := mem_Ioo.mp hh
    omega⟩

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] in
@[simp]
lemma schurDetExp_self : schurDetExp n n κ = 0 :=
  funext fun _ ↦ if_neg (lt_irrefl _)

/-- A matrix whose rows expand the substituted basis is the Schur matrix. -/
lemma GL.schur_eq_of_expansion {M : Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R}
    {z : ∀ τ : Φ, Matrix (n' τ) (n τ) R}
    (h_expand : ∀ i : WeylIndexFamily n' κ,
      ∑ j : WeylIndexFamily n κ, M i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        rowSubst z (nablaBasis R n' κ i)) :
    schur κ z = M := by
  refine funext fun i ↦ funext fun j ↦ sub_eq_zero.mp ?_
  have h_schur := sum_schur_smul_eq_rowSubst_of_exists κ z i ⟨M i, h_expand i⟩
  refine Fintype.linearIndependent_iff.mp
    (linearIndependent_nablaBasis_mul_detPow (R := R) (n := n) (κ := κ) (schurDetExp n n' κ))
    (fun j ↦ schur κ z i j - M i j) ?_ j
  simp only [sub_smul, sum_sub_distrib]
  rw [h_schur, h_expand, sub_self]

omit [Fintype Φ] [DecidableEq Φ] in
/-- A diagonal substitution stretches the rows of a minor. -/
private lemma rowSubst_diagonal_minor (τ : Φ) {h : ℕ} (J : Fin h → n τ) :
    rowSubst (fun τ : Φ ↦ diagonal (x τ)) (minor R (Sigma.mk τ ∘ J)) =
      (∏ a, x τ (J a)) • minor R (Sigma.mk τ ∘ J) := by
  rw [minor, AlgHom.map_det, smul_eq_C_mul, map_prod, ← det_mul_column]
  congr 1
  ext a b : 1
  simp [rowSubst, diagonal_apply, ite_smul, smul_eq_C_mul]

private lemma rowSubst_diagonal_nablaBasis (i : WeylIndexFamily n κ) :
    rowSubst (fun τ : Φ ↦ diagonal (x τ)) (nablaBasis R n κ i) =
      (∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, x τ ((i τ).val h j s)) •
        nablaBasis R n κ i := by
  simp only [nablaBasis, tableauPoly, map_prod, rowSubst_diagonal_minor, prod_smul]

/-- The Schur matrix of diagonal matrices is diagonal: the basis vectors are eigenvectors. -/
@[local simp]
lemma schur_diagonal_eq_prod :
    schur κ (fun τ : Φ ↦ diagonal (x τ)) =
      diagonal fun i : WeylIndexFamily n κ ↦
        ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, x τ ((i τ).val h j s) := by
  refine schur_eq_of_expansion fun i ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [diagonal_apply_eq, schurDetExp_self, detPow_zero, mul_one, rowSubst_diagonal_nablaBasis]
  · intro j _ hj
    rw [diagonal_apply_ne _ hj.symm, zero_smul]
  · exact fun h ↦ absurd (mem_univ i) h

/-- Weyl's character formula over ℂ with the Vandermonde denominator cleared: the trace of the
Schur matrix of diagonal matrices. -/
lemma weyl_character {a : Φ → ℕ} (e : ∀ τ : Φ, Fin (a τ) ≃ n τ) (x : ∀ τ : Φ, n τ → ℂ) :
    (schur κ fun τ : Φ ↦ Matrix.diagonal (x τ)).trace *
        ∏ τ : Φ, (vandermonde (x τ ∘ e τ)).det =
      ∏ τ : Φ, det (of fun i j : Fin (a τ) ↦
        x τ (e τ i) ^ (diagramWeight (rankAt n) κ (τ, j.rev) + j)) := by
  rw [schur_diagonal_eq_prod, trace_diagonal,
    ← Fintype.prod_sum (fun τ (T : BasisTableau (n τ) (rankAt n τ) (κ τ)) ↦
      ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h), ∏ s : Fin h, x τ (T.val h j s)),
    ← prod_mul_distrib]
  refine Finset.prod_congr rfl fun τ _ ↦ ?_
  have h_card : a τ = rankAt n τ := by simpa using Fintype.card_congr (e τ)
  simpa [alternant, vandermonde, h_card, diagramWeight_apply] using
    sum_basisTableau_mul_alternant (M := rankAt n τ) (k := κ τ) (e τ) (x τ)

/-- The Schur matrix of identity matrices is the identity. -/
@[simp]
lemma schur_one (hg : ∀ τ : Φ, g τ = 1) : schur κ g = 1 := by
  have h : g = fun τ ↦ diagonal fun _ : n τ ↦ (1 : R) :=
    funext fun τ ↦ (hg τ).trans diagonal_one.symm
  rw [h, schur_diagonal_eq_prod]
  simp only [prod_const_one, diagonal_one]

/-- The Schur matrix of diagonal matrices, by weights. -/
lemma schur_diagonal :
    schur κ (fun τ : Φ ↦ Matrix.diagonal (x τ)) =
      Matrix.diagonal fun i : WeylIndexFamily n κ ↦
        ∏ τ : Φ, ∏ a : n τ, x τ a ^ tableauWeight i τ a := by
  rw [schur_diagonal_eq_prod]
  refine congrArg _ (funext fun i ↦ prod_congr rfl fun τ _ ↦ ?_)
  have h_column {h : ℕ} (f : Fin h → n τ) :
      ∏ a, x τ a ^ #{s | f s = a} = ∏ s, x τ (f s) := by
    rw [← Fintype.prod_fiberwise' f (x τ)]
    exact prod_congr rfl fun a _ ↦ by rw [prod_const, card_univ, Fintype.card_subtype]
  simp only [tableauWeight, ← prod_pow_eq_pow_sum]
  symm
  rw [prod_comm]
  refine prod_congr rfl fun h _ ↦ ?_
  rw [prod_comm]
  exact prod_congr rfl fun j _ ↦ h_column _

/-! ### Base change and multiplicativity -/

omit [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)] in
/-- If the sizes fit, the weight in the larger ranks is the weight in the smaller ranks plus that
of the determinant powers. -/
lemma GL.diagramWeight_eq_of_fitsRanks (h : FitsRanks n n' κ) :
    diagramWeight (rankAt n') κ =
      diagramWeight (rankAt n) κ +
        ∑ τ : Φ,
          schurDetExp n n' κ τ • ∑ i ∈ Finset.range (rankAt n τ), Finsupp.single ⟨τ, i⟩ 1 := by
  classical
  ext ⟨σ, i⟩
  have h_extra : (∑ τ : Φ, schurDetExp n n' κ τ •
      ∑ i ∈ Finset.range (rankAt n τ), Finsupp.single (τ, i) 1) (σ, i) =
      if i < rankAt n σ then schurDetExp n n' κ σ else 0 := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single σ]
    · rw [Finsupp.smul_apply, Finsupp.finsetSum_apply]
      simp [Finsupp.single_apply, Finset.sum_ite_eq']
    · intro τ _ hτ
      rw [Finsupp.smul_apply, Finsupp.finsetSum_apply,
        sum_eq_zero fun j _ ↦ Finsupp.single_eq_of_ne (by simp [Ne.symm hτ]), smul_zero]
    · exact fun h ↦ absurd (mem_univ σ) h
  rw [Finsupp.add_apply, diagramWeight_apply, diagramWeight_apply, h_extra]
  obtain ⟨h_le, h_between⟩ := h σ
  have h_cut : ∑ k ∈ Ioo i (rankAt n' σ), κ σ k =
      ∑ k ∈ Ioo i (rankAt n' σ) with k ≤ rankAt n σ, κ σ k := by
    refine (sum_filter_of_ne fun k hk h_ne ↦ ?_).symm
    by_contra h_gt
    exact h_ne (h_between k (mem_Ioo.mpr ⟨by omega, (mem_Ioo.mp hk).2⟩))
  rw [h_cut, schurDetExp]
  by_cases h_lt : rankAt n σ < rankAt n' σ
  swap
  · have h_eq : rankAt n' σ = rankAt n σ := by omega
    rw [if_neg h_lt, ite_self, add_zero, h_eq, filter_true_of_mem fun k hk ↦ by
      have := (mem_Ioo.mp hk).2
      omega]
  rw [if_pos h_lt]
  by_cases hi : i < rankAt n σ
  · have h_set : (Ioo i (rankAt n' σ)).filter (· ≤ rankAt n σ) =
        insert (rankAt n σ) (Ioo i (rankAt n σ)) := by
      ext k
      simp only [mem_filter, mem_Ioo, mem_insert]
      omega
    rw [if_pos hi, h_set, sum_insert (by simp), add_comm]
  · have h_set : (Ioo i (rankAt n' σ)).filter (· ≤ rankAt n σ) = ∅ :=
      filter_false_of_mem fun k hk ↦ by
        have := (mem_Ioo.mp hk).1
        omega
    rw [if_neg hi, h_set, Ioo_eq_empty (by omega), Finset.sum_empty, add_zero]

/-- Row `i` of the Schur matrix expresses `b'_i(z y)` in the products `b_j(y) ∏ det(y_τ)^{d_τ}`. -/
@[simp ← low] lemma sum_schur_smul_nablaBasis (h : FitsRanks n n' κ)
    (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (i : WeylIndexFamily n' κ) :
    ∑ j : WeylIndexFamily n κ, schur κ z i j •
      (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
      rowSubst z (nablaBasis R n' κ i) := by
  have h_mem : rowSubst z (nablaBasis R n' κ i) ∈ nabla R Sigma.fst (diagramWeight (rankAt n) κ +
      ∑ τ : Φ, schurDetExp n n' κ τ • ∑ k ∈ range (rankAt n τ), Finsupp.single (τ, k) 1) :=
    diagramWeight_eq_of_fitsRanks h ▸ rowSubst_mem_nabla z prod_tableauPoly_mem_nabla
  obtain ⟨w, hw⟩ := nabla_le_span_nablaBasis_mul_detPow _ h_mem
  rw [Fintype.linearCombination_apply] at hw
  exact sum_schur_smul_eq_rowSubst_of_exists κ z i ⟨w, hw⟩

omit [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, DecidableEq (n' τ)]
  [∀ τ : Φ, Fintype (n' τ)] in
private lemma map_rowSubst (φ : R →+* S) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (f : MatrixPoly (Σ τ, n' τ) R) :
    MvPolynomial.map φ (rowSubst z f) =
      rowSubst (fun τ ↦ (z τ).map φ) (MvPolynomial.map φ f) := by
  have h : (MvPolynomial.map φ).comp (rowSubst z).toRingHom =
      (rowSubst fun τ ↦ (z τ).map φ).toRingHom.comp (MvPolynomial.map φ) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun v ↦ ?_
    · have h1 : rowSubst z (C r) = C r := (rowSubst z).commutes r
      have h2 : rowSubst (fun τ ↦ (z τ).map φ) (C (φ r)) = C (φ r) :=
        (rowSubst fun τ ↦ (z τ).map φ).commutes (φ r)
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h1, map_C, h2]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      simp [rowSubst, smul_eq_C_mul]
  exact DFunLike.congr_fun h f

/-- Base change of the Schur matrix. -/
@[simp ←]
lemma schur_map (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    [FunLike F R S] [RingHomClass F R S] (φ : F) :
    schur κ (fun τ : Φ ↦ (z τ).map φ) = (schur κ z).map φ := by
  refine schur_eq_of_expansion fun i ↦ ?_
  have h := congrArg (MvPolynomial.map (φ : R →+* S)) (sum_schur_smul_nablaBasis h_fits z i)
  simp only [map_sum, smul_eq_C_mul, map_mul, map_C, map_nablaBasis, map_detPow, map_rowSubst] at h
  simp only [smul_eq_C_mul]
  exact h

lemma map_schur (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    [FunLike F R S] [RingHomClass F R S] (φ : F) (i : WeylIndexFamily n' κ)
      (j : WeylIndexFamily n κ) :
    φ (schur κ z i j) = schur κ (fun τ : Φ ↦ of fun (a : n' τ) (b : n τ) ↦ φ (z τ a b)) i j :=
  (congrFun₂ (schur_map h_fits z φ) i j).symm

/-- The square case of the expansion. -/
private lemma rowSubst_nablaBasis (i : WeylIndexFamily n κ) :
    rowSubst g (nablaBasis R n κ i) = ∑ k, schur κ g i k • nablaBasis R n κ k := by
  rw [← sum_schur_smul_nablaBasis FitsRanks.refl g i]
  simp only [schurDetExp_self, detPow_zero, mul_one]

/-- `S(g z) = S(g) S(z)`: composition of substitutions. -/
@[simp ←]
lemma schur_mul_left (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (g : ∀ τ : Φ, Matrix (n' τ) (n' τ) R) :
    (schur κ fun τ : Φ ↦ g τ * z τ) = schur κ g * schur κ z := by
  refine schur_eq_of_expansion fun i ↦ ?_
  rw [← rowSubst_rowSubst, rowSubst_nablaBasis, map_sum]
  simp only [map_smul, ← sum_schur_smul_nablaBasis h_fits z, Matrix.mul_apply, sum_smul, smul_sum,
    smul_smul]
  exact sum_comm

/-- `S(z g) = ∏ det(g_τ)^{d_τ} · S(z) S(g)`. -/
lemma schur_mul_right (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    schur κ (fun τ : Φ ↦ z τ * g τ) =
      (∏ τ : Φ, (g τ).det ^ schurDetExp n n' κ τ) • (schur κ z * schur κ g) := by
  refine schur_eq_of_expansion fun i ↦ ?_
  rw [← rowSubst_rowSubst, ← sum_schur_smul_nablaBasis h_fits z i, map_sum]
  simp only [map_smul, map_mul, rowSubst_detPow, rowSubst_nablaBasis, Matrix.smul_apply,
    Matrix.mul_apply, smul_eq_mul, sum_mul, mul_smul_comm, sum_smul, mul_sum, smul_sum, smul_smul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by
    simp only [Algebra.smul_def, map_mul]
    ring

/-- The Schur matrix is the product over the places of the one-place Schur matrices. -/
lemma schur_apply_eq_prod (h_fits : FitsRanks n n' κ) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R)
    (i : WeylIndexFamily n' κ) (j : WeylIndexFamily n κ) :
    schur κ z i j =
      ∏ τ : Φ, schur (fun _ : Unit ↦ κ τ) (fun _ : Unit ↦ z τ) (fun _ : Unit ↦ i τ)
        fun _ : Unit ↦ j τ := by
  let M : Matrix (WeylIndexFamily n' κ) (WeylIndexFamily n κ) R := of fun i j ↦
    ∏ τ : Φ, schur (fun _ : Unit ↦ κ τ) (fun _ : Unit ↦ z τ) (fun _ : Unit ↦ i τ)
      fun _ : Unit ↦ j τ
  suffices h : schur κ z = M from congrFun₂ h i j
  refine schur_eq_of_expansion fun i ↦ ?_
  let f (τ : Φ) : (Σ _ : Unit, n τ) → Σ σ : Φ, n σ := fun p ↦ ⟨τ, p.2⟩
  let f' (τ : Φ) : (Σ _ : Unit, n' τ) → Σ σ : Φ, n' σ := fun p ↦ ⟨τ, p.2⟩
  have h_comm (τ : Φ) (p : MatrixPoly (Σ _ : Unit, n' τ) R) :
      rename (Prod.map (f τ) id) (rowSubst (fun _ : Unit ↦ z τ) p) =
        rowSubst z (rename (Prod.map (f' τ) id) p) := by
    have h : (rename (Prod.map (f τ) id)).comp (rowSubst fun _ : Unit ↦ z τ) =
        (rowSubst z).comp (rename (Prod.map (f' τ) id)) :=
      algHom_ext fun ⟨⟨_, b⟩, k⟩ ↦ by
        simp [rowSubst, f, f']
    exact DFunLike.congr_fun h p
  let P (τ : Φ) (U : BasisTableau (n τ) (rankAt n τ) (κ τ)) : MatrixPoly (Σ σ, n σ) R :=
    tableauPoly R (Sigma.mk τ) U.val
  let Dt (τ : Φ) : MatrixPoly (Σ σ, n σ) R :=
    minor R (fun a ↦ (⟨τ, (Fintype.equivFin (n τ)).symm a⟩ : Σ σ, n σ)) ^ schurDetExp n n' κ τ
  have h_place (τ : Φ) :
      ∑ U : BasisTableau (n τ) (rankAt n τ) (κ τ),
          schur (fun _ : Unit ↦ κ τ) (fun _ : Unit ↦ z τ) (fun _ : Unit ↦ i τ) (fun _ ↦ U) •
            (P τ U * Dt τ) =
        rowSubst z (tableauPoly R (Sigma.mk τ) (i τ).val) := by
    have h := congrArg (rename (Prod.map (f τ) id)) (sum_schur_smul_nablaBasis
      (n := fun _ : Unit ↦ n τ) (n' := fun _ : Unit ↦ n' τ) (κ := fun _ : Unit ↦ κ τ)
      (fun _ ↦ h_fits τ) (fun _ : Unit ↦ z τ) fun _ : Unit ↦ i τ)
    have h_b : rename (Prod.map (f' τ) id) (nablaBasis R (fun _ : Unit ↦ n' τ) (fun _ ↦ κ τ)
        fun _ ↦ i τ) = tableauPoly R (Sigma.mk τ) (i τ).val := by
      rw [nablaBasis, Fintype.prod_unique]
      simp only [tableauPoly, map_prod, rename_minor]
      rfl
    have h_a (U : BasisTableau (n τ) (rankAt n τ) (κ τ)) :
        rename (Prod.map (f τ) id) (nablaBasis R (fun _ : Unit ↦ n τ) (fun _ ↦ κ τ) (fun _ ↦ U) *
          detPow R (fun _ : Unit ↦ n τ)
            (schurDetExp (fun _ ↦ n τ) (fun _ ↦ n' τ) fun _ : Unit ↦ κ τ)) = P τ U * Dt τ := by
      rw [map_mul, nablaBasis, detPow, Fintype.prod_unique, Fintype.prod_unique, map_pow,
        rename_minor]
      simp only [tableauPoly, map_prod, rename_minor]
      rfl
    rw [h_comm, h_b, map_sum] at h
    rw [← h, ← (Equiv.funUnique Unit
      (BasisTableau (n τ) (rankAt n τ) (κ τ))).symm.sum_comp]
    exact sum_congr rfl fun U _ ↦ by
      rw [map_smul, ← h_a U]
      rfl
  have h_term (j : WeylIndexFamily n κ) :
      M i j • (nablaBasis R n κ j * detPow R n (schurDetExp n n' κ)) =
        ∏ τ, schur (fun _ : Unit ↦ κ τ) (fun _ : Unit ↦ z τ) (fun _ : Unit ↦ i τ) (fun _ ↦ j τ) •
          (P τ (j τ) * Dt τ) := by
    rw [prod_smul, prod_mul_distrib]
    rfl
  rw [sum_congr rfl fun j _ ↦ h_term j, ← Fintype.prod_sum fun τ U ↦
    schur (fun _ : Unit ↦ κ τ) (fun _ : Unit ↦ z τ) (fun _ : Unit ↦ i τ) (fun _ ↦ U) •
      (P τ U * Dt τ), prod_congr rfl fun τ _ ↦ h_place τ, nablaBasis, map_prod]

/-- Scaling `z_τ` by `t_τ` scales `S(z)` by `∏ t_τ` to the number of boxes. -/
lemma schur_smul (h_fits : FitsRanks n n' κ) (t : Φ → R) (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) :
    (schur κ fun τ : Φ ↦ t τ • z τ) =
      (∏ τ : Φ, t τ ^ ∑ i ∈ range (rankAt n' τ), i * κ τ i) • schur κ z := by
  have h_mul : (fun τ ↦ t τ • z τ) = fun τ ↦ diagonal (fun _ : n' τ ↦ t τ) * z τ :=
    funext fun τ ↦ Matrix.ext fun a b ↦ by
      rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  have h_count (τ : Φ) : (∏ h : Fin (rankAt n' τ), ∏ _j : Fin (κ τ h), ∏ _s : Fin h, t τ) =
      t τ ^ ∑ i ∈ range (rankAt n' τ), i * κ τ i := by
    rw [← Fin.sum_univ_eq_sum_range fun i ↦ i * κ τ i, ← prod_pow_eq_pow_sum]
    exact prod_congr rfl fun h _ ↦ by
      rw [prod_const, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul]
  refine schur_eq_of_expansion fun i ↦ ?_
  rw [h_mul, ← rowSubst_rowSubst,
    rowSubst_diagonal_nablaBasis (n := n') (fun τ (_ : n' τ) ↦ t τ), map_smul,
    prod_congr rfl fun τ _ ↦ h_count τ, ← sum_schur_smul_nablaBasis h_fits z i, smul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [Matrix.smul_apply, smul_eq_mul, mul_smul]

end New

/-! ## Schur representations twisted by determinants -/

/-- The action on the Weyl module of a dominant weight, given as `(κ, e)`: the Schur matrix times
`∏ det(g_τ)^{e_τ}`. -/
noncomputable def New.weylRep {Φ R : Type} [CommRing R] [Fintype Φ] [DecidableEq Φ]
    {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] (κ : Φ → ℕ → ℕ)
    (e : Φ → ℤ) :
    ((τ : Φ) → GL (n τ) R) →* Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R where
  toFun g := (∏ τ : Φ, (g τ).det ^ e τ) • schur κ fun τ : Φ ↦ (g τ : Matrix (n τ) (n τ) R)
  map_one' := by
    have h_det : ∏ τ : Φ, ((1 : (τ : Φ) → GL (n τ) R) τ).det ^ e τ = 1 :=
      Finset.prod_eq_one fun τ _ ↦ by rw [Pi.one_apply, map_one, one_zpow]
    rw [h_det, one_smul]
    exact New.schur_one _ fun _ ↦ rfl
  map_mul' g h := by
    have h_det : ∏ τ : Φ, ((g * h) τ).det ^ e τ =
        (∏ τ : Φ, (g τ).det ^ e τ) * ∏ τ : Φ, (h τ).det ^ e τ := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun τ _ ↦ by rw [Pi.mul_apply, map_mul, mul_zpow]
    have h_mat : (New.schur κ fun τ : Φ ↦ (((g * h) τ : GL (n τ) R) : Matrix (n τ) (n τ) R)) =
        (New.schur κ fun τ : Φ ↦ (g τ : Matrix (n τ) (n τ) R)) *
          New.schur κ fun τ : Φ ↦ (h τ : Matrix (n τ) (n τ) R) :=
      New.schur_mul_left New.FitsRanks.refl (fun τ ↦ (h τ : Matrix (n τ) (n τ) R))
        (fun τ ↦ (g τ : Matrix (n τ) (n τ) R))
    rw [h_det, h_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-! ## Weights of the basis, evaluation vectors, one-row shapes -/

namespace New

variable {Φ : Type}
  {R : Type} [CommRing R] [Fintype Φ]
  {n : Φ → Type} {n' : Φ → Type _}
  {κ : Φ → ℕ → ℕ} [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)]
  [∀ τ : Φ, Fintype (n' τ)] [∀ τ : Φ, DecidableEq (n' τ)]

open MvPolynomial Finset Matrix «GL» Equiv Fintype

/-- The entries of a column of a standard filling are distinct. -/
lemma tableau_col_injective [DecidableEq Φ] (i : WeylIndexFamily n κ) (τ : Φ) (h : Fin (rankAt n τ))
    (j : Fin (κ τ h)) :
    Function.Injective ((i τ).val h j) := by
  intro s s' h_eq
  by_contra h_ne
  -- a repeated row spans no volume
  have h_minor : minor (m := Σ τ : Φ, n τ) ℤ (Sigma.mk τ ∘ (i τ).val h j) = 0 := by
    refine det_zero_of_row_eq h_ne (funext fun b ↦ ?_)
    simp only [of_apply, Function.comp_apply, h_eq]
  refine (linearIndependent_nablaBasis (R := ℤ) (n := n) (κ := κ)).ne_zero i ?_
  exact prod_eq_zero (mem_univ τ) (prod_eq_zero (mem_univ h) (prod_eq_zero (mem_univ j) h_minor))

omit [Fintype Φ] in
/-- The number of entries of the columns of `i τ` that lie in `A`, column by column. -/
private lemma sum_tableauWeight_eq_card (i : WeylIndexFamily n κ) (τ : Φ) (A : Finset (n τ)) :
    ∑ a ∈ A, tableauWeight i τ a =
      ∑ h : Fin (rankAt n τ), ∑ j : Fin (κ τ h), #{s | (i τ).val h j s ∈ A} := by
  simp only [tableauWeight]
  rw [sum_comm]
  refine sum_congr rfl fun h _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_card_fiberwise_eq_card_filter _ _ _

omit [Fintype Φ] in
/-- The total weight is the number of boxes. -/
lemma sum_tableauWeight (i : WeylIndexFamily n κ) (τ : Φ) :
    ∑ a : n τ, tableauWeight i τ a = ∑ h ∈ range (rankAt n τ), h * κ τ h := by
  rw [sum_tableauWeight_eq_card, ← Fin.sum_univ_eq_sum_range fun h ↦ h * κ τ h]
  refine sum_congr rfl fun h _ ↦ ?_
  simp only [mem_univ, filter_true, card_univ, Fintype.card_fin, sum_const, smul_eq_mul, mul_comm]

/-- The weight of a basis vector is dominated by the diagram, and equality forces the short columns
into the set. -/
lemma sum_tableauWeight_le [DecidableEq Φ] (i : WeylIndexFamily n κ) (τ : Φ) (A : Finset (n τ)) :
    -- (a)
    ∑ a ∈ A, tableauWeight i τ a ≤ ∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ ∧
    -- (b)
    (∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ ≤ ∑ a ∈ A, tableauWeight i τ a →
     ∀ (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h),
       (h : ℕ) ≤ #A → (i τ).val h j s ∈ A) := by
  have h_col (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) :
      #{s | (i τ).val h j s ∈ A} ≤ min #A h := by
    refine le_min (card_le_card_of_injOn _ (fun s hs ↦ (mem_filter.mp hs).2)
      (tableau_col_injective i τ h j).injOn) ?_
    exact (card_filter_le _ _).trans_eq (by rw [card_univ, Fintype.card_fin])
  have h_right : ∑ k ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, k⟩ =
      ∑ h : Fin (rankAt n τ), ∑ _j : Fin (κ τ h), min #A h := by
    have h_weight (k : ℕ) : diagramWeight (rankAt n) κ (τ, k) =
        ∑ h : Fin (rankAt n τ), if k < h then κ τ h else 0 := by
      rw [diagramWeight_apply,
        Fin.sum_univ_eq_sum_range (fun h ↦ if k < h then κ τ h else 0), ← sum_filter]
      congr 1
      ext h
      simp only [mem_Ioo, mem_filter, mem_range, and_comm]
    simp only [h_weight]
    rw [sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    have h_set : (range #A).filter (· < (h : ℕ)) = range (min #A h) := by
      ext k
      simp only [mem_filter, mem_range, lt_min_iff]
    rw [← sum_filter, h_set, sum_const, card_range, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, smul_eq_mul, mul_comm]
  have h_le : ∑ h : Fin (rankAt n τ), ∑ j : Fin (κ τ h), #{s | (i τ).val h j s ∈ A} ≤
      ∑ h : Fin (rankAt n τ), ∑ _j : Fin (κ τ h), min #A h :=
    sum_le_sum fun h _ ↦ sum_le_sum fun j _ ↦ h_col h j
  rw [sum_tableauWeight_eq_card, h_right]
  refine ⟨h_le, fun h_ge h j s h_height ↦ ?_⟩
  have h_outer := (sum_eq_sum_iff_of_le fun h _ ↦ sum_le_sum fun j _ ↦ h_col h j).mp
    (le_antisymm h_le h_ge) h (mem_univ h)
  have h_inner := (sum_eq_sum_iff_of_le fun j _ ↦ h_col h j).mp h_outer j (mem_univ j)
  have h_full : #{s | (i τ).val h j s ∈ A} = #(univ : Finset (Fin h)) := by
    rw [h_inner, card_univ, Fintype.card_fin, min_eq_right h_height]
  exact card_filter_eq_iff.mp h_full s (mem_univ s)

omit [Fintype Φ] [∀ τ : Φ, DecidableEq (n τ)] [∀ τ : Φ, Fintype (n' τ)]
  [∀ τ : Φ, DecidableEq (n' τ)] in
/-- `f(z y)` at `y` is `f` at the product array. -/
lemma GL.eval_rowSubst (z : ∀ τ : Φ, Matrix (n' τ) (n τ) R) (y : ((τ : Φ) × n τ) × ℕ → R)
    (f : MatrixPoly ((τ : Φ) × n' τ) R) :
    eval y (rowSubst z f) = eval (fun x : ((τ : Φ) × n' τ) × ℕ ↦
      ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2)) f := by
  have h : (eval y).comp (rowSubst z).toRingHom = eval fun x : ((τ : Φ) × n' τ) × ℕ ↦
      ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun v ↦ ?_
    · have h_C : rowSubst z (C r) = C r := (rowSubst z).commutes r
      change eval y (rowSubst z (C r)) = eval _ (C r)
      rw [h_C, eval_C, eval_C]
    · change eval y (rowSubst z (X v)) = eval _ (X v)
      simp [rowSubst, smul_eval]
  exact DFunLike.congr_fun h f

/-- The Schur matrix moves the evaluation vector at `y` to that at `z y`. -/
lemma schur_mulVec_weylEval [DecidableEq Φ]
    (h_fits : FitsRanks n n' κ) (z : (τ : Φ) → Matrix (n' τ) (n τ) R)
    (y : ((τ : Φ) × n τ) × ℕ → R) :
    (detPow R n (schurDetExp n n' κ)).eval y • schur κ z *ᵥ weylEval n κ y =
      weylEval n' κ fun x : ((τ : Φ) × n' τ) × ℕ ↦
        ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by
  funext i
  have h := congrArg (eval y) (sum_schur_smul_nablaBasis h_fits z i)
  rw [GL.eval_rowSubst, map_sum] at h
  rw [weylEval, ← h, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun j _ ↦ by
    rw [smul_eval, map_mul, weylEval]
    ring

lemma schur_mulVec_weylEval_of_schurDetExp_eq_zero [DecidableEq Φ] (h_fits : FitsRanks n n' κ)
    (h_detExp : schurDetExp n n' κ = 0) (z : (τ : Φ) → Matrix (n' τ) (n τ) R)
    (y : ((τ : Φ) × n τ) × ℕ → R) :
    schur κ z *ᵥ weylEval n κ y =
      weylEval n' κ fun x : ((τ : Φ) × n' τ) × ℕ ↦
        ∑ a : n x.1.fst, z x.1.fst x.1.snd a * y (⟨x.1.fst, a⟩, x.2) := by
  have h := schur_mulVec_weylEval h_fits z y
  rwa [h_detExp, detPow_zero, map_one, one_smul] at h

omit [∀ τ : Φ, DecidableEq (n τ)] in
lemma weylKernel_mem_nablaFamily [DecidableEq Φ] (y : ((τ : Φ) × n τ) × ℕ → R) :
    weylKernel n κ y ∈ nablaFamily R n κ :=
  rowSubst_mem_nabla _ prod_tableauPoly_mem_nabla

/-- The kernel at the permutation array is `1` there. -/
lemma GL.eval_weylKernel_permArray (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ)) :
    (weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))).eval
      (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) =
      (1 : R) := by
  -- the substituted array is the identity matrix
  have h_id (τ : Φ) (a : Fin (rankAt n τ)) (b : ℕ) :
      ∑ d : n τ, (permArray (fun τ a ↦ (e τ a : ℕ)) (⟨τ, d⟩, (a : ℕ)) : R) *
        permArray (fun τ a ↦ (e τ a : ℕ)) (⟨τ, d⟩, b) = if (a : ℕ) = b then 1 else 0 := by
    rw [Finset.sum_eq_single ((e τ).symm a)]
    · simp [permArray]
    · intro d _ hd
      have h_ne : (e τ d : ℕ) ≠ a := fun h ↦ hd ((e τ).eq_symm_apply.mpr (Fin.ext h))
      simp [permArray, h_ne]
    · exact fun h ↦ absurd (mem_univ _) h
  rw [weylKernel, GL.eval_rowSubst, highestPoly, map_prod]
  refine prod_eq_one fun τ _ ↦ ?_
  rw [tableauPoly, map_prod]
  refine prod_eq_one fun h _ ↦ ?_
  rw [map_prod]
  refine prod_eq_one fun j _ ↦ ?_
  rw [eval_minor]
  refine (congrArg det (Matrix.ext fun a b ↦ ?_)).trans det_one
  simp only [of_apply, Function.comp_apply]
  rw [h_id, Matrix.one_apply]
  simp [Fin.val_inj]

/-- If every column of height `k` of `i τ` sits in the first `k` rows, then `b_i` is its value at
the permutation array times the kernel there. -/
lemma nablaBasis_eq_weylEval_smul_weylKernel_of_lt (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ)
    (h_lt : ∀ (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k),
      e τ ((i τ).val k j s) < k) :
    nablaBasis R n κ i =
      (weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i : R) •
        weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) := by
  set y : (Σ τ, n τ) × ℕ → R := permArray fun τ a ↦ (e τ a : ℕ) with hy
  let w (τ : Φ) : Matrix (Fin (rankAt n τ)) (n τ) R := of fun i a ↦ y (⟨τ, a⟩, i.val)
  -- one column: the minor is a multiple of the substituted leading minor
  have h_column (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) :
      minor R (Sigma.mk τ ∘ (i τ).val k j) =
        C (eval y (minor R (Sigma.mk τ ∘ (i τ).val k j))) *
          rowSubst w (minor R fun a : Fin k ↦
            (⟨τ, Fin.castLE k.is_le' a⟩ : Σ τ, Fin (rankAt n τ))) := by
    set J := (i τ).val k j with hJ
    rw [eval_minor, minor, minor, AlgHom.map_det, RingHom.map_det C, ← det_mul]
    congr 1
    ext s b : 1
    have h_s : (e τ (J s) : ℕ) < k := h_lt τ k j s
    simp only [AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, Matrix.mul_apply, map_apply,
      of_apply, rowSubst, aeval_X, Function.comp_apply]
    rw [Finset.sum_eq_single (⟨e τ (J s), h_s⟩ : Fin k), Finset.sum_eq_single (J s)]
    · simp [w, hy, permArray]
    · intro d _ hd
      have h_ne : (e τ d : ℕ) ≠ e τ (J s) := fun h ↦ hd ((e τ).injective (Fin.ext h))
      simp [w, hy, permArray, h_ne]
    · exact fun h ↦ absurd (mem_univ _) h
    · intro t _ ht
      have h_ne : (e τ (J s) : ℕ) ≠ t := fun h ↦ ht (Fin.ext h.symm)
      simp [hy, permArray, h_ne]
    · exact fun h ↦ absurd (mem_univ _) h
  rw [smul_eq_C_mul, weylEval, weylKernel, highestPoly, nablaBasis]
  simp only [tableauPoly, map_prod, ← prod_mul_distrib]
  exact prod_congr rfl fun τ _ ↦ prod_congr rfl fun k _ ↦ prod_congr rfl fun j _ ↦ h_column τ k j

/-- If some entry lies too low, the minor has a zero row at the permutation array. -/
lemma weylEval_permArray_eq_zero_of_le (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ) (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k)
    (h_le : k ≤ e τ ((i τ).val k j s)) :
    weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i = (0 : R) := by
  have h_minor : eval (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))
      (minor (m := Σ τ : Φ, n τ) R (Sigma.mk τ ∘ (i τ).val k j)) = 0 := by
    rw [eval_minor]
    refine det_eq_zero_of_row_eq_zero s fun b ↦ ?_
    have h_ne : (e τ ((i τ).val k j s) : ℕ) ≠ b := by
      have h1 : (k : ℕ) ≤ e τ ((i τ).val k j s) := h_le
      have h2 := b.isLt
      omega
    simp [permArray, h_ne]
  rw [weylEval, nablaBasis, map_prod]
  refine prod_eq_zero (mem_univ τ) ?_
  rw [tableauPoly, map_prod]
  refine prod_eq_zero (mem_univ k) ?_
  rw [map_prod]
  exact prod_eq_zero (mem_univ j) h_minor

/-- A linear form that sees only basis vectors of highest weight is determined by its value on the
kernel. -/
lemma map_nablaBasis_eq_map_weylKernel_mul_weylEval [DecidableEq Φ]
    (e : ∀ τ : Φ, n τ ≃ Fin (rankAt n τ))
    (i : WeylIndexFamily n κ) (φ : MatrixPoly (Σ τ : Φ, n τ) R →ₗ[R] R)
    (h_wt :
      φ (nablaBasis R n κ i) ≠ 0 →
      ∀ (τ : Φ) (a : n τ), diagramWeight (rankAt n) κ (τ, e τ a) ≤ tableauWeight i τ a) :
    φ (nablaBasis R n κ i) =
      φ (weylKernel n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ))) *
        weylEval n κ (permArray fun (τ : Φ) (a : n τ) ↦ (e τ a : ℕ)) i := by
  by_cases h_lt : ∀ (τ : Φ) (k : Fin (rankAt n τ)) (j : Fin (κ τ k)) (s : Fin k),
      e τ ((i τ).val k j s) < k
  · conv_lhs => rw [nablaBasis_eq_weylEval_smul_weylKernel_of_lt (R := R) e i h_lt]
    rw [map_smul, smul_eq_mul, mul_comm]
  simp only [not_forall, not_lt] at h_lt
  obtain ⟨τ, k, j, s, h_le⟩ := h_lt
  rw [weylEval_permArray_eq_zero_of_le e i τ k j s h_le, mul_zero]
  by_contra h_ne
  -- the first `k` rows attain the bound, so the column lies in them
  let A : Finset (n τ) := univ.filter fun a ↦ e τ a < k
  have h_A : A = univ.map ⟨fun l : Fin k ↦ (e τ).symm (Fin.castLE k.is_le' l),
      (e τ).symm.injective.comp (Fin.castLE_injective _)⟩ := by
    ext a
    simp only [A, mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    refine ⟨fun ha ↦ ⟨⟨e τ a, ha⟩, ?_⟩, fun ⟨l, hl⟩ ↦ ?_⟩
    · exact (e τ).symm_apply_eq.mpr (Fin.ext rfl)
    · rw [← hl, (e τ).apply_symm_apply]
      exact l.isLt
  have h_card : #A = k := by rw [h_A, card_map, card_univ, Fintype.card_fin]
  have h_ge : ∑ l ∈ range #A, diagramWeight (rankAt n) κ ⟨τ, l⟩ ≤ ∑ a ∈ A, tableauWeight i τ a := by
    rw [h_card, ← Fin.sum_univ_eq_sum_range fun l ↦ diagramWeight (rankAt n) κ (τ, l), h_A, sum_map]
    refine sum_le_sum fun l _ ↦ ?_
    have h := h_wt h_ne τ ((e τ).symm (Fin.castLE k.is_le' l))
    rwa [(e τ).apply_symm_apply] at h
  have h_mem := (sum_tableauWeight_le i τ A).2 h_ge k j s h_card.ge
  exact h_le.not_gt (mem_filter.mp h_mem).2

/-- For a one-row shape of length `a` the basis consists of the monomials of degree `a`, and the
Schur matrix is a symmetric power. -/
lemma exists_equiv_schur_one_row_eq_symPowMatrix {a : ℕ} {m σ : Type} [Fintype m] [DecidableEq m]
    [Fintype σ] [DecidableEq σ] {k : ℕ → ℕ} (q : σ ≃ m) (h_card : 1 < Fintype.card m)
    (h_k_eq : ∀ i : ℕ, i > 0 → i < Fintype.card m → k i = if i = 1 then a else 0) :
    ∃ φ : WeylIndexFamily (fun _ : Unit ↦ m) (fun () ↦ k) ≃ Monomials σ a,
      ∀ (c : ℂ) (z : Matrix m m ℂ) (i j : WeylIndexFamily (fun _ : Unit ↦ m) fun _ : Unit ↦ k),
        c ^ a * schur (fun () ↦ k) (fun _ ↦ z) i j =
          symPowMatrix a (c • zᵀ.submatrix q q) (φ j) (φ i) := by
  classical
  have h_k1 : k 1 = a := by simpa using h_k_eq 1 one_pos h_card
  have h_size : ∑ h ∈ range (Fintype.card m), h * k h = a := by
    rw [Finset.sum_eq_single 1]
    · rw [one_mul, h_k1]
    · intro h hh h1
      rcases Nat.eq_zero_or_pos h with h0 | h0
      · rw [h0, zero_mul]
      · rw [h_k_eq h h0 (mem_range.mp hh), if_neg h1, mul_zero]
    · exact fun h ↦ absurd (mem_range.mpr h_card) h
  have h_low (h : Fin (Fintype.card m)) (j : Fin (k h)) : (h : ℕ) ≤ 1 := by
    by_contra h_gt
    have h0 : k h = 0 := by rw [h_k_eq h (by omega) h.isLt, if_neg (by omega)]
    exact absurd j.isLt (by omega)
  let f : σ → ((_ : Unit) × m) × ℕ := fun b ↦ (⟨(), q b⟩, 0)
  have hf : Function.Injective f := fun b b' h ↦
    q.injective (congrArg (fun p : ((_ : Unit) × m) × ℕ ↦ p.1.2) h)
  -- the exponent of a filling counts its entries
  let expo (U : Tableau m (Fintype.card m) k) : σ →₀ ℕ :=
    ∑ h, ∑ j, ∑ s, Finsupp.single (q.symm (U h j s)) 1
  have h_deg (U : Tableau m (Fintype.card m) k) : (expo U).degree = a := by
    simp only [expo, map_sum, Finsupp.degree_single, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    rw [← h_size, ← Fin.sum_univ_eq_sum_range fun h ↦ h * k h]
    exact sum_congr rfl fun h _ ↦ mul_comm _ _
  have h_tab (U : Tableau m (Fintype.card m) k) :
      tableauPoly ℂ (Sigma.mk ()) U = rename f (monomial (expo U) 1) := by
    have h_minor (h : Fin (Fintype.card m)) (j : Fin (k h)) :
        minor ℂ (Sigma.mk () ∘ U h j) = ∏ s, rename f (X (q.symm (U h j s))) := by
      have h_sub : Subsingleton (Fin h) := Fin.subsingleton_iff_le_one.mpr (h_low h j)
      rw [minor, det_of_isUpperTriangular]
      · refine prod_congr rfl fun s _ ↦ ?_
        have h_s : (s : ℕ) = 0 := by
          have := s.isLt
          have := h_low h j
          omega
        rw [rename_X]
        simp only [of_apply, Function.comp_apply, f, h_s, q.apply_symm_apply]
      · intro s t h_lt
        exact absurd (Subsingleton.elim t s) (ne_of_lt h_lt)
    rw [tableauPoly, prod_congr rfl fun h _ ↦ prod_congr rfl fun j _ ↦ h_minor h j]
    simp only [expo, monomial_sum_one, map_prod]
    rfl
  have h_nb (i : WeylIndexFamily (fun _ : Unit ↦ m) fun () ↦ k) :
      nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i = rename f (monomial (expo (i ()).val) 1) := by
    rw [nablaBasis, Fintype.prod_unique]
    exact h_tab _
  let φ (i : WeylIndexFamily (fun _ : Unit ↦ m) fun () ↦ k) : Monomials σ a :=
    ⟨expo (i ()).val, Finset.mem_finsuppAntidiag.mpr
      ⟨by rw [← Finsupp.degree_eq_sum]; exact h_deg _, subset_univ _⟩⟩
  have h_inj : Function.Injective φ := fun i j h_eq ↦ by
    have h_exp : expo (i ()).val = expo (j ()).val := congrArg Subtype.val h_eq
    exact (linearIndependent_nablaBasis (R := ℂ) (n := fun _ : Unit ↦ m)
      (κ := fun () ↦ k)).injective (by rw [h_nb, h_nb, h_exp])
  have h_surj : Function.Surjective φ := by
    rintro ⟨d, hd⟩
    have h_sum_d : ∑ b, d b = a := (Finset.mem_finsuppAntidiag.mp hd).1
    have h_m : Nonempty m := Fintype.card_pos_iff.mp (by omega)
    -- a filling with exponent `d`: list each `b` with multiplicity `d b` in the columns
    have h_card_sigma : Fintype.card (Σ b : σ, Fin (d b)) = a := by
      simp only [Fintype.card_sigma, Fintype.card_fin, h_sum_d]
    let E : Fin a ≃ Σ b : σ, Fin (d b) := (Fintype.equivFinOfCardEq h_card_sigma).symm
    let U : Tableau m (Fintype.card m) k := fun _ j _ ↦
      if hj : (j : ℕ) < a then q (E ⟨j, hj⟩).1 else Classical.arbitrary m
    have h_U : expo U = d := by
      have h_one : expo U = ∑ j : Fin a, Finsupp.single (E j).1 1 := by
        simp only [expo]
        rw [Finset.sum_eq_single (⟨1, h_card⟩ : Fin (Fintype.card m))]
        · rw [← (finCongr h_k1).symm.sum_comp]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [Fintype.sum_unique]
          have h_j : (((finCongr h_k1).symm j : Fin (k 1)) : ℕ) < a := j.isLt
          simp only [U, dif_pos h_j, q.symm_apply_apply]
          rfl
        · intro h _ h1
          refine sum_eq_zero fun j _ ↦ ?_
          have h_h : (h : ℕ) = 0 := by
            have := h_low h j
            have : (h : ℕ) ≠ 1 := fun h' ↦ h1 (Fin.ext h')
            omega
          have : IsEmpty (Fin h) := by
            rw [h_h]
            infer_instance
          exact Fintype.sum_empty _
        · exact fun h ↦ absurd (mem_univ _) h
      rw [h_one, E.sum_comp fun x : Σ b : σ, Fin (d b) ↦ Finsupp.single x.1 1, Fintype.sum_sigma]
      simp only [sum_const, card_univ, Fintype.card_fin, Finsupp.smul_single, smul_eq_mul, mul_one]
      exact Finsupp.univ_sum_single d
    -- its minor product is a combination of the basis monomials
    obtain ⟨c, hc⟩ := exists_sum_basisTableau_smul_eq (k := k) ℂ U
    have h_eq : (monomial d 1 : MvPolynomial σ ℂ) = ∑ T, c T • monomial (expo T.val) 1 := by
      apply rename_injective f hf
      have h_id (T : Tableau m (Fintype.card m) k) :
          rename f (monomial (expo T) (1 : ℂ)) =
            rename (Prod.map (Sigma.mk ()) id) (tableauPoly ℂ id T) := by
        rw [← h_tab]
        exact tableauPoly_sigmaMk (n := fun _ : Unit ↦ m) () T
      rw [← h_U, map_sum]
      simp only [map_smul, h_id, ← hc, map_sum]
    by_contra h_miss
    have h_coeff := congrArg (fun p : MvPolynomial σ ℂ ↦ p.coeff d) h_eq
    have h_zero : ∀ T : BasisTableau m (Fintype.card m) k,
        (c T • monomial (expo T.val) (1 : ℂ)).coeff d = 0 := fun T ↦ by
      rw [coeff_smul, coeff_monomial, if_neg, smul_zero]
      exact fun h ↦ h_miss ⟨fun _ ↦ T, Subtype.ext h⟩
    rw [coeff_monomial, if_pos rfl, MvPolynomial.coeff_sum, sum_eq_zero fun T _ ↦ h_zero T]
      at h_coeff
    exact one_ne_zero h_coeff
  have h_bij : Function.Bijective φ := ⟨h_inj, h_surj⟩
  refine ⟨.ofBijective φ h_bij, fun c z i j ↦ ?_⟩
  have h_scalar : c ^ a * schur (fun () ↦ k) (fun _ ↦ z) i j =
      schur (fun () ↦ k) (fun _ : Unit ↦ c • z) i j := by
    have h := schur_smul (n := fun _ : Unit ↦ m) (n' := fun _ : Unit ↦ m) (κ := fun () ↦ k)
      FitsRanks.refl (fun _ ↦ c) fun _ ↦ z
    rw [h, Fintype.prod_unique, Matrix.smul_apply, smul_eq_mul]
    exact congrArg (c ^ · * _) h_size.symm
  rw [h_scalar]
  set A : Matrix σ σ ℂ := c • zᵀ.submatrix q q with hA
  have h_schur : schur (fun () ↦ k) (fun _ : Unit ↦ c • z) =
      of fun i j ↦ symPowMatrix a A (φ j) (φ i) := by
    refine schur_eq_of_expansion fun i ↦ ?_
    have h_sub (p : MvPolynomial σ ℂ) :
        rowSubst (n := fun _ : Unit ↦ m) (n' := fun _ : Unit ↦ m) (fun _ ↦ c • z) (rename f p) =
          rename f (linSubst A p) := by
      have h : (rowSubst (n := fun _ : Unit ↦ m) (n' := fun _ : Unit ↦ m)
            fun _ ↦ c • z).comp (rename f) = (rename f).comp (linSubst A) := by
        refine algHom_ext fun b ↦ ?_
        simp only [AlgHom.comp_apply, rename_X, rowSubst, linSubst, aeval_X, map_sum, map_smul, f]
        exact (q.sum_comp fun d ↦ (c • z) (q b) d • X ((⟨(), d⟩ : Σ _ : Unit, m), 0)).symm
      exact DFunLike.congr_fun h p
    have h_expand := sum_monomials_eq_of_isHomogeneous ((φ i).isHomogeneous_linSubst A)
    have h_i : nablaBasis ℂ (fun _ ↦ m) (fun () ↦ k) i = rename f (monomial (φ i).1 1) := h_nb i
    rw [h_i, h_sub]
    conv_rhs => rw [← h_expand]
    rw [map_sum, ← h_bij.sum_comp]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [schurDetExp_self, detPow_zero, mul_one, h_nb j, map_smul (rename f)]
    rfl
  exact congrFun₂ h_schur i j

end New

/-! ## Continuity of Schur matrices -/

/-- Over a topological ring the Schur matrix is continuous: its entries are polynomials. -/
@[fun_prop]
lemma New.continuous_schur {Φ : Type} {n : Φ → Type} {κ : Φ → ℕ → ℕ} {R : Type} [Fintype Φ]
    [DecidableEq Φ] [∀ τ : Φ, Fintype (n τ)] [∀ τ : Φ, DecidableEq (n τ)] [CommRing R]
    [TopologicalSpace R] [IsTopologicalRing R] :
    Continuous (schur κ : (∀ τ : Φ, Matrix (n τ) (n τ) R) →
      Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) R) := by
  refine continuous_matrix fun i j ↦ ?_
  have h_eval (g : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
      schur κ g i j = GL.evalMatrix g (schur κ (GL.genericMatrixAt R n) i j) := by
    rw [map_schur FitsRanks.refl (GL.genericMatrixAt R n) (GL.evalMatrix g)]
    refine congrFun₂ (congrArg (schur κ) (funext fun τ ↦ ?_)) i j
    exact (GL.genericMatrixAt_map_evalMatrix g τ).symm
  simp only [h_eval]
  exact (MvPolynomial.continuous_eval _).comp (continuous_pi fun x ↦
    (continuous_apply x.2.2).comp ((continuous_apply x.2.1).comp (continuous_apply x.1)))
