import Lib.GLn.SchurModule.Basic

/-!
# A basis of minor products for the semi-invariants, by top-order asymptotics in one row

`New.nabla R c l` for the weight of a family of coloured columns has a basis of products of minors
independent of the ring `R`. Induction on the number of rows: expand in one row `x` and keep the
leading monomial (the dominant term when the entries of row `x` are scaled with widely separated
rates). The leading exponent is bounded by a degree count for a column shear; the leading
coefficient is again a semi-invariant; bordering minors by the row `x` realises every allowed
exponent. Independence is triangular elimination, and the same induction gives the character.
-/

noncomputable section

/-! ## Leading terms of products of minors and bordering -/

section Bordering

open MvPolynomial Finset MonomialOrder Finsupp Matrix Fin

namespace New.GL

variable {Φ J m R ι : Type} [DecidableEq m] [CommRing R]
  {F : ι → MvPolynomial ℕ R} {δ : ι → ℕ →₀ ℕ} {G : ι → R} {t : Finset ι} {γ : ℕ →₀ ℕ} {a : R}

/-! ### Leading terms -/

/-- The lexicographic monomial order on variables indexed by ℕ that compares exponents at the
highest index first, so that x₀ ≺ x₁ ≺ …. -/
def columnOrder : MonomialOrder ℕ := lex (σ := ℕᵒᵈ)

/-- If the exponents `γ` and `δ` agree in the columns beyond `i` and `γ i < δ i`, then `γ` is
below `δ` in `New.GL.columnOrder`. -/
lemma columnOrder_lt_of_eq_above {γ : ℕ →₀ ℕ} (i : ℕ) (δ : ℕ →₀ ℕ) (h_eq : ∀ j > i, γ j = δ j)
    (h_lt : γ i < δ i) : γ ≺[columnOrder] δ :=
  ⟨OrderDual.toDual i, h_eq, h_lt⟩

/-- No monomial of F exceeds x^γ in the order `New.GL.columnOrder`, and the coefficient of x^γ in F
is G (G = 0 is allowed). -/
abbrev HasLeadingTerm (F : MvPolynomial ℕ R) (γ : ℕ →₀ ℕ) (G : R) : Prop :=
  columnOrder.degree F ≼[columnOrder] γ ∧ F.coeff γ = G

lemma HasLeadingTerm.degree_le {F : MvPolynomial ℕ R} (hF : HasLeadingTerm F γ a) :
    columnOrder.degree F ≼[columnOrder] γ :=
  And.left hF

lemma HasLeadingTerm.coeff_eq {F : MvPolynomial ℕ R} (hF : HasLeadingTerm F γ a) :
    F.coeff γ = a :=
  And.right hF

/-- Leading terms multiply. -/
lemma HasLeadingTerm.mul {F F' : MvPolynomial ℕ R} {γ' : ℕ →₀ ℕ} {a' : R}
    (hF : HasLeadingTerm F γ a) (hF' : HasLeadingTerm F' γ' a') :
    HasLeadingTerm (F * F') (γ + γ') (a * a') := by
  refine ⟨degree_mul_le.trans ?_, ?_⟩
  · rw [map_add, map_add]
    exact add_le_add hF.degree_le hF'.degree_le
  · rw [← hF.coeff_eq, ← hF'.coeff_eq]
    exact coeff_mul_of_add_of_degree_le hF.degree_le hF'.degree_le

lemma HasLeadingTerm.of_monomial : HasLeadingTerm (monomial γ a) γ a := by
  classical
  exact ⟨degree_monomial_le a, by rw [coeff_monomial, if_pos rfl]⟩

/-- Leading terms of finite products. -/
lemma HasLeadingTerm.prod (h_lead : ∀ i : ι, HasLeadingTerm (F i) (δ i) (G i)) :
    HasLeadingTerm (∏ i ∈ t, F i) (∑ i ∈ t, δ i) (∏ i ∈ t, G i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h_one : HasLeadingTerm (monomial (0 : ℕ →₀ ℕ) (1 : R)) 0 1 := HasLeadingTerm.of_monomial
    rwa [prod_empty, sum_empty, prod_empty]
  | insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, prod_insert hi]
    exact (h_lead i).mul ih

/-- A dominant summand gives the leading term of a sum. -/
lemma HasLeadingTerm.sum (h_lead : ∀ i : ι, HasLeadingTerm (F i) (δ i) (G i)) (j : ι)
    (h_lt : ∀ i ∈ t, i ≠ j → δ i ≺[columnOrder] δ j) (h_notMem : j ∉ t → G j = 0) :
    HasLeadingTerm (∑ i ∈ t, F i) (δ j) (G j) := by
  have h_zero (i : ι) (hi : i ∈ t) (hij : i ≠ j) (d : ℕ →₀ ℕ)
      (hd : columnOrder.toSyn (δ j) ≤ columnOrder.toSyn d) : (F i).coeff d = 0 :=
    coeff_eq_zero_of_lt (((h_lead i).degree_le.trans_lt (h_lt i hi hij)).trans_le hd)
  refine ⟨degree_le_iff.mpr fun d hd ↦ not_lt.mp fun h_above ↦ ?_, ?_⟩
  · refine MvPolynomial.mem_support_iff.mp hd ?_
    rw [coeff_sum]
    refine sum_eq_zero fun i hi ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · exact coeff_eq_zero_of_lt ((h_lead i).degree_le.trans_lt h_above)
    · exact h_zero i hi hij d h_above.le
  · rw [coeff_sum, sum_eq_single j (fun i hi hij ↦ h_zero i hi hij _ le_rfl)
      fun hj ↦ (h_lead j).coeff_eq.trans (h_notMem hj)]
    exact (h_lead j).coeff_eq

/-- If each `u j` has leading term `b j · x_j`, then `∏ u j ^ n j` has leading term
`∏ b j ^ n j · x^n`. -/
lemma HasLeadingTerm.finsuppProd_pow {u : ℕ → MvPolynomial ℕ R} {b : ℕ → R}
    (hu_lead : ∀ j : ℕ, HasLeadingTerm (u j) (Finsupp.single j 1) (b j)) (n : ℕ →₀ ℕ) :
    HasLeadingTerm (n.prod fun j e : ℕ ↦ u j ^ e) n (n.prod fun j e : ℕ ↦ b j ^ e) := by
  have h_pow (j : ℕ) : HasLeadingTerm (u j ^ n j) (Finsupp.single j (n j)) (b j ^ n j) := by
    have h := HasLeadingTerm.prod (t := range (n j)) (F := fun _ ↦ u j)
      (δ := fun _ ↦ Finsupp.single j 1) (G := fun _ ↦ b j) fun _ ↦ hu_lead j
    rwa [Finset.prod_const, Finset.sum_const, Finset.prod_const, card_range, Finsupp.smul_single, smul_eq_mul,
      mul_one] at h
  have h := HasLeadingTerm.prod (t := n.support) (F := fun j ↦ u j ^ n j)
    (δ := fun j ↦ Finsupp.single j (n j)) (G := fun j ↦ b j ^ n j) h_pow
  rwa [show ∑ j ∈ n.support, Finsupp.single j (n j) = n from n.sum_single] at h

variable [Fintype J] {c : m → Φ} {τ : J → Φ} {h : J → ℕ} {x : m} (l : ℕ →₀ ℕ)

/-! ### Columns, fillings and products of minors -/

/-- For a row x, the R-algebra isomorphism writing a polynomial in the y_{a,i} as a polynomial
in the y_{x,i}, i ∈ ℕ, over the polynomials in the other rows. -/
def rowExpansion (x : m) : MatrixPoly m R ≃ₐ[R] MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R) :=
  -- split the variables into those of row `x` and the others
  (renameEquiv R (((Equiv.optionSubtypeNe x).symm.prodCongr 1).trans optionProdEquiv)).trans
    (sumAlgEquiv R ℕ ({a // a ≠ x} × ℕ))

/-- The exponents `γ` with `γ i ≤ l i - l (i + 1)` (truncated subtraction) for all `i`. For
antitone `l` these are the `γ ≤ l` such that `l - γ` interlaces `l`. -/
def interlacing : Finset (ℕ →₀ ℕ) := Icc 0 (l - l.comapDomain Nat.succ (by simp))

lemma mem_interlacing_iff {γ : ℕ →₀ ℕ} : γ ∈ interlacing l ↔ ∀ i : ℕ, γ i ≤ l i - l (i + 1) := by
  rw [interlacing, mem_Icc, and_iff_right (show (0 : ℕ →₀ ℕ) ≤ γ from fun _ ↦ Nat.zero_le _),
    Finsupp.le_def]
  exact forall_congr' fun i ↦ by rw [Finsupp.tsub_apply, Finsupp.comapDomain_apply]

/-- For finitely many columns j with colour τ_j and height h_j, the weight whose value at (τ,i)
counts the columns of colour τ with height exceeding i. -/
def columnWeight (τ : J → Φ) (h : J → ℕ) : Φ × ℕ →₀ ℕ :=
  ∑ j : J, ∑ i ∈ range (h j), Finsupp.single ((τ j : Φ), i) 1

/-- The type of assignments giving each column j an h_j-tuple of rows, all of colour τ_j. -/
abbrev ColouredTableau (c : m → Φ) (τ : J → Φ) (h : J → ℕ) : Type :=
  ∀ j : J, Fin (h j) → {a // c a = τ j}

variable (S : Type) [CommRing S] (I : ColouredTableau c τ h)

/-- For a coloured column filling I, the polynomial over S that is the product over columns j of
the minor with rows I_j on the first h_j columns. -/
def minorProduct : MatrixPoly m S := ∏ j : J, minor S fun s ↦ (I j s).1

private lemma columnWeight_apply [DecidableEq Φ] (τ : J → Φ) (h : J → ℕ) (t : Φ) (i : ℕ) :
    columnWeight τ h (t, i) = #{j : J | τ j = t ∧ i < h j} := by
  rw [columnWeight, Finsupp.finsetSum_apply, card_filter]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Finsupp.finsetSum_apply]
  by_cases ht : τ j = t
  · simp [Finsupp.single_apply, ht, Finset.sum_ite_eq']
  · simp [Finsupp.single_apply, ht]

/-- The weight `New.diagramWeight N κ` is the column weight of the family having `κ τ h` columns of
colour `τ` and height `h`. -/
lemma diagramWeight_eq_columnWeight [Fintype Φ] (N : Φ → ℕ) (κ : Φ → ℕ → ℕ) :
    diagramWeight N κ =
      columnWeight (fun j : Σ τ : Φ, Σ h : Fin (N τ), Fin (κ τ h) ↦ j.fst)
        fun j : Σ τ : Φ, Σ h : Fin (N τ), Fin (κ τ h) ↦ (j.snd.fst : ℕ) := by
  rw [diagramWeight, columnWeight, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range fun h ↦ κ τ h • ∑ i ∈ range h,
    Finsupp.single (τ, i) 1]
  exact Finset.sum_congr rfl fun h _ ↦ by
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

omit [DecidableEq m] in
/-- The product of the minors of a coloured filling is a semi-invariant of the column weight. -/
lemma minorProduct_mem_nabla : minorProduct R I ∈ nabla R c (columnWeight τ h) :=
  SetLike.prod_mem_graded _ _ _ fun j _ ↦ minor_mem_nabla fun s ↦ (I j s).property

private lemma rowExpansion_X_self (j : ℕ) : rowExpansion x (X (x, j) : MatrixPoly m R) = X j := by
  simp [rowExpansion, renameEquiv_apply, rename_X, sumAlgEquiv_X_inl,
    Equiv.optionSubtypeNe_symm_self]

private lemma rowExpansion_X_of_ne (z : {a : m // a ≠ x}) (j : ℕ) :
    rowExpansion x (X (z.1, j) : MatrixPoly m R) = C (X (z, j)) := by
  simp [rowExpansion, renameEquiv_apply, rename_X, sumAlgEquiv_X_inr,
    Equiv.optionSubtypeNe_symm_of_ne z.2]

/-- A minor that avoids the row `x` is a constant of the expansion in that row. -/
private lemma rowExpansion_minor_of_ne {h : ℕ} (I : Fin h → {a : m // a ≠ x}) :
    rowExpansion x (minor R fun s ↦ (I s).val) = C (minor R I) := by
  rw [minor, minor, AlgEquiv.map_det, RingHom.map_det]
  congr 1
  ext a b : 1
  simp [rowExpansion_X_of_ne]

/-- Bordering one minor: append the row `x` to `k` other rows if `e = 1`. In the variables of row
`x` the new minor has leading term `X k ^ e` times the old one. -/
lemma hasLeadingTerm_rowExpansion_minor_border {k e : ℕ} (I : Fin k → {a : m // a ≠ x})
    (he_le_one : e ≤ 1) :
    HasLeadingTerm
      (rowExpansion x (minor S fun s : Fin (k + e) ↦ if hs : s < k then (I ⟨s, hs⟩).val else x))
      (Finsupp.single k e) (minor S I) := by
  obtain rfl | rfl : e = 0 ∨ e = 1 := by omega
  · have h_rows : (fun s : Fin (k + 0) ↦ if hs : (s : ℕ) < k then (I ⟨s, hs⟩).val else x) =
        fun s : Fin k ↦ (I s).val :=
      funext fun s : Fin k ↦ dif_pos s.isLt
    rw [h_rows, Finsupp.single_zero]
    have h_const : HasLeadingTerm (C (minor S I) : MvPolynomial ℕ _) 0 (minor S I) := HasLeadingTerm.of_monomial
    rwa [← rowExpansion_minor_of_ne] at h_const
  · set K : Fin (k + 1) → m := fun s ↦ if hs : (s : ℕ) < k then (I ⟨s, hs⟩).val else x with hK
    have hK_last : K (last k) = x := dif_neg (by simp)
    have hK_cast (a : Fin k) : K a.castSucc = (I a).val := dif_pos a.isLt
    -- the cofactor of the entry of the new row in column `b`
    let cof (b : Fin (k + 1)) : MatrixPoly {a // a ≠ x} S :=
      (-1) ^ (k + b.val) * det (of fun (a s : Fin k) ↦ X (I a, (b.succAbove s).val))
    let N : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} S)) :=
      of fun a b ↦ rowExpansion x (X (K a, (b : ℕ)))
    have h_N : rowExpansion x (minor S K) = N.det := by
      rw [minor, AlgEquiv.map_det]
      rfl
    have h_expand : rowExpansion x (minor S K) =
        ∑ b : Fin (k + 1), monomial (Finsupp.single b.val 1) (cof b) := by
      rw [h_N, det_succ_row N (last k)]
      refine sum_congr rfl fun b _ ↦ ?_
      have h_entry : N (last k) b = X (b : ℕ) := by
        simp only [N, of_apply, hK_last, rowExpansion_X_self]
      have h_minor : (N.submatrix (last k).succAbove b.succAbove).det =
          C (det (of fun (a s : Fin k) ↦ X (R := S) (I a, (b.succAbove s).val))) := by
        rw [RingHom.map_det]
        congr 1
        ext a s : 1
        simp only [N, submatrix_apply, of_apply, succAbove_last, hK_cast, rowExpansion_X_of_ne,
          RingHom.mapMatrix_apply, map_apply]
      have h_mono : monomial (Finsupp.single b.val 1) (cof b) = C (cof b) * X (b : ℕ) := by
        rw [X, C_mul_monomial, mul_one]
      rw [h_entry, h_minor, h_mono, val_last]
      simp only [cof, map_mul, map_pow, map_neg, map_one]
      ring
    have h_last : cof (last k) = minor S I := by
      have h_sign : ((-1 : MatrixPoly {a // a ≠ x} S)) ^ (k + k) = 1 :=
        Even.neg_one_pow ⟨k, rfl⟩
      simp only [cof, val_last, h_sign, one_mul, succAbove_last, val_castSucc]
      rfl
    rw [h_expand, ← h_last]
    refine HasLeadingTerm.sum (F := fun b : Fin (k + 1) ↦ monomial (Finsupp.single b.val 1) (cof b))
      (δ := fun b : Fin (k + 1) ↦ Finsupp.single b.val 1) (G := cof) (fun _ ↦ HasLeadingTerm.of_monomial) (last k)
      (fun b _ hb ↦ ?_) (fun h ↦ absurd (mem_univ _) h)
    have h_lt : (b : ℕ) < k := val_lt_last hb
    refine columnOrder_lt_of_eq_above k _ (fun j hj ↦ ?_) ?_
    · rw [Finsupp.single_eq_of_ne (by simp; omega), Finsupp.single_eq_of_ne (by simp; omega)]
    · rw [Finsupp.single_eq_of_ne (by simp; omega), val_last, Finsupp.single_eq_same]
      exact Nat.one_pos

/-- Bordering. For `γ` in `interlacing` of the weight at the colour of the row `x` there are heights
`k` whose column weight is that of `h` minus `γ`, and every filling `I` of heights `k` avoiding `x`
lifts to a filling `K` of heights `h` whose minor product has leading term `X ^ γ` times that of
`I`, and whose entries are those of `I` together with `degree γ` copies of `x`. -/
lemma exists_bordering (h : J → ℕ) (hγ : γ ∈ interlacing ((columnWeight τ h).curry (c x))) :
    ∃ k : J → ℕ,
      -- (a)
      columnWeight τ h = γ.mapDomain (fun i : ℕ ↦ (c x, i)) + columnWeight τ k ∧
      -- every filling `I` of heights `k` that avoids `x` has a lift `K` of heights `h` such that
      ∀ I : ColouredTableau (c ∘ ((↑) : {a : m // a ≠ x} → m)) τ k, ∃ K : ColouredTableau c τ h,
        -- (b)
        (∀ (R : Type) [CommRing R],
          HasLeadingTerm (rowExpansion x (minorProduct R K)) γ (minorProduct R I)) ∧
        -- (c)
        ∀ y : m → ℂ,
          ∏ j : J, ∏ s : Fin (h j), y (K j s) =
            y x ^ Finsupp.degree γ * ∏ j : J, ∏ s : Fin (k j), y (I j s) := by
  classical
  -- the columns of the colour of `x` and height exactly `i + 1`: there are at least `γ i`
  let T (i : ℕ) : Finset J := {j : J | τ j = c x ∧ h j = i + 1}
  have h_card (i : ℕ) : γ i ≤ #(T i) := by
    have h_split : #{j : J | τ j = c x ∧ i < h j} =
        #(T i) + #{j : J | τ j = c x ∧ i + 1 < h j} := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext j
        simp only [T, mem_union, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          rcases (show h j = i + 1 ∨ i + 1 < h j by omega) with h3 | h3
          exacts [.inl ⟨h1, h3⟩, .inr ⟨h1, h3⟩]
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
      · refine disjoint_left.mpr fun j h1 h2 ↦ ?_
        simp only [T, mem_filter, mem_univ, true_and] at h1 h2
        omega
    have h_le := (mem_interlacing_iff _).mp hγ i
    rw [Finsupp.curry_apply, Finsupp.curry_apply, columnWeight_apply, columnWeight_apply,
      h_split] at h_le
    omega
  choose S hS_sub hS_card using fun i ↦ exists_subset_card_eq (h_card i)
  have h_mem {i : ℕ} {j : J} (hj : j ∈ S i) : τ j = c x ∧ h j = i + 1 := by
    simpa only [T, mem_filter, mem_univ, true_and] using hS_sub i hj
  have h_mem_iff (i : ℕ) (j : J) : j ∈ S i ↔ j ∈ S (h j - 1) ∧ h j - 1 = i := by
    constructor
    · intro hj
      have hi : h j - 1 = i := by rw [(h_mem hj).2]; omega
      exact ⟨hi.symm ▸ hj, hi⟩
    · rintro ⟨hj, rfl⟩
      exact hj
  -- the chosen columns are shortened by one
  let e (j : J) : ℕ := if j ∈ S (h j - 1) then 1 else 0
  let k (j : J) : ℕ := h j - e j
  have h_e_le (j : J) : e j ≤ 1 := by
    dsimp only [e]
    split_ifs <;> omega
  have h_e_one {j : J} (hj : e j ≠ 0) : j ∈ S (h j - 1) := by
    by_contra h_not
    exact hj (if_neg h_not)
  have h_height (j : J) : h j = k j + e j := by
    have h_pos : e j ≤ h j := by
      by_cases hj : e j = 0
      · omega
      · have := (h_mem (h_e_one hj)).2
        have := h_e_le j
        omega
    dsimp only [k]
    omega
  have h_colour_of {j : J} (hj : e j ≠ 0) : τ j = c x := (h_mem (h_e_one hj)).1
  -- `γ i` counts the chosen columns of new height `i`
  have h_γ : γ = ∑ j : J, Finsupp.single (k j) (e j) := by
    ext i
    have h_term (j : J) : Finsupp.single (k j) (e j) i = if j ∈ S i then 1 else 0 := by
      rw [Finsupp.single_apply]
      by_cases hj : j ∈ S (h j - 1)
      · have he : e j = 1 := if_pos hj
        have hk : k j = h j - 1 := by simp only [k, he]
        simp only [he, hk, h_mem_iff i j, hj, true_and]
      · have he : e j = 0 := if_neg hj
        have h_not : j ∉ S i := fun h' ↦ hj ((h_mem_iff i j).mp h').1
        simp only [he, ite_self, if_neg h_not]
    rw [Finsupp.finsetSum_apply, sum_congr rfl fun j _ ↦ h_term j, sum_boole, filter_univ_mem,
      hS_card, Nat.cast_id]
  refine ⟨k, ?_, fun I ↦ ?_⟩
  · have h_column (j : J) : ∑ i ∈ range (h j), Finsupp.single (τ j, i) 1 =
        (Finsupp.single (k j) (e j)).mapDomain (fun i : ℕ ↦ (c x, i)) +
          ∑ i ∈ range (k j), Finsupp.single (τ j, i) 1 := by
      rw [Finsupp.mapDomain_single, h_height j]
      obtain he | he : e j = 0 ∨ e j = 1 := by have := h_e_le j; omega
      · rw [he, Finsupp.single_zero, zero_add, add_zero]
      · rw [he, sum_range_succ, h_colour_of (by omega), add_comm]
    rw [h_γ, Finsupp.mapDomain_finsetSum, columnWeight, columnWeight, ← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ h_column j
  have h_row (j : J) (s : Fin (h j)) (hs : ¬ (s : ℕ) < k j) : c x = τ j := by
    refine (h_colour_of fun he ↦ hs ?_).symm
    have := s.isLt
    have := h_height j
    omega
  let K : ColouredTableau c τ h := fun j s ↦
    if hs : (s : ℕ) < k j then ⟨(I j ⟨s, hs⟩).val.val, (I j ⟨s, hs⟩).property⟩
    else ⟨x, h_row j s hs⟩
  have h_K (j : J) : (fun s : Fin (h j) ↦ (K j s).val) =
      fun s : Fin (h j) ↦ if hs : (s : ℕ) < k j then (I j ⟨s, hs⟩).val.val else x := by
    funext s
    dsimp only [K]
    split_ifs <;> rfl
  refine ⟨K, fun R _ ↦ ?_, fun y ↦ ?_⟩
  · have h_one (j : J) : HasLeadingTerm (rowExpansion x (minor R fun s ↦ (K j s).val))
        (Finsupp.single (k j) (e j)) (minor R fun s ↦ (I j s).val) := by
      have h_border (n : ℕ) (hn : n = k j + e j) : HasLeadingTerm
          (rowExpansion x (minor R fun s : Fin n ↦
            if hs : (s : ℕ) < k j then (I j ⟨s, hs⟩).val.val else x))
          (Finsupp.single (k j) (e j)) (minor R fun s ↦ (I j s).val) := by
        subst hn
        exact hasLeadingTerm_rowExpansion_minor_border R (fun s ↦ (I j s).val) (h_e_le j)
      rw [h_K]
      exact h_border _ (h_height j)
    rw [h_γ, minorProduct, minorProduct, map_prod]
    exact HasLeadingTerm.prod h_one
  · have h_one (j : J) : ∏ s : Fin (h j), y (K j s).val =
        y x ^ e j * ∏ s : Fin (k j), y (I j s).val.val := by
      have h_prod (n : ℕ) (hn : n = k j + e j) :
          ∏ s : Fin n, y (if hs : (s : ℕ) < k j then (I j ⟨s, hs⟩).val.val else x) =
            y x ^ e j * ∏ s : Fin (k j), y (I j s).val.val := by
        subst hn
        rw [prod_univ_add, mul_comm]
        congr 1
        · have h_tail (s : Fin (e j)) : ¬ (Fin.natAdd (k j) s : ℕ) < k j := by simp
          simp only [h_tail, ↓reduceDIte, Finset.prod_const, card_univ, Fintype.card_fin]
        · exact prod_congr rfl fun s _ ↦ by
            rw [dif_pos (show (Fin.castAdd (e j) s : ℕ) < k j from s.isLt)]
            rfl
      rw [← h_prod _ (h_height j)]
      exact prod_congr rfl fun s _ ↦ congrArg y (congrFun (h_K j) s)
    have h_degree : Finsupp.degree γ = ∑ j, e j := by
      rw [h_γ, map_sum]
      exact sum_congr rfl fun j _ ↦ Finsupp.degree_single _ _
    rw [h_degree, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ h_one j

/-! ### The recursion for alternants -/

/-- Column shears on a matrix of powers: subtracting from column `j + 1` a multiple of column `j`
keeps the determinant and turns the entry into `(x a - x i)` times a geometric sum. -/
lemma _root_.Matrix.det_pow_eq_det_sub_mul_geom_sum {N : ℕ} (x : Fin (N + 1) → R)
    (i : Fin (N + 1)) (p : Fin (N + 1) → ℕ) (h_mono : ∀ j : Fin N, p j.castSucc ≤ p j.succ) :
    det (of fun a j : Fin (N + 1) ↦ x a ^ p j) =
      det (of fun a : Fin (N + 1) ↦ vecCons (x a ^ p 0) fun j : Fin N ↦ (x a - x i) *
        ∑ k ∈ Ico (p j.castSucc) (p j.succ), x a ^ k * x i ^ (p j.succ - 1 - k)) := by
  have h_entry (a : Fin (N + 1)) (j : Fin N) :
      (x a - x i) * ∑ k ∈ Ico (p j.castSucc) (p j.succ), x a ^ k * x i ^ (p j.succ - 1 - k) =
        x a ^ p j.succ - x i ^ (p j.succ - p j.castSucc) * x a ^ p j.castSucc := by
    rw [mul_comm, (Commute.all (x a) (x i)).geom_sum₂_Ico_mul (h_mono j), mul_comm (x i ^ _)]
  refine det_eq_of_forall_col_eq_smul_add_pred (fun j ↦ x i ^ (p j.succ - p j.castSucc))
    (fun _ ↦ rfl) fun a j ↦ ?_
  simp only [of_apply, cons_val_succ, h_entry]
  exact (sub_add_cancel _ _).symm

/-- The branching rule for alternants: expanding along the row of `x i`,
`a_l(x) = (-1)^i ∏_{a ≠ i} (x_a - x_i) ∑_γ x_i^{|γ|} a_{l - γ}(x̂_i)`. -/
lemma alternant_succ {N : ℕ} (hl_anti : Antitone l) (i : Fin (N + 1)) (x : Fin (N + 1) → ℂ) :
    alternant x l =
      (-1) ^ i.val * (∏ a : Fin N, (x (i.succAbove a) - x i)) *
        ∑ γ ∈ interlacing l, x i ^ Finsupp.degree γ * alternant (x ∘ i.succAbove) (l - γ) := by
  by_cases h_top : l (N + 1) = 0
  swap
  · -- both sides vanish
    have h_zero : ∀ γ ∈ interlacing l,
        x i ^ Finsupp.degree γ * alternant (x ∘ i.succAbove) (l - γ) = 0 := by
      intro γ hγ
      have h_le := (mem_interlacing_iff _).mp hγ N
      have h_anti : l (N + 1) ≤ l N := hl_anti (Nat.le_succ N)
      rw [alternant, if_neg, mul_zero]
      simp only [Finsupp.coe_tsub, Finsupp.tsub_apply, Pi.sub_apply]
      omega
    rw [sum_eq_zero h_zero, mul_zero, alternant, if_neg h_top]
  have h_vanish (n : ℕ) (hn : N + 1 ≤ n) : l n = 0 := Nat.le_zero.mp (h_top ▸ hl_anti hn)
  -- column `j` carries the exponent `p j`
  let p (j : Fin (N + 1)) : ℕ := l (j.rev : ℕ) + (j : ℕ)
  have h_p0 : p 0 = l N := by simp [p]
  have h_p1 (j : Fin N) : p j.castSucc = l (N - j) + j := by
    have h : (j.castSucc.rev : ℕ) = N - j := by simp [val_rev]
    simp only [p, h, val_castSucc]
  have h_p2 (j : Fin N) : p j.succ = l (N - 1 - j) + j + 1 := by
    have h : (j.succ.rev : ℕ) = N - 1 - j := by simp [val_rev]; omega
    simp only [p, h, val_succ, add_assoc]
  have h_mono (j : Fin N) : p j.castSucc ≤ p j.succ := by
    have := hl_anti (show N - 1 - (j : ℕ) ≤ N - j by omega)
    rw [h_p1, h_p2]
    omega
  let x' : Fin N → ℂ := x ∘ i.succAbove
  let D (g : Fin N → ℕ) : ℂ := det (of fun a j : Fin N ↦ x' a ^ g j)
  let A (j : Fin N) : Finset ℕ := Ico (p j.castSucc) (p j.succ)
  let Sm : Matrix (Fin N) (Fin N) ℂ :=
    of fun a j ↦ ∑ k ∈ A j, x' a ^ k * x i ^ (p j.succ - 1 - k)
  -- expand every geometric sum, by linearity in the columns
  have h_multi : Sm.det = ∑ g ∈ Fintype.piFinset A, (∏ j, x i ^ (p j.succ - 1 - g j)) * D g := by
    have h_cols : Smᵀ = fun j ↦ ∑ k ∈ A j, x i ^ (p j.succ - 1 - k) • fun a ↦ x' a ^ k := by
      funext j a
      simp only [Sm, transpose_apply, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_comm]
    rw [← det_transpose, h_cols]
    change (detRowAlternating : (Fin N → ℂ) [⋀^Fin N]→ₗ[ℂ] ℂ).toMultilinearMap
      (fun j ↦ ∑ k ∈ A j, x i ^ (p j.succ - 1 - k) • fun a ↦ x' a ^ k) = _
    rw [MultilinearMap.map_sum_finset]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    congr 1
    change det (of fun j a : Fin N ↦ x' a ^ g j) = D g
    rw [← det_transpose]
    rfl
  -- shear, then expand along the row `i`, which has one nonzero entry
  have h_left : alternant x l = (-1) ^ (i : ℕ) * x i ^ l N *
      ((∏ a : Fin N, (x' a - x i)) * Sm.det) := by
    have h_alt : alternant x l = det (of fun a j : Fin (N + 1) ↦ x a ^ p j) := if_pos h_top
    rw [h_alt, det_pow_eq_det_sub_mul_geom_sum x i p h_mono, det_succ_row _ i,
      Fintype.sum_eq_single 0]
    · rw [← det_mul_column, val_zero, add_zero, of_apply, cons_val_zero, h_p0]
      congr 2
    · intro j hj
      obtain ⟨j, rfl⟩ := eq_succ_of_ne_zero hj
      simp only [of_apply, cons_val_succ, sub_self, zero_mul, mul_zero]
  -- the choices of exponents are the interlacing `γ` with `γ N = l N`
  have h_right : ∑ γ ∈ interlacing l, x i ^ Finsupp.degree γ * alternant x' (l - γ) =
      ∑ γ ∈ interlacing l with γ N = l N,
        x i ^ Finsupp.degree γ * D (fun j ↦ l (j.rev : ℕ) - γ (j.rev : ℕ) + (j : ℕ)) := by
    rw [sum_filter]
    refine sum_congr rfl fun γ hγ ↦ ?_
    have h_le : γ N ≤ l N := ((mem_interlacing_iff _).mp hγ N).trans (Nat.sub_le _ _)
    have h_iff : ((⇑(l - γ) : ℕ → ℕ) N = 0) ↔ γ N = l N := by
      rw [Finsupp.tsub_apply]; omega
    by_cases hN : γ N = l N
    · rw [if_pos hN, alternant, if_pos]
      · rfl
      · simpa only [Finsupp.coe_tsub, Pi.sub_apply] using h_iff.mpr hN
    · rw [if_neg hN, alternant, if_neg, mul_zero]
      simpa only [Finsupp.coe_tsub, Pi.sub_apply] using mt h_iff.mp hN
  have h_bij : x i ^ l N * Sm.det =
      ∑ γ ∈ interlacing l, x i ^ Finsupp.degree γ * alternant x' (l - γ) := by
    let v (g : Fin N → ℕ) (k : ℕ) : ℕ :=
      if hk : k < N then l k - (g (Fin.rev ⟨k, hk⟩) - (Fin.rev ⟨k, hk⟩ : ℕ)) else l k
    have h_supp (g : Fin N → ℕ) (k : ℕ) (hk : v g k ≠ 0) : k ∈ range (N + 1) := by
      by_contra h_out
      rw [mem_range] at h_out
      apply hk
      simp only [v, dif_neg (show ¬ k < N by omega), h_vanish k (by omega)]
    let G (g : Fin N → ℕ) : ℕ →₀ ℕ := Finsupp.onFinset (range (N + 1)) (v g) (h_supp g)
    let H (γ : ℕ →₀ ℕ) (j : Fin N) : ℕ := l (j.rev : ℕ) - γ (j.rev : ℕ) + (j : ℕ)
    -- the range of `g j`, in terms of the row `k = N - 1 - j` of the shape
    have h_range (g : Fin N → ℕ) (hg : g ∈ Fintype.piFinset A) (k : ℕ) (hk : k < N) :
        l (k + 1) + (Fin.rev ⟨k, hk⟩ : ℕ) ≤ g (Fin.rev ⟨k, hk⟩) ∧
          g (Fin.rev ⟨k, hk⟩) ≤ l k + (Fin.rev ⟨k, hk⟩ : ℕ) := by
      have h := mem_Ico.mp (Fintype.mem_piFinset.mp hg (Fin.rev ⟨k, hk⟩))
      have h_val : (Fin.rev ⟨k, hk⟩ : ℕ) = N - (k + 1) := val_rev _
      rw [h_p1, h_p2] at h
      rw [show N - (Fin.rev ⟨k, hk⟩ : ℕ) = k + 1 by omega,
        show N - 1 - (Fin.rev ⟨k, hk⟩ : ℕ) = k by omega] at h
      omega
    have h_HG (g : Fin N → ℕ) (hg : g ∈ Fintype.piFinset A) : H (G g) = g := by
      funext j
      have h := h_range g hg (j.rev : ℕ) j.rev.isLt
      simp only [Fin.eta, rev_rev] at h
      simp only [H, G, v, Finsupp.onFinset_apply, dif_pos j.rev.isLt, Fin.eta, rev_rev]
      have := hl_anti (Nat.le_succ (j.rev : ℕ))
      omega
    have h_mul : x i ^ l N * Sm.det =
        ∑ g ∈ Fintype.piFinset A, x i ^ (l N + ∑ j, (p j.succ - 1 - g j)) * D g := by
      rw [h_multi, Finset.mul_sum]
      exact sum_congr rfl fun g _ ↦ by rw [pow_add, prod_pow_eq_pow_sum, mul_assoc]
    rw [h_mul, h_right]
    refine sum_nbij' G H (fun g hg ↦ ?_) (fun γ hγ ↦ ?_) h_HG (fun γ hγ ↦ ?_) (fun g hg ↦ ?_)
    · rw [mem_filter, mem_interlacing_iff]
      refine ⟨fun k ↦ ?_, by simp only [G, v, Finsupp.onFinset_apply, dif_neg (lt_irrefl N)]⟩
      simp only [G, v, Finsupp.onFinset_apply]
      split_ifs with hk
      · have := h_range g hg k hk
        omega
      · rw [h_vanish (k + 1) (by omega), Nat.sub_zero]
    · obtain ⟨hγ, -⟩ := mem_filter.mp hγ
      refine Fintype.mem_piFinset.mpr fun j ↦ mem_Ico.mpr ?_
      have h_le := (mem_interlacing_iff _).mp hγ (j.rev : ℕ)
      have h_val : (j.rev : ℕ) = N - 1 - j := by rw [val_rev]; omega
      have h_anti := hl_anti (Nat.le_succ (j.rev : ℕ))
      have h_succ : (j.rev : ℕ) + 1 = N - j := by omega
      rw [Nat.succ_eq_add_one, h_succ] at h_anti
      rw [h_succ] at h_le
      rw [h_p1, h_p2, ← h_val]
      simp only [H]
      omega
    · obtain ⟨hγ, hγN⟩ := mem_filter.mp hγ
      ext k
      simp only [G, v, H, Finsupp.onFinset_apply]
      have h_le := (mem_interlacing_iff _).mp hγ k
      split_ifs with hk
      · simp only [rev_rev]
        omega
      · rcases (show k = N ∨ N + 1 ≤ k by omega) with rfl | hk'
        · exact hγN.symm
        · rw [h_vanish k hk'] at h_le ⊢
          omega
    · have h_deg : Finsupp.degree (G g) = l N + ∑ j, (p j.succ - 1 - g j) := by
        have h_sum : Finsupp.degree (G g) = ∑ k ∈ range (N + 1), v g k := by
          rw [Finsupp.degree_apply]
          exact sum_subset Finsupp.support_onFinset_subset fun k _ hk ↦
            Finsupp.notMem_support_iff.mp hk
        have h_vN : v g N = l N := dif_neg (lt_irrefl N)
        rw [h_sum, sum_range_succ, h_vN, add_comm, ← Fin.sum_univ_eq_sum_range (v g),
          ← Equiv.sum_comp Fin.revPerm fun k : Fin N ↦ v g k]
        refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
        have h := h_range g hg (j.rev : ℕ) j.rev.isLt
        simp only [Fin.eta, rev_rev] at h
        have h_val : (j.rev : ℕ) = N - 1 - j := by rw [val_rev]; omega
        simp only [Fin.revPerm_apply, v, dif_pos j.rev.isLt, Fin.eta, rev_rev]
        rw [h_p2, ← h_val]
        omega
      change _ = x i ^ Finsupp.degree (G g) * D (H (G g))
      rw [h_HG g hg, h_deg]
  rw [h_left, ← h_bij]
  simp only [x', Function.comp_apply]
  ring

end New.GL

end Bordering

/-!
## The leading term of a semi-invariant in one row
-/

section Interlacing

open MvPolynomial Finset Finsupp Algebra MonomialOrder

namespace New.GL

variable {Φ m : Type} [DecidableEq m] {R : Type} [CommRing R]
  {c : m → Φ} {x : m} {l : Φ × ℕ →₀ ℕ} {f : MatrixPoly m R}

/-- The column shear `y_i ↦ y_i + t y_{i+1}` in the rows of one colour, as a polynomial in `t`. -/
private def shear [DecidableEq Φ] (c : m → Φ) (t : Φ) (i : ℕ) :
    MatrixPoly m R →ₐ[R] Polynomial (MatrixPoly m R) :=
  aeval fun p ↦ Polynomial.C (X p) +
    Polynomial.X * Polynomial.C (if c p.1 = t ∧ p.2 = i then X (p.1, i + 1) else 0)

/-- A semi-invariant has degree at most `l_i - l_{i+1}` in the shear parameter. Apply
semi-invariance to the column operation `[[p, -1], [0, 1/p]]` on the columns `i, i + 1`: the
result is a polynomial in `p`, and it equals `p^{l_i - l_{i+1}}` times the shear at `t = 1/p`. -/
private lemma coeff_shear_eq_zero [DecidableEq Φ] (hf : f ∈ nabla R c l) (t : Φ) (i k : ℕ)
    (hk : l (t, i) < l (t, i + 1) + k) : (shear c t i f).coeff k = 0 := by
  classical
  let B : Type := MatrixPoly m R
  let S : Type := LaurentPolynomial B
  let a : ℕ := l (t, i)
  let d : ℕ := l (t, i + 1)
  let Cs : B →+* S := LaurentPolynomial.C
  let pp : S := LaurentPolynomial.T 1
  let qq : S := LaurentPolynomial.T (-1)
  have h_pq : pp * qq = 1 := by
    rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  -- the column operation
  let M (j k : ℕ) : S :=
    if j = k then (if j = i then pp else if j = i + 1 then qq else 1)
    else if j = i ∧ k = i + 1 then -1 else 0
  let b : Φ × ℕ × ℕ → S := fun z ↦ if z.1 = t then M z.2.1 z.2.2 else
    (if z.2.1 = z.2.2 then 1 else 0)
  let y : m × ℕ → S := fun z ↦
    if c z.1 = t ∧ z.2 = i then Cs (X z) + qq * Cs (X (z.1, i + 1)) else Cs (X z)
  let Y : m × ℕ → Polynomial B := fun z ↦
    if c z.1 = t then
      if z.2 = i then Polynomial.X * Polynomial.C (X z) + Polynomial.C (X (z.1, i + 1))
      else if z.2 = i + 1 then -Polynomial.C (X (z.1, i) : B) else Polynomial.C (X z)
    else Polynomial.C (X z)
  have h_i : i + 1 ≠ i := Nat.succ_ne_self i
  have h_mul : borelMul c b y = fun z ↦ Polynomial.toLaurent (Y z) := by
    funext ⟨r, j⟩
    simp only [borelMul]
    by_cases hr : c r = t
    swap
    · rw [Finset.sum_eq_single j]
      · simp [b, y, Y, hr, Cs, Polynomial.toLaurent_C]
      · intro k _ hkj
        simp [b, hr, hkj]
      · exact fun h ↦ absurd (self_mem_range_succ j) h
    have h_b (k : ℕ) : b (c r, k, j) = M k j := by simp [b, hr]
    simp only [h_b]
    by_cases hj : j = i + 1
    swap
    · rw [Finset.sum_eq_single j]
      · by_cases hji : j = i
        · have h_Y : Y (r, j) = Polynomial.X * Polynomial.C (X (r, i)) +
              Polynomial.C (X (r, i + 1)) := by simp [Y, hr, hji]
          have h_y : y (r, j) = Cs (X (r, i)) + qq * Cs (X (r, i + 1)) := by simp [y, hr, hji]
          have h_M : M j j = pp := by simp [M, hji]
          rw [h_Y, h_y, h_M, map_add, map_mul, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
            Polynomial.toLaurent_C]
          change (Cs (X (r, i)) + qq * Cs (X (r, i + 1))) * pp =
            pp * Cs (X (r, i)) + Cs (X (r, i + 1))
          linear_combination Cs (X (r, i + 1)) * h_pq
        · have h_Y : Y (r, j) = Polynomial.C (X (r, j)) := by simp [Y, hji, hj]
          have h_y : y (r, j) = Cs (X (r, j)) := by simp [y, hji]
          have h_M : M j j = 1 := by simp [M, hji, hj]
          rw [h_Y, h_y, h_M, mul_one, Polynomial.toLaurent_C]
      · intro k _ hkj
        have h_M : M k j = 0 := by
          simp only [M, if_neg hkj, hj, and_false, if_false]
        rw [h_M, mul_zero]
      · exact fun h ↦ absurd (self_mem_range_succ j) h
    · subst hj
      have h_low : ∑ k ∈ range i, y (r, k) * M k (i + 1) = 0 := by
        refine sum_eq_zero fun k hk' ↦ ?_
        rw [mem_range] at hk'
        have h_M : M k (i + 1) = 0 := by
          simp [M, show k ≠ i + 1 by omega, show k ≠ i by omega]
        rw [h_M, mul_zero]
      have h_Y : Y (r, i + 1) = -Polynomial.C (X (r, i) : B) := by simp [Y, hr, h_i]
      have h_y0 : y (r, i) = Cs (X (r, i)) + qq * Cs (X (r, i + 1)) := by simp [y, hr]
      have h_y1 : y (r, i + 1) = Cs (X (r, i + 1)) := by simp [y, h_i]
      have h_M0 : M i (i + 1) = -1 := by simp [M, h_i.symm]
      have h_M1 : M (i + 1) (i + 1) = qq := by simp [M, h_i]
      rw [sum_range_succ, sum_range_succ, h_low, zero_add, h_y0, h_y1, h_M0, h_M1, h_Y, map_neg,
        Polynomial.toLaurent_C]
      change _ = -Cs (X (r, i))
      ring
  have h_weight : (l.prod fun (z : Φ × ℕ) (n : ℕ) ↦ b (z.1, z.2, z.2) ^ n) = pp ^ a * qq ^ d := by
    have h_diag (z : Φ × ℕ) : b (z.1, z.2, z.2) =
        (if z = (t, i) then pp else 1) * (if z = (t, i + 1) then qq else 1) := by
      obtain ⟨s, j⟩ := z
      by_cases hs : s = t
      · by_cases hj : j = i
        · simp [b, M, hs, hj, h_i.symm]
        · by_cases hj' : j = i + 1
          · simp [b, M, hs, hj', h_i]
          · simp [b, M, hs, hj, hj']
      · simp [b, hs]
    have h_one (z0 : Φ × ℕ) (u : S) :
        (l.prod fun (z : Φ × ℕ) (n : ℕ) ↦ (if z = z0 then u else 1) ^ n) = u ^ l z0 := by
      simp only [ite_pow, one_pow]
      rw [Finsupp.prod, Finset.prod_ite_eq']
      split_ifs with h
      · rfl
      · rw [Finsupp.notMem_support_iff.mp h, pow_zero]
    simp only [h_diag, mul_pow]
    rw [Finsupp.prod_mul, h_one, h_one]
  let F : Polynomial B := shear c t i f
  have h_eval : aeval y f = LaurentPolynomial.invert (Polynomial.toLaurent F) := by
    have h : (aeval y : MatrixPoly m R →ₐ[R] S).toRingHom =
        ((LaurentPolynomial.invert (R := B)).toRingEquiv.toRingHom.comp
          Polynomial.toLaurent).comp (shear c t i).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun z ↦ ?_
      · have h_shear : shear c t i (C r : MatrixPoly m R) = Polynomial.C (C r) :=
          (shear c t i).commutes r
        have h_aeval : aeval y (C r : MatrixPoly m R) = Cs (C r) := by
          rw [aeval_C]
          rfl
        change aeval y (C r) = LaurentPolynomial.invert (Polynomial.toLaurent
          (shear c t i (C r : MatrixPoly m R)))
        rw [h_shear, h_aeval, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
      · change aeval y (X z) = LaurentPolynomial.invert (Polynomial.toLaurent
          (shear c t i (X z : MatrixPoly m R)))
        simp only [shear, aeval_X, y, map_add, map_mul, Polynomial.toLaurent_C,
          Polynomial.toLaurent_X, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T]
        split_ifs
        · rfl
        · simp only [map_zero, mul_zero, add_zero, Cs]
    exact DFunLike.congr_fun h f
  let H : Polynomial B := aeval Y f
  have h_semi : Polynomial.toLaurent H = pp ^ a * qq ^ d * aeval y f := by
    have h_H : aeval (borelMul c b y) f = Polynomial.toLaurent H := by
      have h : (aeval (borelMul c b y) : MatrixPoly m R →ₐ[R] S).toRingHom =
          Polynomial.toLaurent.comp (aeval Y : MatrixPoly m R →ₐ[R] Polynomial B).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun z ↦ ?_
        · change aeval (borelMul c b y) (C r) = Polynomial.toLaurent (aeval Y (C r))
          have h_C : aeval Y (C r : MatrixPoly m R) = Polynomial.C (C r) := by
            rw [aeval_C]
            rfl
          rw [h_C, Polynomial.toLaurent_C, aeval_C]
          rfl
        · change aeval (borelMul c b y) (X z) = Polynomial.toLaurent (aeval Y (X z))
          rw [aeval_X, aeval_X, h_mul]
      exact DFunLike.congr_fun h f
    rw [← h_H, mem_nabla.mp hf S b y, h_weight]
  by_contra h_ne
  have h_deg : k ≤ F.natDegree := Polynomial.le_natDegree_of_ne_zero h_ne
  have h_poly : H * Polynomial.X ^ (F.natDegree + d) = F.reverse * Polynomial.X ^ a := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_mul, Polynomial.toLaurent_X_pow, Polynomial.toLaurent_X_pow, h_semi, h_eval,
      LaurentPolynomial.toLaurent_reverse]
    have h_cancel : qq ^ d * LaurentPolynomial.T ((F.natDegree + d : ℕ) : ℤ) =
        LaurentPolynomial.T (F.natDegree : ℤ) := by
      rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
      congr 1
      push_cast
      ring
    have h_a : pp ^ a = LaurentPolynomial.T (a : ℤ) := by
      rw [LaurentPolynomial.T_pow, mul_one]
    rw [h_a, ← h_cancel]
    ring
  have h_coeff := congrArg (fun P : Polynomial B ↦ P.coeff a) h_poly
  simp only [Polynomial.coeff_mul_X_pow', le_refl, if_true, Nat.sub_self,
    if_neg (show ¬ F.natDegree + d ≤ a by omega), Polynomial.coeff_zero_reverse] at h_coeff
  have h_F : F = 0 := Polynomial.leadingCoeff_eq_zero.mp h_coeff.symm
  exact h_ne (by change F.coeff k = 0; rw [h_F, Polynomial.coeff_zero])

/-- The leading exponent of a semi-invariant in the variables of one row lies in `interlacing` of
its weight at the colour of that row. The coefficient of `t^{γ_i}` in the sheared polynomial
contains the leading coefficient, so `γ_i` is at most the degree in the shear parameter. -/
lemma degree_rowExpansion_mem_interlacing (hf : f ∈ nabla R c l) :
    columnOrder.degree (rowExpansion x f) ∈ interlacing (l.curry (c x)) := by
  classical
  set F := rowExpansion x f with hF
  set γ : ℕ →₀ ℕ := columnOrder.degree F with hγ
  refine (mem_interlacing_iff _).mpr fun i ↦ ?_
  rw [Finsupp.curry_apply, Finsupp.curry_apply]
  by_contra h_lt
  have h_pos : γ i ≠ 0 := by omega
  have h_G : F.coeff γ ≠ 0 := by
    intro h0
    rw [hγ, coeff_degree_eq_zero_iff] at h0
    apply h_pos
    rw [hγ, h0, degree_zero, Finsupp.coe_zero, Pi.zero_apply]
  -- the shear on the other rows
  let θ : MatrixPoly {a // a ≠ x} R →ₐ[R] Polynomial (MatrixPoly {a // a ≠ x} R) :=
    shear (fun a : {a // a ≠ x} ↦ c a) (c x) i
  have hθ0 (g : MatrixPoly {a // a ≠ x} R) : (θ g).coeff 0 = g := by
    have h : (Polynomial.constantCoeff).comp θ.toRingHom = RingHom.id _ := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun z ↦ ?_
      · have h_C : θ (C r) = Polynomial.C (C r) := θ.commutes r
        change (θ (C r)).coeff 0 = C r
        rw [h_C, Polynomial.coeff_C_zero]
      · change (θ (X z)).coeff 0 = X z
        simp [θ, shear]
    exact DFunLike.congr_fun h g
  -- the shear in the expansion along row `x`
  let u (j : ℕ) : Polynomial (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R)) :=
    Polynomial.C (X j) + Polynomial.X * Polynomial.C (if j = i then X (i + 1) else 0)
  let Θ : MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R) →+*
      Polynomial (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R)) :=
    eval₂Hom ((Polynomial.mapRingHom C).comp θ.toRingHom) u
  have h_Θ : (Polynomial.mapRingHom ((rowExpansion x : MatrixPoly m R ≃ₐ[R] _).toRingEquiv
        |>.toRingHom)).comp (shear c (c x) i).toRingHom =
      Θ.comp (rowExpansion x : MatrixPoly m R ≃ₐ[R] _).toRingEquiv.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun z ↦ ?_
    · have h_shear : shear c (c x) i (C r : MatrixPoly m R) = Polynomial.C (C r) :=
        (shear c (c x) i).commutes r
      have h_row : rowExpansion x (C r : MatrixPoly m R) = C (C r) := (rowExpansion x).commutes r
      have h_θ : θ (C r) = Polynomial.C (C r) := θ.commutes r
      change (shear c (c x) i (C r : MatrixPoly m R)).map _ = Θ (rowExpansion x (C r))
      rw [h_shear, h_row, Polynomial.map_C]
      simp only [Θ, eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_θ,
        Polynomial.coe_mapRingHom, Polynomial.map_C]
      exact congrArg Polynomial.C h_row
    · obtain ⟨r, j⟩ := z
      change (shear c (c x) i (X (r, j) : MatrixPoly m R)).map _ = Θ (rowExpansion x (X (r, j)))
      by_cases hr : r = x
      · subst r
        rw [rowExpansion_X_self]
        simp only [Θ, eval₂Hom_X', u, shear, aeval_X, true_and, Polynomial.map_add,
          Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
        split_ifs <;> simp [rowExpansion_X_self]
      · have h_row := rowExpansion_X_of_ne (R := R) (x := x) ⟨r, hr⟩ j
        rw [h_row]
        simp only [Θ, eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, θ,
          shear, aeval_X, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_X, Polynomial.coe_mapRingHom]
        split_ifs
        · have h_next := rowExpansion_X_of_ne (R := R) (x := x) ⟨r, hr⟩ (i + 1)
          simp [h_row, h_next]
        · simp [h_row]
  -- the monomial that isolates the leading coefficient
  let δ : ℕ →₀ ℕ := γ.erase i + Finsupp.single (i + 1) (γ i)
  have h_i : i + 1 ≠ i := Nat.succ_ne_self i
  have h_term : ∀ n ∈ F.support, ((Θ (monomial n (F.coeff n))).coeff (γ i)).coeff δ =
      if n = γ then F.coeff γ else 0 := by
    intro n hn
    -- the image of one monomial, coefficient by coefficient in the shear parameter
    have h_image : Θ (monomial n (F.coeff n)) =
        (θ (F.coeff n)).map C * (Polynomial.C (monomial (n.erase i) 1) *
          (Polynomial.X * Polynomial.C (X (i + 1)) + Polynomial.C (X i)) ^ n i) := by
      have h_split : monomial n (F.coeff n) =
          C (F.coeff n) * (monomial (n.erase i) 1 * X i ^ n i) := by
        rw [X_pow_eq_monomial, monomial_mul, one_mul, Finsupp.erase_add_single, C_mul_monomial,
          mul_one]
      have h_rest : Θ (monomial (n.erase i) 1) = Polynomial.C (monomial (n.erase i) 1) := by
        rw [monomial_eq, C_1, one_mul]
        simp only [Finsupp.prod, map_prod, map_pow]
        refine prod_congr rfl fun j hj ↦ ?_
        have hji : j ≠ i := by
          rw [Finsupp.support_erase] at hj
          exact ne_of_mem_erase hj
        simp [Θ, u, hji]
      have h_X : Θ (X i) =
          Polynomial.X * Polynomial.C (X (i + 1)) + Polynomial.C (X i) := by
        simp [Θ, u, add_comm]
      have h_C : Θ (C (F.coeff n)) = (θ (F.coeff n)).map C := eval₂Hom_C _ _ _
      rw [h_split, map_mul, map_mul, map_pow, h_C, h_rest, h_X]
    have h_binom (s : ℕ) : ((Polynomial.X * Polynomial.C (X (i + 1)) + Polynomial.C (X i) :
          Polynomial (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R))) ^ n i).coeff s =
        X (i + 1) ^ s * X i ^ (n i - s) * ((n i).choose s : MvPolynomial ℕ _) := by
      have h : (Polynomial.X * Polynomial.C (X (i + 1)) + Polynomial.C (X i) :
            Polynomial (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R))) ^ n i =
          ∑ k ∈ range (n i + 1), Polynomial.C (X (i + 1) ^ k * X i ^ (n i - k) *
            ((n i).choose k : MvPolynomial ℕ _)) * Polynomial.X ^ k := by
        rw [add_pow]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, map_mul, map_mul, map_pow, map_pow, map_natCast]
        ring
      rw [h, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, mem_range]
      split_ifs with hs
      · rfl
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    have h_part (k s : ℕ) (hks : k + s = γ i) :
        (C ((θ (F.coeff n)).coeff k) * (monomial (n.erase i) 1 *
          (X (i + 1) ^ s * X i ^ (n i - s) * ((n i).choose s : MvPolynomial ℕ _)))).coeff δ =
        if n = γ ∧ k = 0 then F.coeff γ else 0 := by
      have h_mono : C ((θ (F.coeff n)).coeff k) * (monomial (n.erase i) 1 *
            (X (i + 1) ^ s * X i ^ (n i - s) * ((n i).choose s : MvPolynomial ℕ _))) =
          monomial (n.erase i + Finsupp.single (i + 1) s + Finsupp.single i (n i - s))
            ((θ (F.coeff n)).coeff k * ((n i).choose s : MatrixPoly {a // a ≠ x} R)) := by
        rw [X_pow_eq_monomial, X_pow_eq_monomial, ← map_natCast (C (σ := ℕ)
          (R := MatrixPoly {a // a ≠ x} R))]
        simp only [C_apply, monomial_mul]
        congr 1
        · abel
        · ring
      rw [h_mono, coeff_monomial]
      by_cases hs : n i < s
      · have h_ne : ¬ (n = γ ∧ k = 0) := fun ⟨h1, h2⟩ ↦ by
          rw [h1] at hs
          omega
        rw [if_neg h_ne, Nat.choose_eq_zero_of_lt hs, Nat.cast_zero, mul_zero, ite_self]
      have h_iff : n.erase i + Finsupp.single (i + 1) s + Finsupp.single i (n i - s) = δ ↔
          n i = s ∧ n (i + 1) + s = γ (i + 1) + γ i ∧ ∀ j, j ≠ i → j ≠ i + 1 → n j = γ j := by
        rw [Finsupp.ext_iff]
        constructor
        · intro h
          have h0 := h i
          have h1 := h (i + 1)
          simp only [δ, Finsupp.add_apply, Finsupp.erase_same, Finsupp.erase_ne h_i,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne h_i,
            Finsupp.single_eq_of_ne h_i.symm, zero_add, add_zero] at h0 h1
          refine ⟨by omega, h1, fun j hj hj' ↦ ?_⟩
          have h2 := h j
          simpa only [δ, Finsupp.add_apply, Finsupp.erase_ne hj, Finsupp.single_eq_of_ne hj,
            Finsupp.single_eq_of_ne hj', add_zero] using h2
        · rintro ⟨h0, h1, h2⟩ j
          by_cases hj : j = i
          · subst hj
            simp only [δ, Finsupp.add_apply, Finsupp.erase_same, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne h_i.symm, zero_add, add_zero]
            omega
          by_cases hj' : j = i + 1
          · subst hj'
            simp only [δ, Finsupp.add_apply, Finsupp.erase_ne h_i, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne h_i, add_zero]
            omega
          simp only [δ, Finsupp.add_apply, Finsupp.erase_ne hj, Finsupp.single_eq_of_ne hj,
            Finsupp.single_eq_of_ne hj', add_zero, h2 j hj hj']
      by_cases h_eq : n = γ ∧ k = 0
      · obtain ⟨h1, h2⟩ := h_eq
        have hs' : s = γ i := by omega
        rw [if_pos (h_iff.mpr ⟨by rw [h1, hs'], by rw [h1, hs'], fun j _ _ ↦ by rw [h1]⟩),
          if_pos ⟨h1, h2⟩, h2, hθ0, h1, hs', Nat.choose_self, Nat.cast_one, mul_one]
      rw [if_neg h_eq]
      split_ifs with h
      swap
      · rfl
      obtain ⟨h0, h1, h2⟩ := h_iff.mp h
      rcases Nat.eq_zero_or_pos k with hk | hk
      · refine absurd ⟨Finsupp.ext fun j ↦ ?_, hk⟩ h_eq
        by_cases hj : j = i
        · subst hj; omega
        by_cases hj' : j = i + 1
        · subst hj'; omega
        exact h2 j hj hj'
      -- `n` would exceed the leading exponent
      have h_above : γ ≺[columnOrder] n :=
        columnOrder_lt_of_eq_above (i + 1) n
          (fun j hj ↦ (h2 j (by omega) (by omega)).symm) (by omega)
      exact absurd (le_degree (m := columnOrder) hn) (not_le.mpr h_above)
    rw [h_image, Polynomial.coeff_mul, MvPolynomial.coeff_sum]
    have h_each : ∀ z ∈ antidiagonal (γ i),
        (((θ (F.coeff n)).map C).coeff z.1 * ((Polynomial.C (monomial (n.erase i) 1) *
          (Polynomial.X * Polynomial.C (X (i + 1)) + Polynomial.C (X i)) ^ n i :
            Polynomial (MvPolynomial ℕ (MatrixPoly {a // a ≠ x} R)))).coeff z.2).coeff δ =
        if z = (0, γ i) then (if n = γ then F.coeff γ else 0) else 0 := by
      intro z hz
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, h_binom, h_part z.1 z.2 hz]
      have h_z : z = (0, γ i) ↔ z.1 = 0 := by
        rw [Prod.ext_iff]
        exact ⟨And.left, fun h ↦ ⟨h, by omega⟩⟩
      simp only [h_z, and_comm, ite_and]
    rw [sum_congr rfl h_each, Finset.sum_ite_eq', if_pos (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))]
  have h_coeff : (((shear c (c x) i f).map ((rowExpansion x : MatrixPoly m R ≃ₐ[R] _).toRingEquiv
      |>.toRingHom)).coeff (γ i)).coeff δ = F.coeff γ := by
    have h : (shear c (c x) i f).map ((rowExpansion x : MatrixPoly m R ≃ₐ[R] _).toRingEquiv
        |>.toRingHom) = Θ F := DFunLike.congr_fun h_Θ f
    have h_sum : Θ F = ∑ n ∈ F.support, Θ (monomial n (F.coeff n)) := by
      rw [← map_sum, ← F.as_sum]
    rw [h, h_sum, Polynomial.finsetSum_coeff, MvPolynomial.coeff_sum, sum_congr rfl h_term,
      Finset.sum_ite_eq', if_pos (MvPolynomial.mem_support_iff.mpr h_G)]
  apply h_G
  rw [← h_coeff, Polynomial.coeff_map, coeff_shear_eq_zero hf (c x) i (γ i) (by omega), map_zero]
  rfl

/-- A semi-invariance identity may be checked on generic arrays. -/
private lemma mem_nabla_of_generic {m : Type} {c : m → Φ} {G : MatrixPoly m R}
    (h : aeval (borelMul c (fun p ↦ (X (Sum.inr p) : MvPolynomial ((m × ℕ) ⊕ (Φ × ℕ × ℕ)) R))
          (fun p ↦ X (Sum.inl p))) G =
        (l.prod fun (p : Φ × ℕ) (k : ℕ) ↦
            (X (Sum.inr (p.1, p.2, p.2)) : MvPolynomial ((m × ℕ) ⊕ (Φ × ℕ × ℕ)) R) ^ k) *
          aeval (fun p ↦ (X (Sum.inl p) : MvPolynomial ((m × ℕ) ⊕ (Φ × ℕ × ℕ)) R)) G) :
    G ∈ nabla R c l := by
  refine mem_nabla.mpr fun S _ _ b y ↦ ?_
  let ψ : MvPolynomial ((m × ℕ) ⊕ (Φ × ℕ × ℕ)) R →ₐ[R] S := aeval (Sum.elim y b)
  have h_mul : (fun z ↦ ψ (borelMul c (fun p ↦ X (Sum.inr p)) (fun p ↦ X (Sum.inl p)) z)) =
      borelMul c b y := by
    funext z
    simp [ψ, borelMul]
  have h_y : (fun p ↦ ψ (X (Sum.inl p))) = y := funext fun p ↦ by simp [ψ]
  have h_b (p : Φ × ℕ × ℕ) : ψ (X (Sum.inr p)) = b p := by simp [ψ]
  have := congrArg ψ h
  rw [map_mul, map_finsuppProd, comp_aeval_apply, comp_aeval_apply, h_mul, h_y] at this
  simpa only [map_pow, h_b] using this

/-- The leading coefficient in row `x` of a semi-invariant is a semi-invariant in the other rows,
of the weight lowered by the leading exponent. -/
lemma HasLeadingTerm.leadingCoeff_mem_nabla
    (hf : f ∈ nabla R c
      ((columnOrder.degree (rowExpansion x f)).mapDomain (fun i : ℕ ↦ (c x, i)) + l)) :
    columnOrder.leadingCoeff (rowExpansion x f) ∈ nabla R (c ∘ (↑)) l := by
  classical
  set F := rowExpansion x f with hF
  set γ : ℕ →₀ ℕ := columnOrder.degree F with hγ
  refine mem_nabla_of_generic ?_
  let Q : Type := MvPolynomial (({a // a ≠ x} × ℕ) ⊕ (Φ × ℕ × ℕ)) R
  let y0 : {a // a ≠ x} × ℕ → Q := fun p ↦ X (Sum.inl p)
  let b0 : Φ × ℕ × ℕ → Q := fun p ↦ X (Sum.inr p)
  let y1 : {a // a ≠ x} × ℕ → Q := borelMul (fun a : {a // a ≠ x} ↦ c a) b0 y0
  -- all rows: the entries of row `x` are fresh variables over `Q`
  let Y : m × ℕ → MvPolynomial ℕ Q := fun p ↦
    if hp : p.1 = x then X p.2 else C (y0 (⟨p.1, hp⟩, p.2))
  let B : Φ × ℕ × ℕ → MvPolynomial ℕ Q := fun p ↦ C (b0 p)
  let u (j : ℕ) : MvPolynomial ℕ Q := ∑ k ∈ range (j + 1), X k * C (b0 (c x, k, j))
  let ρ0 : MatrixPoly {a // a ≠ x} R →+* Q := (aeval y0).toRingHom
  let ρ1 : MatrixPoly {a // a ≠ x} R →+* Q := (aeval y1).toRingHom
  have h_Y (z : {a // a ≠ x}) (j : ℕ) : Y (z.1, j) = C (y0 (z, j)) := dif_neg z.2
  have h_Yx (j : ℕ) : Y (x, j) = X j := dif_pos rfl
  have h_const (r : R) : rowExpansion x (C r : MatrixPoly m R) = C (C r) :=
    (rowExpansion x).commutes r
  have h_C {T : Type} [CommRing T] [Algebra R T] (w : {a // a ≠ x} × ℕ → T) (r : R) :
      aeval w (C r : MatrixPoly {a // a ≠ x} R) = algebraMap R T r := aeval_C _ _
  have h_plain : (aeval Y : MatrixPoly m R →ₐ[R] _).toRingHom =
      (MvPolynomial.map ρ0).comp (rowExpansion x : MatrixPoly m R ≃ₐ[R] _).toRingEquiv.toRingHom
      := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun ⟨a, j⟩ ↦ ?_
    · change aeval Y (C r) = MvPolynomial.map ρ0 (rowExpansion x (C r))
      rw [h_const, map_C, aeval_C]
      change _ = C (aeval y0 (C r))
      rw [h_C]
      rfl
    · change aeval Y (X (a, j)) = MvPolynomial.map ρ0 (rowExpansion x (X (a, j)))
      rw [aeval_X]
      by_cases ha : a = x
      · subst a
        rw [h_Yx, rowExpansion_X_self, map_X]
      · rw [h_Y ⟨a, ha⟩, rowExpansion_X_of_ne ⟨a, ha⟩, map_C]
        change _ = C (aeval y0 (X (⟨a, ha⟩, j)))
        rw [aeval_X]
  have h_moved : (aeval (borelMul c B Y) : MatrixPoly m R →ₐ[R] _).toRingHom =
      (eval₂Hom (C.comp ρ1) u).comp
        (rowExpansion x : MatrixPoly m R ≃ₐ[R] _).toRingEquiv.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun ⟨a, j⟩ ↦ ?_
    · change aeval (borelMul c B Y) (C r) = eval₂Hom (C.comp ρ1) u (rowExpansion x (C r))
      rw [h_const, eval₂Hom_C, aeval_C]
      change _ = C (aeval y1 (C r))
      rw [h_C]
      rfl
    · change aeval (borelMul c B Y) (X (a, j)) = eval₂Hom (C.comp ρ1) u (rowExpansion x (X (a, j)))
      rw [aeval_X]
      by_cases ha : a = x
      · subst a
        rw [rowExpansion_X_self, eval₂Hom_X']
        exact sum_congr rfl fun k _ ↦ by rw [h_Yx]
      · have h_other := h_Y ⟨a, ha⟩
        rw [rowExpansion_X_of_ne ⟨a, ha⟩, eval₂Hom_C]
        change _ = C (aeval y1 (X (⟨a, ha⟩, j)))
        rw [aeval_X]
        simp only [y1, borelMul, map_sum, map_mul]
        exact sum_congr rfl fun k _ ↦ by rw [h_other]
  -- the row `x` of `y b` has leading term `b_jj · x_j`
  have hu (j : ℕ) : HasLeadingTerm (u j) (Finsupp.single j 1) (b0 (c x, j, j)) := by
    have h_mono (k : ℕ) : HasLeadingTerm (X k * C (b0 (c x, k, j))) (Finsupp.single k 1)
        (b0 (c x, k, j)) := by
      have h : monomial (Finsupp.single k 1) (b0 (c x, k, j)) = X k * C (b0 (c x, k, j)) := by
        rw [mul_comm, X, C_mul_monomial, mul_one]
      exact h ▸ of_monomial
    refine HasLeadingTerm.sum h_mono j (fun k hk hkj ↦ ?_)
      (fun h ↦ absurd (self_mem_range_succ j) h)
    have h_lt : k < j := by
      rw [mem_range] at hk
      omega
    refine columnOrder_lt_of_eq_above j _ (fun a ha ↦ ?_) ?_
    · rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]
    · rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same]
      exact Nat.one_pos
  let W : Q := γ.prod fun j e ↦ b0 (c x, j, j) ^ e
  have h_lead : HasLeadingTerm (eval₂Hom (C.comp ρ1) u F) γ (ρ1 (F.coeff γ) * W) := by
    have h_sum : eval₂Hom (C.comp ρ1) u F =
        ∑ n ∈ F.support, C (ρ1 (F.coeff n)) * n.prod fun j e ↦ u j ^ e := by
      rw [coe_eval₂Hom, eval₂_eq]
      rfl
    have h_each (n : ℕ →₀ ℕ) : HasLeadingTerm (C (ρ1 (F.coeff n)) * n.prod fun j e ↦ u j ^ e) n
        (ρ1 (F.coeff n) * n.prod fun j e ↦ b0 (c x, j, j) ^ e) := by
      have h0 : HasLeadingTerm (C (ρ1 (F.coeff n)) : MvPolynomial ℕ Q) 0 (ρ1 (F.coeff n)) :=
        of_monomial
      have h := h0.mul (HasLeadingTerm.finsuppProd_pow hu n)
      rwa [zero_add] at h
    rw [h_sum]
    refine HasLeadingTerm.sum (δ := fun n ↦ n) h_each γ
      (fun n hn hne ↦ lt_of_le_of_ne (le_degree (m := columnOrder) hn)
        (columnOrder.toSyn.injective.ne hne)) fun h ↦ ?_
    rw [MvPolynomial.notMem_support_iff.mp h, map_zero, zero_mul]
  have h_semi : eval₂Hom (C.comp ρ1) u F =
      C (W * l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b0 (p.1, p.2, p.2) ^ k) *
        MvPolynomial.map ρ0 F := by
    have h := mem_nabla.mp hf (MvPolynomial ℕ Q) B Y
    have h_1 : aeval (borelMul c B Y) f = eval₂Hom (C.comp ρ1) u F := DFunLike.congr_fun h_moved f
    have h_2 : aeval Y f = MvPolynomial.map ρ0 F := DFunLike.congr_fun h_plain f
    have h_w : ((γ.mapDomain (fun i : ℕ ↦ (c x, i)) + l).prod fun (p : Φ × ℕ) (k : ℕ) ↦
          B (p.1, p.2, p.2) ^ k) =
        C (W * l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b0 (p.1, p.2, p.2) ^ k) := by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _), map_mul]
      simp only [W, B, map_finsuppProd, map_pow]
    rw [h_1, h_2, h_w] at h
    exact h
  have h_reg : IsRegular W :=
    IsRegular.prod fun j _ ↦ MvPolynomial.isRegular_X_pow _
  have h_eq : ρ1 (F.coeff γ) * W =
      ((l.prod fun (p : Φ × ℕ) (k : ℕ) ↦ b0 (p.1, p.2, p.2) ^ k) * ρ0 (F.coeff γ)) * W := by
    rw [← h_lead.coeff_eq, h_semi, coeff_C_mul, coeff_map]
    ring
  exact h_reg.right h_eq

end New.GL

end Interlacing

/-!
## The basis theorem and the character identity
-/

section MinorBasis

open MvPolynomial Finset MonomialOrder Submodule Finsupp Nat

namespace New.GL

/-- A standard family of fillings `I` for rows coloured by `c` and columns `j` of colour `τ j` and
height `h j`: each `I i` (a `ColouredTableau`) gives column `j` an `h j`-tuple of rows of colour
`τ j`; `minorProduct R (I i)` is the product of the minors on these rows and the first `h j`
columns. -/
structure IsStdMinorFamily {Φ J m ι : Type} [Fintype m] [Fintype J] [Fintype ι]
    {c : m → Φ} {τ : J → Φ} {h : J → ℕ} (I : ι → ColouredTableau c τ h) : Prop where
  /-- Over every commutative ring the products of minors are linearly independent. -/
  linearIndependent (R : Type) [CommRing R] :
    LinearIndependent R fun i : ι ↦ minorProduct R (I i)
  /-- Over every commutative ring the span of the products of minors contains the
  semi-invariants of weight `columnWeight τ h`. -/
  nabla_le_span (R : Type) [CommRing R] :
    nabla R c (columnWeight τ h) ≤ span R (Set.range fun i : ι ↦ minorProduct R (I i))
  /-- If `t` is the only colour and `e` enumerates the rows, then the sum over the fillings of the
  products of the `x a` over their entries `a`, times the alternant of the zero weight, is the
  alternant of the weight `columnWeight τ h (t, ·)`. -/
  character [Subsingleton Φ] (t : Φ) (N : ℕ) (e : Fin N ≃ m) (x : m → ℂ) :
    (∑ i : ι, ∏ j : J, ∏ s : Fin (h j), x (I i j s)) * alternant (x ∘ e) 0 =
      alternant (x ∘ e) fun k : ℕ ↦ columnWeight τ h (t, k)

section LeadingTerms

variable {Φ m R : Type} [DecidableEq m] [CommRing R] {y : m}

/-- A combination of polynomials with leading terms at one exponent has the combination of the
leading coefficients there. -/
lemma HasLeadingTerm.rowExpansion_combination {ι : Type} {γ : ℕ →₀ ℕ} {p : ι → MatrixPoly m R}
    {q : ι → MatrixPoly {a : m // a ≠ y} R}
    (h_lead : ∀ i : ι, HasLeadingTerm (rowExpansion y (p i)) γ (q i)) (a : ι →₀ R) :
    HasLeadingTerm (rowExpansion y (a.sum fun (i : ι) (r : R) ↦ r • p i)) γ
      (a.sum fun (i : ι) (r : R) ↦ r • q i) := by
  have h_map : rowExpansion y (a.sum fun (i : ι) (r : R) ↦ r • p i) =
      ∑ i ∈ a.support, a i • rowExpansion y (p i) := by
    rw [Finsupp.sum, map_sum]
    exact sum_congr rfl fun i _ ↦ map_smul _ _ _
  have h_coeff (d : ℕ →₀ ℕ) : (rowExpansion y (a.sum fun (i : ι) (r : R) ↦ r • p i)).coeff d =
      ∑ i ∈ a.support, a i • (rowExpansion y (p i)).coeff d := by
    rw [h_map, MvPolynomial.coeff_sum]
    exact sum_congr rfl fun i _ ↦ coeff_smul _ _ _
  refine ⟨degree_le_iff.mpr fun d hd ↦ not_lt.mp fun h_above ↦ MvPolynomial.mem_support_iff.mp hd ?_, ?_⟩
  · rw [h_coeff]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [coeff_eq_zero_of_lt ((h_lead i).degree_le.trans_lt h_above), smul_zero]
  · rw [h_coeff]
    exact sum_congr rfl fun i _ ↦ by rw [(h_lead i).coeff_eq]

/-- Triangular elimination: families with leading terms at distinct exponents are independent if
the leading coefficients at each exponent are. -/
lemma linearIndependent_of_hasLeadingTerm {Γ : Finset (ℕ →₀ ℕ)} {ι : Γ → Type}
    {p : ∀ γ : Γ, ι γ → MatrixPoly m R} {q : ∀ γ : Γ, ι γ → MatrixPoly {a : m // a ≠ y} R}
    (h_lead : ∀ (γ : Γ) (i : ι γ), HasLeadingTerm (rowExpansion y (p γ i)) γ (q γ i))
    (h_indep : ∀ γ : Γ, LinearIndependent R (q γ)) :
    LinearIndependent R fun i : Σ γ : Γ, ι γ ↦ p i.fst i.snd := by
  classical
  refine linearIndependent_iff'.mpr fun s a h_rel z hz ↦ by_contra fun h_ne ↦ ?_
  -- take the largest exponent with a nonzero coefficient
  obtain ⟨w, hw, h_max⟩ := (s.filter (a · ≠ 0)).exists_max_image
    (fun w ↦ columnOrder.toSyn (w.1 : ℕ →₀ ℕ)) ⟨z, mem_filter.mpr ⟨hz, h_ne⟩⟩
  obtain ⟨hw_s, hw_ne⟩ := mem_filter.mp hw
  obtain ⟨γ, i⟩ := w
  let v (w : Σ γ : Γ, ι γ) : MatrixPoly {a : m // a ≠ y} R :=
    a w • (rowExpansion y (p w.1 w.2)).coeff (γ : ℕ →₀ ℕ)
  have h_all : ∑ w ∈ s, v w = 0 := by
    have h := congrArg (fun f ↦ (rowExpansion y f).coeff (γ : ℕ →₀ ℕ)) h_rel
    simp only [map_sum, map_smul, MvPolynomial.coeff_sum, coeff_smul, map_zero,
      MvPolynomial.coeff_zero] at h
    exact h
  have h_other : ∀ w ∈ s, w ∉ Set.range (Sigma.mk γ) → v w = 0 := by
    intro w hws hw_out
    by_cases ha : a w = 0
    · simp only [v, ha, zero_smul]
    have h_neq : w.1 ≠ γ := by
      intro h
      obtain ⟨δ, j⟩ := w
      dsimp only at h
      subst h
      exact hw_out ⟨j, rfl⟩
    have h_lt : (w.1 : ℕ →₀ ℕ) ≺[columnOrder] (γ : ℕ →₀ ℕ) :=
      lt_of_le_of_ne (h_max w (mem_filter.mpr ⟨hws, ha⟩))
        fun h ↦ h_neq (Subtype.ext (columnOrder.toSyn.injective h))
    simp only [v, coeff_eq_zero_of_lt ((h_lead w.1 w.2).degree_le.trans_lt h_lt), smul_zero]
  have h_inj : Set.InjOn (Sigma.mk (β := ι) γ) (Sigma.mk γ ⁻¹' (s : Set (Σ γ : Γ, ι γ))) :=
    sigma_mk_injective.injOn
  have h_fibre : ∑ j ∈ s.preimage (Sigma.mk γ) h_inj, a ⟨γ, j⟩ • q γ j = 0 := by
    rw [← h_all, ← sum_preimage (Sigma.mk γ) s h_inj v h_other]
    exact sum_congr rfl fun j _ ↦ by simp only [v, (h_lead γ j).coeff_eq]
  exact hw_ne (linearIndependent_iff'.mp (h_indep γ) _ _ h_fibre i (mem_preimage.mpr hw_s))

/-- Semi-invariants with all allowed leading exponents, whose leading coefficients span the smaller
semi-invariants, span: subtract to lower the leading exponent. -/
lemma nabla_le_span_of_hasLeadingTerm {c : m → Φ} {l : Φ × ℕ →₀ ℕ}
    {ι : interlacing (l.curry (c y)) → Type} {l' : interlacing (l.curry (c y)) → Φ × ℕ →₀ ℕ}
    {p : ∀ γ : interlacing (l.curry (c y)), ι γ → MatrixPoly m R}
    {q : ∀ γ : interlacing (l.curry (c y)), ι γ → MatrixPoly {a : m // a ≠ y} R}
    (h_weight : ∀ γ : interlacing (l.curry (c y)),
      l = γ.val.mapDomain (fun k : ℕ ↦ (c y, k)) + l' γ)
    (h_mem : ∀ (γ : interlacing (l.curry (c y))) (i : ι γ), p γ i ∈ nabla R c l)
    (h_lead : ∀ (γ : interlacing (l.curry (c y))) (i : ι γ),
      HasLeadingTerm (rowExpansion y (p γ i)) γ (q γ i))
    (h_span : ∀ γ : interlacing (l.curry (c y)),
      nabla R (fun a : {a : m // a ≠ y} ↦ c a) (l' γ) ≤ span R (Set.range (q γ))) :
    nabla R c l ≤
      span R (Set.range fun i : Σ γ : interlacing (l.curry (c y)), ι γ ↦ p i.fst i.snd) := by
  set P := span R (Set.range fun i : Σ γ : interlacing (l.curry (c y)), ι γ ↦ p i.fst i.snd) with hP
  have key : ∀ (d : columnOrder.syn) (f : MatrixPoly m R), f ∈ nabla R c l →
      columnOrder.toSyn (columnOrder.degree (rowExpansion y f)) = d → f ∈ P := by
    intro d
    induction d using WellFoundedLT.induction with
    | ind d ih =>
      intro f hf hd
      set γ0 := columnOrder.degree (rowExpansion y f) with hγ0
      let γ : interlacing (l.curry (c y)) := ⟨γ0, degree_rowExpansion_mem_interlacing hf⟩
      have h_top : columnOrder.leadingCoeff (rowExpansion y f) ∈
          nabla R (fun a : {a : m // a ≠ y} ↦ c a) (l' γ) :=
        HasLeadingTerm.leadingCoeff_mem_nabla (h_weight γ ▸ hf)
      obtain ⟨a, ha⟩ := mem_span_range_iff_exists_finsupp.mp (h_span γ h_top)
      set g : MatrixPoly m R := a.sum fun i r ↦ r • p γ i with hg
      have hgP : g ∈ P := sum_mem fun i _ ↦ smul_mem _ _ (subset_span ⟨⟨γ, i⟩, rfl⟩)
      have hgN : g ∈ nabla R c l := sum_mem fun i _ ↦ smul_mem _ _ (h_mem γ i)
      have hgL := HasLeadingTerm.rowExpansion_combination (h_lead γ) a
      rw [ha, ← hg] at hgL
      suffices h_rest : f - g ∈ P by
        have h := add_mem h_rest hgP
        rwa [sub_add_cancel] at h
      by_cases h_zero : rowExpansion y (f - g) = 0
      · rw [(rowExpansion y).map_eq_zero_iff.mp h_zero]
        exact zero_mem _
      have h_le : columnOrder.degree (rowExpansion y (f - g)) ≼[columnOrder] γ0 := by
        rw [map_sub]
        exact degree_sub_le.trans (sup_le le_rfl hgL.degree_le)
      have h_coeff : (rowExpansion y (f - g)).coeff γ0 = 0 := by
        have h_g : (rowExpansion y g).coeff γ0 = (rowExpansion y f).coeff γ0 := hgL.coeff_eq
        rw [map_sub, MvPolynomial.coeff_sub, h_g, sub_self]
      refine ih _ ?_ (f - g) (sub_mem hf hgN) rfl
      rw [← hd]
      refine lt_of_le_of_ne h_le fun h_eq ↦ h_zero ?_
      rw [← coeff_degree_eq_zero_iff (m := columnOrder), columnOrder.toSyn.injective h_eq]
      exact h_coeff
  exact fun f hf ↦ key _ f hf rfl

end LeadingTerms

/-- At each colour `t` the number of columns of height above `k` does not increase with `k`. -/
lemma antitone_columnWeight_curry {Φ J : Type} [Fintype J] (τ : J → Φ) (h : J → ℕ) (t : Φ) :
    Antitone ((columnWeight τ h).curry t) := by
  classical
  intro a b hab
  rw [Finsupp.curry_apply, Finsupp.curry_apply, columnWeight_apply, columnWeight_apply]
  refine card_le_card fun j hj ↦ ?_
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, lt_of_le_of_lt hab hj.2⟩

/-- With no rows there is a standard family: the empty filling if all heights are zero, and the
empty family otherwise. -/
lemma exists_isStdMinorFamily_of_isEmpty {Φ J m : Type} [Fintype m] [IsEmpty m] [Fintype J]
    (c : m → Φ) (τ : J → Φ) (h : J → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (I : ι → ColouredTableau c τ h), IsStdMinorFamily I := by
  classical
  have h_N {N : ℕ} (e : Fin N ≃ m) : N = 0 := by
    by_contra hN
    exact isEmptyElim (e ⟨0, Nat.pos_of_ne_zero hN⟩)
  by_cases h0 : ∀ j, h j = 0
  · have h_empty (j : J) : IsEmpty (Fin (h j)) := by
      rw [h0 j]
      infer_instance
    let I : Unit → ColouredTableau c τ h := fun _ j s ↦ (h_empty j).elim s
    have h_one (R : Type) [CommRing R] : minorProduct R (I ()) = 1 :=
      prod_eq_one fun j _ ↦ by
        have := h_empty j
        exact Matrix.det_isEmpty
    have h_weight : columnWeight τ h = 0 :=
      sum_eq_zero fun j _ ↦ by rw [h0 j, sum_range_zero]
    refine ⟨Unit, inferInstance, I, ⟨fun R _ ↦ ?_, fun R _ f _ ↦ ?_, fun t N e x ↦ ?_⟩⟩
    · refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
      rw [Fintype.sum_unique, show (default : Unit) = () from rfl, h_one, smul_eq_C_mul,
        mul_one, C_eq_zero] at hg
      exact hg
    · obtain ⟨r, rfl⟩ : ∃ r : R, f = C r := C_surjective (m × ℕ) f |>.imp fun _ h ↦ h.symm
      have h_C : (C r : MatrixPoly m R) = r • minorProduct R (I ()) := by
        rw [h_one, smul_eq_C_mul, mul_one]
      rw [h_C]
      exact smul_mem _ _ (subset_span ⟨(), rfl⟩)
    · obtain rfl := h_N e
      have h_prod : ∀ j, ∏ s : Fin (h j), x (I () j s) = 1 := fun j ↦ by
        have := h_empty j
        exact Fintype.prod_empty _
      simp [alternant, h_weight, h_prod]
  · obtain ⟨j0, hj0⟩ := not_forall.mp h0
    have h_pos : columnWeight τ h (τ j0, 0) ≠ 0 := by
      rw [columnWeight_apply]
      exact card_ne_zero.mpr ⟨j0, mem_filter.mpr ⟨mem_univ _, rfl, Nat.pos_of_ne_zero hj0⟩⟩
    refine ⟨Empty, inferInstance, fun i ↦ i.elim,
      ⟨fun R _ ↦ linearIndependent_empty_type, fun R _ f hf ↦ ?_, fun t N e x ↦ ?_⟩⟩
    · obtain ⟨r, rfl⟩ : ∃ r : R, f = C r := C_surjective (m × ℕ) f |>.imp fun _ h ↦ h.symm
      -- the zero column operation multiplies a constant by `0`
      have h_semi := mem_nabla.mp hf R 0 0
      have h_zero : ((columnWeight τ h).prod
          fun (p : Φ × ℕ) (k : ℕ) ↦ (0 : Φ × ℕ × ℕ → R) (p.1, p.2, p.2) ^ k) = 0 :=
        prod_eq_zero (Finsupp.mem_support_iff.mpr h_pos) (zero_pow h_pos)
      rw [h_zero, zero_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h_semi
      rw [h_semi, map_zero]
      exact zero_mem _
    · obtain rfl := h_N e
      have h_t : columnWeight τ h (t, 0) ≠ 0 := Subsingleton.elim (τ j0) t ▸ h_pos
      rw [univ_eq_empty, sum_empty, zero_mul, alternant, if_neg h_t]

/-- There is a family of coloured fillings whose minor products are a basis of the semi-invariants
over every ring, with the character given by Weyl's quotient of alternants. -/
lemma exists_isStdMinorFamily {Φ J m : Type} [Fintype m] [Fintype J] (c : m → Φ)
    (τ : J → Φ) (h : J → ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (I : ι → ColouredTableau c τ h), IsStdMinorFamily I := by
  classical
  induction h_card : Nat.card m using Nat.strongRec generalizing m h with | ind n ih => ?_
  rcases isEmpty_or_nonempty m with hm | ⟨⟨y⟩⟩
  · exact exists_isStdMinorFamily_of_isEmpty c τ h
  let Γ := interlacing ((columnWeight τ h).curry (c y))
  choose k h_weight lift h_lift h_entries using
    fun γ : Γ ↦ exists_bordering (c := c) (x := y) (τ := τ) h γ.prop
  have h_fewer : Nat.card {a : m // a ≠ y} < n :=
    h_card ▸ Finite.card_subtype_lt (x := y) (not_not_intro rfl)
  choose ι hι I hI using fun γ : Γ ↦
    ih _ h_fewer (fun a : {a : m // a ≠ y} ↦ c a) (k γ) rfl
  let K (γ : Γ) (i : ι γ) : ColouredTableau c τ h := lift γ (I γ i)
  have h_lead (R : Type) [CommRing R] (γ : Γ) (i : ι γ) :
      HasLeadingTerm (rowExpansion y (minorProduct R (K γ i))) γ (minorProduct R (I γ i)) :=
    h_lift γ (I γ i) R
  refine ⟨Σ γ : Γ, ι γ, inferInstance, fun i ↦ K i.1 i.2, ⟨fun R _ ↦ ?_, fun R _ ↦ ?_, ?_⟩⟩
  · exact linearIndependent_of_hasLeadingTerm (p := fun γ i ↦ minorProduct R (K γ i))
      (h_lead R) fun γ ↦ (hI γ).linearIndependent R
  · exact nabla_le_span_of_hasLeadingTerm (p := fun γ i ↦ minorProduct R (K γ i))
      h_weight (fun γ i ↦ minorProduct_mem_nabla (K γ i)) (h_lead R)
      fun γ ↦ (hI γ).nabla_le_span R
  · intro _ t N e x
    obtain rfl : t = c y := Subsingleton.elim _ _
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := by
      have h_pos : 0 < N := (e.symm y).pos
      exact ⟨N - 1, by omega⟩
    set i0 := e.symm y with hi0
    have h_ei : e i0 = y := e.apply_symm_apply y
    -- the other rows, enumerated by `e` with `y` left out
    have h_ne (j : Fin N) : e (i0.succAbove j) ≠ y := fun hj ↦
      Fin.succAbove_ne i0 j (e.injective (hj.trans h_ei.symm))
    have h_bij : Function.Bijective fun j : Fin N ↦
        (⟨e (i0.succAbove j), h_ne j⟩ : {a : m // a ≠ y}) := by
      refine ⟨fun j j' hj ↦ Fin.succAbove_right_injective (e.injective (congrArg Subtype.val hj)),
        fun a ↦ ?_⟩
      have h_a : e.symm a.1 ≠ i0 := fun h' ↦ a.2 (e.symm.injective h')
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h_a
      exact ⟨j, Subtype.ext (by simp only [hj, e.apply_symm_apply])⟩
    let e' : Fin N ≃ {a : m // a ≠ y} := Equiv.ofBijective _ h_bij
    have h_rest (γ : Γ) : (∑ i : ι γ, ∏ j : J, ∏ s : Fin (k γ j), x (I γ i j s)) *
          alternant ((x ∘ e) ∘ i0.succAbove) 0 =
        alternant ((x ∘ e) ∘ i0.succAbove)
          (⇑((columnWeight τ h).curry (c y)) - ⇑(γ : ℕ →₀ ℕ)) := by
      have h_low : (⇑((columnWeight τ h).curry (c y)) - ⇑(γ : ℕ →₀ ℕ)) =
          fun n : ℕ ↦ columnWeight τ (k γ) (c y, n) := by
        funext a
        have h_map : ((γ : ℕ →₀ ℕ).mapDomain fun i : ℕ ↦ (c y, i)) (c y, a) =
            (γ : ℕ →₀ ℕ) a :=
          Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective _) _ _
        rw [Pi.sub_apply, Finsupp.curry_apply, h_weight γ, Finsupp.add_apply, h_map,
          Nat.add_sub_cancel_left]
      rw [h_low]
      exact (hI γ).character (c y) N e' fun a ↦ x a
    have h_sum : (∑ i : Σ γ : Γ, ι γ, ∏ j : J, ∏ s : Fin (h j), x (K i.1 i.2 j s)) =
        ∑ γ : Γ, x y ^ Finsupp.degree (γ : ℕ →₀ ℕ) *
          ∑ i : ι γ, ∏ j : J, ∏ s : Fin (k γ j), x (I γ i j s) := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun γ _ ↦ ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun i _ ↦ h_entries γ (I γ i) x
    have h_only : interlacing 0 = {0} := by
      ext γ
      rw [mem_interlacing_iff, mem_singleton, Finsupp.ext_iff]
      simp
    have h_x : (x ∘ e) i0 = x y := by rw [Function.comp_apply, h_ei]
    change _ * alternant (x ∘ e) ⇑(0 : ℕ →₀ ℕ) =
      alternant (x ∘ e) ⇑((columnWeight τ h).curry (c y))
    rw [h_sum, alternant_succ _ (antitone_columnWeight_curry τ h (c y)) i0,
      alternant_succ 0 antitone_const i0, h_only, sum_singleton, map_zero, pow_zero, one_mul, h_x,
      ← (interlacing ((columnWeight τ h).curry (c y))).sum_coe_sort]
    have h_zero : (⇑(0 : ℕ →₀ ℕ) - ⇑(0 : ℕ →₀ ℕ)) = (0 : ℕ → ℕ) := by
      funext a
      simp
    simp only [Finsupp.coe_tsub, h_zero]
    rw [mul_left_comm, Finset.sum_mul]
    congr 1
    exact sum_congr rfl fun γ _ ↦ by rw [mul_assoc, h_rest]

end New.GL

end MinorBasis

end
