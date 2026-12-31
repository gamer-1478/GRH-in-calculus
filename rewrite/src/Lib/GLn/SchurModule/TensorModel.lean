import Lib.GLn.SchurModule.SchurMatrix
import Lib.General.LinearAlgebra.MinorProducts

/-!
# The Weyl module inside the tensors of its diagram

Model: vectors indexed by column fillings `New.ColumnFilling` (an increasing sequence of rows in
each column). The explicit integer matrix `New.fillingMatrix` embeds the Weyl module; its left
inverse is the matrix of the minors of the identity on the standard fillings. A matrix `z` acts on
tensors by `New.minorsMatrix` (Cauchy–Binet in each column) and on the Weyl module by `New.schur`,
and the embedding intertwines the two.
-/

noncomputable section

open MvPolynomial Finset Matrix Fintype Function New «GL»

namespace New

section Tensors

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}

/-- The strictly increasing sequences of length `h` in `Fin N`. -/
abbrev IncreasingMap (N h : ℕ) : Type := {f : Fin h → Fin N // StrictMono f}

/-- Cauchy–Binet as a sum over increasing sequences. -/
lemma det_mul_eq_sum_increasing {N h : ℕ}
    (A : Matrix (Fin h) (Fin N) R) (B : Matrix (Fin N) (Fin h) R) :
    (A * B).det =
      ∑ I : IncreasingMap N h, (A.submatrix id I.val).det * (B.submatrix I.val id).det := by
  let e : IncreasingMap N h ≃ Set.powersetCard (Fin N) h :=
    { toFun := fun I ↦ Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono I.1 I.2)
      invFun := fun S ↦ ⟨Set.powersetCard.ofFinEmbEquiv.symm S,
        (Set.powersetCard.ofFinEmbEquiv.symm S).strictMono⟩
      left_inv := fun I ↦ Subtype.ext <|
        (congrArg DFunLike.coe (Set.powersetCard.ofFinEmbEquiv.symm_apply_apply
          (OrderEmbedding.ofStrictMono I.1 I.2))).trans rfl
      right_inv := fun S ↦ by
        refine (congrArg Set.powersetCard.ofFinEmbEquiv ?_).trans
          (Set.powersetCard.ofFinEmbEquiv.apply_symm_apply S)
        exact DFunLike.ext _ _ fun _ ↦ rfl }
  have h_enum (I : IncreasingMap N h) : ⇑(enumSubset (e I)) = I.1 :=
    congrArg Subtype.val (e.symm_apply_apply I)
  rw [det_mul_eq_sum_minors, ← e.sum_comp]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [h_enum, mul_comm]

/-- The determinant of `c y`, with `y` the first `h` columns of the variables at `τ`, is the sum
over increasing row numbers of the products of minors. -/
lemma det_sum_smul_X (τ : Φ) {h : ℕ} (c : Matrix (Fin h) (n τ) R) :
    (of fun s t : Fin h ↦ ∑ a : n τ, c s a • X (R := R) ((⟨τ, a⟩ : Σ τ : Φ, n τ), (t : ℕ))).det =
      ∑ I : IncreasingMap (rankAt n τ) h, (c.submatrix id ((rowEquivFin n τ).symm ∘ I.val)).det •
        minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val) := by
  let A : Matrix (Fin h) (Fin (rankAt n τ)) (MatrixPoly (Σ τ : Φ, n τ) R) :=
    of fun s a ↦ C (c s ((rowEquivFin n τ).symm a))
  let B : Matrix (Fin (rankAt n τ)) (Fin h) (MatrixPoly (Σ τ : Φ, n τ) R) :=
    of fun a t ↦ X (⟨τ, (rowEquivFin n τ).symm a⟩, (t : ℕ))
  have h_prod : (of fun s t : Fin h ↦
      ∑ a : n τ, c s a • X (R := R) ((⟨τ, a⟩ : Σ τ : Φ, n τ), (t : ℕ))) = A * B := by
    ext s t : 1
    simp only [Matrix.mul_apply, A, B, of_apply, smul_eq_C_mul]
    exact ((rowEquivFin n τ).symm.sum_comp fun a ↦ C (c s a) * X (⟨τ, a⟩, (t : ℕ))).symm
  rw [h_prod, det_mul_eq_sum_increasing]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [smul_eq_C_mul, RingHom.map_det]
  rfl

variable (n κ) in
/-- The index set of the basis tensors: an increasing sequence of `h` row numbers for each column of
height `h`. -/
abbrev ColumnFilling : Type :=
  ∀ (τ : Φ) (h : Fin (rankAt n τ)), Fin (κ τ h) → IncreasingMap (rankAt n τ) h

/-- The tableau of a column filling at `τ`. -/
def fillingRows (T : ColumnFilling n κ) (τ : Φ) : Tableau (n τ) (rankAt n τ) (κ τ) :=
  fun (h : Fin (rankAt n τ)) (j : Fin (κ τ h)) (s : Fin h) ↦ (rowEquivFin n τ).symm ((T τ h j).1 s)

variable [Fintype Φ]

variable (R) in
/-- The product of the minors of the variables on the columns of a filling. -/
def fillingPoly (T : ColumnFilling n κ) : MatrixPoly (Σ τ : Φ, n τ) R :=
  ∏ τ : Φ, tableauPoly R (Sigma.mk τ) (fillingRows T τ)

variable (κ) in
/-- The matrix by which `z` acts on tensors: products over the columns of minors of `z τ`. -/
def minorsMatrix (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    Matrix (ColumnFilling n κ) (ColumnFilling n κ) R :=
  of fun T T' : ColumnFilling n κ ↦ ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
    ((z τ).submatrix (fillingRows T τ h j) (fillingRows T' τ h j)).det

end Tensors

section Action

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ]

lemma minorsMatrix_transpose (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    minorsMatrix κ (fun τ : Φ ↦ (z τ)ᵀ) = (minorsMatrix κ z)ᵀ := by
  refine Matrix.ext fun T T' ↦ Finset.prod_congr rfl fun τ _ ↦
    Finset.prod_congr rfl fun h _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← det_transpose, transpose_submatrix, transpose_transpose]

variable [DecidableEq Φ]

omit [DecidableEq Φ] [Fintype Φ] in
/-- Cauchy–Binet for the substitution `y ↦ z y` in one minor. -/
lemma rowSubst_minor_comp_sigmaMk (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (τ : Φ) {h : ℕ}
    (J : Fin h → n τ) :
    rowSubst z (minor R (Sigma.mk τ ∘ J)) = ∑ I : IncreasingMap (rankAt n τ) h,
      ((z τ).submatrix J ((rowEquivFin n τ).symm ∘ I.val)).det •
        minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.val) := by
  have h_mat : rowSubst z (minor R (Sigma.mk τ ∘ J)) =
      (of fun s t : Fin h ↦
        ∑ a : n τ, z τ (J s) a • X (R := R) ((⟨τ, a⟩ : Σ τ : Φ, n τ), (t : ℕ))).det := by
    rw [minor, AlgHom.map_det]
    congr 1
    ext s t : 1
    exact aeval_X _ _
  rw [h_mat]
  exact det_sum_smul_X τ ((z τ).submatrix J id)

/-- Multilinearity of a product: expand every factor, then choose one term in each. -/
private lemma prod_eq_sum_of_expansion {ι A : Type*} [Fintype ι] [DecidableEq ι] [CommRing A]
    [Algebra R A] {J : ι → Type*} [∀ i, Fintype (J i)] (f : ι → A) (c : ∀ i, J i → R)
    (g : ∀ i, J i → A) (h : ∀ i, f i = ∑ a, c i a • g i a) :
    ∏ i, f i = ∑ x : ∀ i, J i, (∏ i, c i (x i)) • ∏ i, g i (x i) := by
  rw [Finset.prod_congr rfl fun i _ ↦ h i, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.prod_smul _ _ _

/-- The substitution `y ↦ z y` in a product of minors, expanded in the column fillings. -/
lemma rowSubst_prod_tableauPoly (z : ∀ τ : Φ, Matrix (n τ) (n τ) R)
    (U : ∀ τ : Φ, Tableau (n τ) (rankAt n τ) (κ τ)) :
    rowSubst z (∏ τ : Φ, tableauPoly R (Sigma.mk τ) (U τ)) =
      ∑ T : ColumnFilling n κ, (∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ((z τ).submatrix (U τ h j) (fillingRows T τ h j)).det) • fillingPoly R T := by
  simp only [tableauPoly, map_prod]
  -- multilinearity place by place, then height by height, then column by column
  refine prod_eq_sum_of_expansion
    (J := fun τ : Φ ↦ ∀ h : Fin (rankAt n τ), Fin (κ τ h) → IncreasingMap (rankAt n τ) h) _
    (fun τ x ↦ ∏ h, ∏ j, ((z τ).submatrix (U τ h j) ((rowEquivFin n τ).symm ∘ (x h j).1)).det)
    (fun τ x ↦ ∏ h, ∏ j, minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ (x h j).1)) fun τ ↦ ?_
  refine prod_eq_sum_of_expansion
    (J := fun h : Fin (rankAt n τ) ↦ Fin (κ τ h) → IncreasingMap (rankAt n τ) h) _
    (fun h x ↦ ∏ j, ((z τ).submatrix (U τ h j) ((rowEquivFin n τ).symm ∘ (x j).1)).det)
    (fun h x ↦ ∏ j, minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ (x j).1)) fun h ↦ ?_
  exact prod_eq_sum_of_expansion _
    (fun j I ↦ ((z τ).submatrix (U τ h j) ((rowEquivFin n τ).symm ∘ I.1)).det)
    (fun _ I ↦ minor R (Sigma.mk τ ∘ (rowEquivFin n τ).symm ∘ I.1))
    fun j ↦ rowSubst_minor_comp_sigmaMk z τ (U τ h j)

lemma rowSubst_fillingPoly (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (T : ColumnFilling n κ) :
    rowSubst z (fillingPoly R T) =
      ∑ T' : ColumnFilling n κ, minorsMatrix κ z T T' • fillingPoly R T' :=
  rowSubst_prod_tableauPoly z (fillingRows T)

end Action

section Embedding

variable {Φ R : Type} [CommRing R] {n : Φ → Type} [∀ τ : Φ, Fintype (n τ)] {κ : Φ → ℕ → ℕ}
  [Fintype Φ] [DecidableEq Φ] [∀ τ : Φ, DecidableEq (n τ)]

variable (n κ) in
/-- The integral matrix of the embedding of the Weyl module into tensors: row `T` holds the
coordinates of the product of minors of `T` in the standard basis. -/
def fillingMatrix : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) ℤ :=
  of fun T : ColumnFilling n κ ↦ invFun (nablaCombination (R := ℤ) κ) (fillingPoly ℤ T)

variable (R n κ) in
/-- The matrix `fillingMatrix` with its entries mapped into `R`. -/
abbrev fillingMatrixOver : Matrix (ColumnFilling n κ) (WeylIndexFamily n κ) R :=
  (fillingMatrix n κ).map (Int.cast : ℤ → R)

lemma fillingMatrixOver_int : fillingMatrixOver ℤ n κ = fillingMatrix n κ :=
  Matrix.ext fun _ _ ↦ Int.cast_id

/-- Row `T` of the embedding is the coordinate vector of the product of minors of `T`. -/
lemma nablaCombination_fillingMatrixOver (T : ColumnFilling n κ) :
    nablaCombination κ (fillingMatrixOver R n κ T : WeylIndexFamily n κ → R) = fillingPoly R T := by
  have h_int : ∑ i : WeylIndexFamily n κ, fillingMatrix n κ T i • nablaBasis ℤ n κ i =
      fillingPoly ℤ T :=
    sum_coords_nablaBasis (prod_tableauPoly_mem_nabla (T := fillingRows T))
  have h_poly : MvPolynomial.map (Int.castRingHom R) (fillingPoly ℤ T) = fillingPoly R T := by
    simp only [fillingPoly, tableauPoly, map_prod, minor, RingHom.map_det]
    exact Finset.prod_congr rfl fun τ _ ↦ Finset.prod_congr rfl fun h _ ↦
      Finset.prod_congr rfl fun j _ ↦ congrArg det (Matrix.ext fun a b ↦ map_X _ _)
  rw [Fintype.linearCombination_apply, ← h_poly, ← h_int, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_zsmul, map_nablaBasis, Matrix.map_apply, Int.cast_smul_eq_zsmul]

/-- The embedding takes the evaluation vector at `y` to the tensor of `y`. -/
lemma fillingMatrixOver_mulVec_weylEval (y : (Σ τ : Φ, n τ) × ℕ → R) (T : ColumnFilling n κ) :
    (fillingMatrixOver R n κ *ᵥ weylEval n κ y) T = eval y (fillingPoly R T) := by
  rw [← nablaCombination_fillingMatrixOver T, Fintype.linearCombination_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [smul_eval]
    rfl

lemma nablaCombination_transpose_mulVec (v : ColumnFilling n κ → R) :
    nablaCombination κ ((fillingMatrixOver R n κ)ᵀ *ᵥ v) =
      ∑ T : ColumnFilling n κ, v T • fillingPoly R T := by
  have h : (fillingMatrixOver R n κ)ᵀ *ᵥ v =
      ∑ T : ColumnFilling n κ, v T • fillingMatrixOver R n κ T := by
    funext i
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [map_smul, nablaCombination_fillingMatrixOver]

lemma nablaCombination_schur_row (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) (i : WeylIndexFamily n κ) :
    nablaCombination κ (schur κ z i) = rowSubst z (nablaBasis R n κ i) := by
  rw [← sum_schur_smul_nablaBasis FitsRanks.refl z i, Fintype.linearCombination_apply]
  simp only [schurDetExp_self, detPow_zero, mul_one]

/-- The embedding intertwines the action on the Weyl module with the action on tensors. -/
lemma fillingMatrixOver_mul_schur (z : ∀ τ : Φ, Matrix (n τ) (n τ) R) :
    fillingMatrixOver R n κ * schur κ z = minorsMatrix κ z * fillingMatrixOver R n κ := by
  have h_rows {α : Type} [Fintype α] (M : Matrix (ColumnFilling n κ) α R)
      (N : Matrix α (WeylIndexFamily n κ) R) (T : ColumnFilling n κ) :
      nablaCombination κ ((M * N) T) = ∑ a, M T a • nablaCombination κ (N a) := by
    have h : (M * N) T = ∑ a, M T a • N a := by
      funext i
      rw [Finset.sum_apply]
      rfl
    rw [h, map_sum]
    exact Finset.sum_congr rfl fun a _ ↦ map_smul _ _ _
  refine funext fun T : ColumnFilling n κ ↦ nablaCombination_injective ?_
  have h_left : ∑ i, fillingMatrixOver R n κ T i • nablaCombination κ (schur κ z i) =
      rowSubst z (fillingPoly R T) := by
    rw [← nablaCombination_fillingMatrixOver T, Fintype.linearCombination_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, nablaCombination_schur_row]
  rw [h_rows, h_rows, h_left, rowSubst_fillingPoly]
  exact Finset.sum_congr rfl fun T' _ ↦ by rw [nablaCombination_fillingMatrixOver]

/-- A standard basis product, expanded in the column fillings by the minors of the identity. -/
private lemma nablaBasis_eq_sum_fillingPoly (i : WeylIndexFamily n κ) :
    nablaBasis R n κ i =
      ∑ T : ColumnFilling n κ, (∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
        ((1 : Matrix (n τ) (n τ) R).submatrix ((i τ).val h j) (fillingRows T τ h j)).det) •
          fillingPoly R T :=
  (rowSubst_one _).symm.trans (rowSubst_prod_tableauPoly (fun _ ↦ 1) fun τ : Φ ↦ (i τ).val)

variable (R n κ) in
/-- The semi-invariants are spanned by the products of minors of the column fillings. -/
lemma span_fillingPoly :
    Submodule.span R (Set.range fun T : ColumnFilling n κ ↦ fillingPoly R T) =
      nablaFamily R n κ := by
  apply le_antisymm
  · exact Submodule.span_le.2 <| Set.range_subset_iff.2 fun T ↦
      prod_tableauPoly_mem_nabla (T := fillingRows T)
  · rw [← range_nablaCombination, Fintype.range_linearCombination]
    refine Submodule.span_le.2 <| Set.range_subset_iff.2 fun i ↦ ?_
    rw [nablaBasis_eq_sum_fillingPoly]
    exact Submodule.sum_mem _ fun T _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, rfl⟩)

/-- The embedding has an integral left inverse, written down from the minors of the identity
matrices. -/
lemma exists_fillingMatrix_leftInverse :
    ∃ Q : Matrix (WeylIndexFamily n κ) (ColumnFilling n κ) ℤ, Q * fillingMatrix n κ = 1 := by
  let Q : Matrix (WeylIndexFamily n κ) (ColumnFilling n κ) ℤ :=
    of fun i T ↦ ∏ τ : Φ, ∏ h : Fin (rankAt n τ), ∏ j : Fin (κ τ h),
      ((1 : Matrix (n τ) (n τ) ℤ).submatrix ((i τ).val h j) (fillingRows T τ h j)).det
  refine ⟨Q, funext fun i : WeylIndexFamily n κ ↦ nablaCombination_injective ?_⟩
  have h_row : (Q * fillingMatrix n κ) i = (fillingMatrixOver ℤ n κ)ᵀ *ᵥ Q i := by
    rw [fillingMatrixOver_int]
    funext j
    exact Finset.sum_congr rfl fun T _ ↦ mul_comm _ _
  have h_one : nablaCombination κ ((1 : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℤ) i) =
      nablaBasis ℤ n κ i := by
    rw [Fintype.linearCombination_apply, Finset.sum_eq_single i]
    · rw [one_apply_eq, one_smul]
    · intro j _ hj
      rw [one_apply_ne hj.symm, zero_smul]
    · exact fun h ↦ absurd (Finset.mem_univ i) h
  rw [h_row, nablaCombination_transpose_mulVec, h_one]
  exact (nablaBasis_eq_sum_fillingPoly i).symm

variable (n κ) in
/-- Over an infinite field, the image of the Weyl module in tensors is the span of the tensors of
arrays. -/
lemma range_fillingMatrixOver_eq_span (K : Type) [Field K] [Infinite K] :
    LinearMap.range (fillingMatrixOver K n κ).mulVecLin =
      Submodule.span K (Set.range fun (y : (Σ τ : Φ, n τ) × ℕ → K) (T : ColumnFilling n κ) ↦
        eval y (fillingPoly K T)) := by
  -- the evaluation vectors span, because the basis polynomials are independent as functions
  have h_top : Submodule.span K (Set.range fun y : (Σ τ : Φ, n τ) × ℕ → K ↦ weylEval n κ y) =
      ⊤ := by
    by_contra h
    obtain ⟨φ, hφ, h_le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨c, rfl⟩ := (dotProductEquiv K (WeylIndexFamily n κ)).surjective φ
    have h_poly : nablaCombination κ c = 0 := MvPolynomial.funext fun y ↦ by
      have h0 : c ⬝ᵥ weylEval n κ y = 0 := h_le (Submodule.subset_span ⟨y, rfl⟩)
      rw [Fintype.linearCombination_apply, map_sum, map_zero, ← h0]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [smul_eval]
        rfl
    have h_c : c = 0 := nablaCombination_injective (h_poly.trans (map_zero _).symm)
    exact hφ (by rw [h_c, map_zero])
  have h_comp : (fun (y : (Σ τ : Φ, n τ) × ℕ → K) (T : ColumnFilling n κ) ↦
        eval y (fillingPoly K T)) =
      (fillingMatrixOver K n κ).mulVecLin ∘ fun y ↦ weylEval n κ y :=
    funext fun y ↦ funext fun T ↦ (fillingMatrixOver_mulVec_weylEval y T).symm
  rw [h_comp, Set.range_comp, ← Submodule.map_span, h_top, Submodule.map_top]

/-- An integral tensor comes from an integral vector of the Weyl module iff it lies in the rational
span of the tensors of rational arrays. -/
lemma exists_fillingMatrix_mulVec_eq_iff_mem_span (v : ColumnFilling n κ → ℤ) :
    (∃ ξ : WeylIndexFamily n κ → ℤ, fillingMatrix n κ *ᵥ ξ = v) ↔
      (fun T : ColumnFilling n κ ↦ (v T : ℚ)) ∈
        Submodule.span ℚ (Set.range fun (y : (Σ τ : Φ, n τ) × ℕ → ℚ) (T : ColumnFilling n κ) ↦
          eval y (fillingPoly ℚ T)) := by
  rw [← range_fillingMatrixOver_eq_span]
  have h_cast (ξ : WeylIndexFamily n κ → ℤ) :
      (fillingMatrixOver ℚ n κ *ᵥ fun i ↦ (ξ i : ℚ)) =
        fun T ↦ ((fillingMatrix n κ *ᵥ ξ) T : ℚ) :=
    funext fun T ↦ by
      simp only [mulVec, dotProduct, fillingMatrixOver, Matrix.map_apply, Int.cast_sum, Int.cast_mul]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨fun i ↦ ξ i, h_cast ξ⟩
  · rintro ⟨η, hη⟩
    rw [mulVecLin_apply] at hη
    obtain ⟨Q, hQ⟩ := exists_fillingMatrix_leftInverse (n := n) (κ := κ)
    have h_left : Q.map (Int.castRingHom ℚ) * fillingMatrixOver ℚ n κ = 1 := by
      have h := congrArg (fun M ↦ M.map (Int.castRingHom ℚ)) hQ
      simpa only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] using h
    -- the rational preimage is `Q v`, hence integral
    have h_η : η = fun i ↦ ((Q *ᵥ v) i : ℚ) := by
      rw [← one_mulVec η, ← h_left, ← mulVec_mulVec, hη]
      funext i
      simp only [mulVec, dotProduct, Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul]
    refine ⟨Q *ᵥ v, funext fun T ↦ Int.cast_injective (α := ℚ) ?_⟩
    rw [h_η, h_cast] at hη
    exact congrFun hη T

end Embedding

end New

end
