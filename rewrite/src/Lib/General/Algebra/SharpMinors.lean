import Lib.General.Algebra.FittingIdealsAndLengths

/-!
# Kernels modulo `a` and the smallest maximal minor

Model: the rows of `M = [A ; a·1]` are vectors in `O ^ k` and a maximal minor is the signed volume of
`k` of them.  A choice of rows whose volume has least valuation is a basis of the whole row lattice
(Cramer's rule); the kernel of `A` modulo `a` is then parametrised by an explicit integer matrix.
-/

noncomputable section

namespace New.Selmer

open Matrix Module Submodule IsDiscreteValuationRing

variable {Λ O r k : Type*} [CommRing Λ] [CommRing O] [Fintype k] [DecidableEq k]

/-- Signed volumes of `k` rows of `[A ; a·1]` (repetitions allowed). -/
def maximalMinors (A : Matrix r k Λ) (a : Λ) : Set Λ :=
  Set.range fun f : k → r ⊕ k ↦ ((A.fromRows (a • 1)).submatrix f id).det

/-- The vectors of `B ^ k` orthogonal to every row of `A`. -/
def matrixKernel (A : Matrix r k O) (B : Type*) [AddCommGroup B] [Module O B] :
    Submodule O (k → B) :=
  ⨅ i : r, LinearMap.ker (∑ j : k, A i j • LinearMap.proj j : (k → B) →ₗ[O] B)

/-- The lattice spanned by the rows of `A` and of `a · 1`. -/
def rowLattice (A : Matrix r k O) (a : O) : Submodule O (k → O) :=
  span O (Set.range (A.fromRows (a • (1 : Matrix k k O))).row)

lemma image_maximalMinors (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) :
    ev '' maximalMinors A a = maximalMinors (A.map ev) (ev a) := by
  have hM : (A.fromRows (a • (1 : Matrix k k Λ))).map ev
      = (A.map ev).fromRows (ev a • (1 : Matrix k k O)) := by
    ext i j
    cases i with
    | inl i => simp
    | inr i => by_cases h : i = j <;> simp [one_apply, h]
  have hdet : ∀ f : k → r ⊕ k,
      ev ((A.fromRows (a • 1)).submatrix f id).det
        = (((A.map ev).fromRows (ev a • 1)).submatrix f id).det := by
    intro f
    rw [RingHom.map_det, ← hM, RingHom.mapMatrix_apply, submatrix_map]
  unfold maximalMinors
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hdet)

omit [DecidableEq k] in
lemma mem_matrixKernel {A : Matrix r k O} {B : Type*} [AddCommGroup B] [Module O B] {w : k → B} :
    w ∈ matrixKernel A B ↔ ∀ i : r, ∑ j : k, A i j • w j = 0 := by
  simp [matrixKernel]

/-- The row lattice contains `a · O ^ k`. -/
lemma smul_mem_rowLattice (A : Matrix r k O) (a : O) (v : k → O) : a • v ∈ rowLattice A a := by
  have h : a • v = ∑ j, v j • (A.fromRows (a • (1 : Matrix k k O))).row (Sum.inr j) := by
    funext i
    simp [Finset.sum_apply, one_apply, mul_comm]
  rw [h]
  exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨Sum.inr j, rfl⟩)

/-- Cauchy–Binet expansion: the volume of `C * M` is a combination of the volumes of rows of `M`. -/
lemma det_mul_eq_sum_minors {m : Type*} [Fintype m] (C : Matrix k m O) (M : Matrix m k O) :
    (C * M).det = ∑ f : k → m, (∏ i, C i (f i)) * (M.submatrix f id).det := by
  have h : (C * M) = fun i ↦ ∑ t, C i t • M.row t := by
    funext i j
    simp [mul_apply, Finset.sum_apply]
  change detRowAlternating (C * M) = _
  rw [h]
  change detRowAlternating.toMultilinearMap (fun i ↦ ∑ t, C i t • M.row t) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [MultilinearMap.map_smul_univ]
  rfl

/-- A common divisor of all volumes of rows of `M` divides the volume of any frame in their span. -/
lemma dvd_det_of_forall_row_mem_span {m : Type*} {M : Matrix m k O} {N : Matrix k k O} {x : O}
    (h_minor : ∀ f : k → m, x ∣ (M.submatrix f id).det)
    (h_row : ∀ i : k, N.row i ∈ span O (Set.range M.row)) : x ∣ N.det := by
  classical
  choose c hc using fun i ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (h_row i)
  -- only finitely many rows of `M` are used
  let s : Finset m := Finset.univ.biUnion fun i ↦ (c i).support
  let C : Matrix k s O := of fun i t ↦ c i t
  have hN : N = C * M.submatrix (Subtype.val : s → m) id := by
    ext i j
    have h1 : N i j = ∑ t ∈ (c i).support, c i t * M t j := by
      have := congrFun (hc i) j
      simpa [Finsupp.sum, Finset.sum_apply, row] using this.symm
    rw [h1, mul_apply]
    change _ = ∑ t : s, c i t * M t j
    rw [Finset.sum_coe_sort s fun t ↦ c i t * M t j]
    refine Finset.sum_subset (fun t ht ↦ Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, ht⟩) ?_
    intro t _ ht
    rw [Finsupp.notMem_support_iff.1 ht, zero_mul]
  rw [hN, det_mul_eq_sum_minors]
  refine Finset.dvd_sum fun f _ ↦ dvd_mul_of_dvd_right ?_ _
  exact h_minor fun i ↦ (f i : m)

variable [DVR O]

/-- The index of the lattice spanned by the rows of a square matrix is its volume. -/
lemma length_quotient_span_row (N : Matrix k k O) :
    length O ((k → O) ⧸ span O (Set.range N.row)) = addVal O N.det := by
  have h : LinearMap.range Nᵀ.mulVecLin = span O (Set.range N.row) := by
    rw [range_mulVecLin]
    rfl
  rw [← h, length_coker_eq_addVal_det, det_transpose]

/-- **Volume-maximising frame.**  For `a ≠ 0` the `k` rows of `[A ; a·1]` whose determinant has
least valuation are a basis of the whole row lattice. -/
lemma exists_minimal_frame (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    ∃ f : k → r ⊕ k, ((A.fromRows (a • 1)).submatrix f id).det ≠ 0 ∧
      span O (Set.range ((A.fromRows (a • 1)).submatrix f id).row) = rowLattice A a := by
  let M : Matrix (r ⊕ k) k O := A.fromRows (a • 1)
  let v : (k → r ⊕ k) → ℕ∞ := fun f ↦ addVal O (M.submatrix f id).det
  have : Nonempty (k → r ⊕ k) := ⟨Sum.inr⟩
  let f₀ := Function.argmin v
  have hdvd : ∀ g : k → r ⊕ k, (M.submatrix f₀ id).det ∣ (M.submatrix g id).det :=
    fun g ↦ addVal_le_iff_dvd.1 (Function.argmin_le v g)
  have hd : (M.submatrix f₀ id).det ≠ 0 := by
    intro h0
    have h1 := hdvd Sum.inr
    rw [h0, zero_dvd_iff] at h1
    have h2 : M.submatrix (Sum.inr : k → r ⊕ k) id = a • (1 : Matrix k k O) := by
      ext i j
      rfl
    rw [h2, det_smul, det_one, mul_one] at h1
    exact pow_ne_zero _ ha h1
  refine ⟨f₀, hd, le_antisymm (span_mono (Set.range_comp_subset_range f₀ M.row)) ?_⟩
  refine span_le.2 ?_
  rintro _ ⟨t, rfl⟩
  set N : Matrix k k O := M.submatrix f₀ id with hN
  -- Cramer: the coordinates of row `t` in the frame are ratios of volumes, hence integral
  have hcr : ∀ j, N.det ∣ cramer Nᵀ (M.row t) j := by
    intro j
    have h1 : cramer Nᵀ (M.row t) j = (M.submatrix (Function.update f₀ j t) id).det := by
      rw [cramer_apply, ← det_transpose, updateCol_transpose, transpose_transpose]
      congr 1
      ext i l
      by_cases h : i = j
      · subst h
        simp [updateRow_self, row]
      · simp [updateRow_ne h, Function.update_of_ne h, hN]
    rw [h1]
    exact hdvd _
  choose c hc using hcr
  have hsolve : Nᵀ *ᵥ c = M.row t := by
    have h1 := mulVec_cramer Nᵀ (M.row t)
    have h2 : cramer Nᵀ (M.row t) = N.det • c := funext hc
    rw [h2, mulVec_smul, det_transpose] at h1
    exact smul_right_injective (k → O) hd h1
  have h3 : M.row t = ∑ j, c j • N.row j := by
    rw [← hsolve]
    funext i
    simp [mulVec, dotProduct, Finset.sum_apply, row, mul_comm]
  change M.row t ∈ span O (Set.range N.row)
  rw [h3]
  exact sum_mem fun j _ ↦ smul_mem _ _ (subset_span ⟨j, rfl⟩)

lemma exists_span_row_eq_rowLattice (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    ∃ N : Matrix k k O, span O (Set.range N.row) = rowLattice A a := by
  obtain ⟨f, -, hf⟩ := exists_minimal_frame A ha
  exact ⟨_, hf⟩

/-- The index of the row lattice is the least valuation of a maximal minor. -/
lemma isLeast_length_quotient_rowLattice (A : Matrix r k O) {a : O} (ha : a ≠ 0) :
    IsLeast (addVal O '' maximalMinors A a) (length O ((k → O) ⧸ rowLattice A a)) := by
  obtain ⟨f, -, hf⟩ := exists_minimal_frame A ha
  have hlen : length O ((k → O) ⧸ rowLattice A a)
      = addVal O ((A.fromRows (a • 1)).submatrix f id).det := by
    rw [← hf, length_quotient_span_row]
  refine ⟨⟨_, ⟨f, rfl⟩, hlen.symm⟩, ?_⟩
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  rw [hlen, addVal_le_iff_dvd]
  refine dvd_det_of_forall_row_mem_span (M := (A.fromRows (a • 1)).submatrix f id)
    (fun h ↦ ?_) (fun i ↦ ?_)
  · -- rows of the minimal frame: each choice is singular or a permutation of the frame
    by_cases hh : Function.Injective h
    · have e := Equiv.ofBijective h (Finite.injective_iff_bijective.1 hh)
      have h1 : (((A.fromRows (a • 1)).submatrix f id).submatrix h id)
          = ((A.fromRows (a • 1)).submatrix f id).submatrix
              (Equiv.ofBijective h (Finite.injective_iff_bijective.1 hh)) id := rfl
      rw [h1, det_permute]
      exact dvd_mul_left _ _
    · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 hh
      rw [det_zero_of_row_eq hne]
      · exact dvd_zero _
      · funext l
        simp [hij]
  · rw [hf]
    exact subset_span ⟨g i, rfl⟩

/-- The kernel of `A` modulo `a` has the same length as `O ^ k` modulo its row lattice. -/
lemma length_matrixKernel_eq_addVal (A : Matrix r k O) {a : O} (ha : a ≠ 0) {N : Matrix k k O}
    (hdet : N.det ≠ 0) (hN : span O (Set.range N.row) = rowLattice A a) :
    length O (matrixKernel A (QuotSpan a)) = addVal O N.det := by
  let q : O →ₗ[O] QuotSpan a := (Ideal.span {a}).mkQ
  have hq : ∀ x, q x = 0 ↔ a ∣ x := fun x ↦ by
    rw [show q x = Ideal.Quotient.mk (Ideal.span {a}) x from rfl, Ideal.Quotient.eq_zero_iff_dvd]
  -- `P = a N⁻¹` is integral because `a · O ^ k` lies in the row lattice
  have hP : ∀ i : k, ∃ p : k → O, p ᵥ* N = Pi.single i a := by
    intro i
    have h1 : a • (Pi.single i 1 : k → O) ∈ span O (Set.range N.row) := by
      rw [hN]
      exact smul_mem_rowLattice A a _
    obtain ⟨p, hp⟩ := (mem_span_range_iff_exists_fun O).1 h1
    refine ⟨p, ?_⟩
    have h2 : p ᵥ* N = ∑ j, p j • N.row j := by
      funext l
      simp [vecMul, dotProduct, Finset.sum_apply, row]
    rw [h2, hp, ← Pi.single_smul, smul_eq_mul, mul_one]
  choose P hP using hP
  let Pm : Matrix k k O := of P
  have hPN : Pm * N = a • 1 := by
    ext i j
    have h1 := congrFun (hP i) j
    by_cases h : i = j
    · subst h
      simpa [Pm, mul_apply, vecMul, dotProduct, one_apply] using h1
    · simpa [Pm, mul_apply, vecMul, dotProduct, one_apply, h, Pi.single_apply, Ne.symm h] using h1
  have hNP : N * Pm = a • 1 := by
    have h1 : (N * Pm - a • 1) * N = 0 := by
      rw [sub_mul, mul_assoc, hPN]
      simp
    have h2 := congrArg (· * N.adjugate) h1
    simp only [mul_assoc, mul_adjugate, zero_mul] at h2
    rw [mul_smul, mul_one] at h2
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_left hdet)
  have hPinj : Function.Injective Pm.mulVec := by
    refine mulVec_injective_of_det_ne_zero fun h0 ↦ ?_
    have h1 := congrArg det hPN
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at h1
    exact pow_ne_zero _ ha h1.symm
  -- membership in the kernel only depends on the row lattice
  have hker : ∀ w : k → O, (fun j ↦ q (w j)) ∈ matrixKernel A (QuotSpan a) ↔
      ∀ i, a ∣ (N *ᵥ w) i := by
    intro w
    let φ : (k → O) →ₗ[O] QuotSpan a := ∑ j, (LinearMap.proj j).smulRight (q (w j))
    have hφ : ∀ v : k → O, φ v = q (v ⬝ᵥ w) := by
      intro v
      simp only [φ, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        dotProduct, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_smul, smul_eq_mul]
    have h1 : rowLattice A a ≤ LinearMap.ker φ ↔ ∀ i, A i ⬝ᵥ w ∈ Ideal.span {a} := by
      rw [rowLattice, span_le]
      constructor
      · intro h i
        have := h ⟨Sum.inl i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hq] at this
        exact Ideal.mem_span_singleton.2 this
      · rintro h _ ⟨i | i, rfl⟩
        · rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hq]
          exact Ideal.mem_span_singleton.1 (h i)
        · rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hq]
          have h2 : (A.fromRows (a • (1 : Matrix k k O))).row (Sum.inr i) = Pi.single i a := by
            funext j
            by_cases h3 : i = j
            · subst h3; simp [row, one_apply]
            · simp [row, one_apply, h3, Pi.single_apply, Ne.symm h3]
          rw [h2, single_dotProduct]
          exact dvd_mul_right _ _
    have h4 : rowLattice A a ≤ LinearMap.ker φ ↔ ∀ i, a ∣ (N *ᵥ w) i := by
      rw [← hN, span_le]
      constructor
      · intro h i
        have := h ⟨i, rfl⟩
        rwa [SetLike.mem_coe, LinearMap.mem_ker, hφ, hq] at this
      · rintro h _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hφ, hq]
        exact h i
    rw [mem_matrixKernel, ← h4, h1]
    refine forall_congr' fun i ↦ ?_
    have h5 : ∑ j, A i j • q (w j) = q (A i ⬝ᵥ w) := by
      simp only [dotProduct, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← map_smul, smul_eq_mul]
    rw [h5, hq, Ideal.mem_span_singleton]
  -- parametrisation `u ↦ P u mod a`
  let par : (k → O) →ₗ[O] (k → QuotSpan a) :=
    LinearMap.pi fun j ↦ q ∘ₗ LinearMap.proj j ∘ₗ Pm.mulVecLin
  have hpar : ∀ u, par u = fun j ↦ q ((Pm *ᵥ u) j) := fun u ↦ rfl
  have hrange : LinearMap.range par = matrixKernel A (QuotSpan a) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      rw [hpar, hker]
      intro i
      rw [mulVec_mulVec, hNP, smul_mulVec, one_mulVec]
      exact dvd_mul_right _ _
    · intro hx
      choose w hw using fun j ↦ Submodule.mkQ_surjective (Ideal.span {a}) (x j)
      have hxw : x = fun j ↦ q (w j) := funext fun j ↦ (hw j).symm
      rw [hxw] at hx ⊢
      choose u hu using (hker w).1 hx
      refine ⟨u, ?_⟩
      have h1 : Pm *ᵥ u = w := by
        have h2 : N *ᵥ w = a • u := funext hu
        have h3 : Pm *ᵥ (N *ᵥ w) = a • w := by
          rw [mulVec_mulVec, hPN, smul_mulVec, one_mulVec]
        rw [h2, mulVec_smul] at h3
        exact smul_right_injective (k → O) ha h3
      rw [hpar, h1]
  have hkerpar : LinearMap.ker par = LinearMap.range N.mulVecLin := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_range, hpar]
    constructor
    · intro h
      choose z hz using fun j ↦ (hq _).1 (congrFun h j)
      refine ⟨z, ?_⟩
      have h1 : Pm *ᵥ u = Pm *ᵥ (N *ᵥ z) := by
        rw [mulVec_mulVec, hPN, smul_mulVec, one_mulVec]
        exact funext hz
      exact (hPinj h1).symm
    · rintro ⟨z, rfl⟩
      funext j
      rw [mulVecLin_apply, mulVec_mulVec, hPN, smul_mulVec, one_mulVec, Pi.zero_apply, hq]
      exact dvd_mul_right _ _
  rw [← hrange, ← (par.quotKerEquivRange).length_eq, hkerpar, length_coker_eq_addVal_det]

/-- **Kernel modulo `a` and minors.**  The length of the kernel of `A.map ev` on `(O / ev a) ^ k` is
the least valuation of `ev P`, `P` a maximal minor of `[A ; a·1]`. -/
theorem isLeast_length_matrixKernel (A : Matrix r k Λ) (a : Λ) (ev : Λ →+* O) (ha : ev a ≠ 0) :
    IsLeast ((fun P : Λ ↦ addVal O (ev P)) '' maximalMinors A a)
      (length O (matrixKernel (A.map ev) (QuotSpan (ev a)))) := by
  obtain ⟨f, hdet, hf⟩ := exists_minimal_frame (A.map ev) ha
  have h1 : length O (matrixKernel (A.map ev) (QuotSpan (ev a)))
      = length O ((k → O) ⧸ rowLattice (A.map ev) (ev a)) := by
    rw [length_matrixKernel_eq_addVal (A.map ev) ha hdet hf, ← hf, length_quotient_span_row]
  rw [h1, ← Set.image_image (addVal O) ev, image_maximalMinors]
  exact isLeast_length_quotient_rowLattice _ ha

end New.Selmer

end
