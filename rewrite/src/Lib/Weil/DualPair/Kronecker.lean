import Lib.General.Groups.CongruenceSubgroups

/-!
# The action X ↦ h X g⁻¹ on matrices, written as a Kronecker matrix

Model: a matrix `X` indexed by (row, column) is the vector `New.vecEntries X` of its entries. In
these coordinates `X ↦ A X Bᵀ` is the Kronecker matrix `A ⊗ B`, with trace and determinant given by
those of `A` and `B`. For unitary `g`, `h` the matrix of `X ↦ h X g⁻¹` preserves the form `T ⊗ Kᵀ`.
-/

open Matrix Kronecker

variable {m n R : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-! ### Entries as a vector -/

/-- The entries of a matrix, as a vector indexed by (row, column). -/
def New.vecEntries (X : Matrix m n R) : m × n → R := fun p ↦ X p.1 p.2

/-- `vec (A X Bᵀ) = (A ⊗ B) vec X`, checked entry by entry. -/
lemma New.kronecker_mulVec_vecEntries [CommSemiring R] (A : Matrix m m R) (B : Matrix n n R)
    (X : Matrix m n R) : (A ⊗ₖ B) *ᵥ vecEntries X = vecEntries (A * X * Bᵀ) := by
  funext ⟨i, k⟩
  simp only [vecEntries, mulVec, dotProduct, mul_apply, transpose_apply, kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The trace of `A ⊗ B` is the product of the traces: the diagonal sum factors. -/
lemma New.trace_kronecker_eq [CommSemiring R] (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, diag_apply, kroneckerMap_apply, Fintype.sum_prod_type,
    Finset.sum_mul_sum]

/-- `det (A ⊗ B) = (det A)ⁿ (det B)ᵐ`. -/
lemma New.det_kronecker_eq [CommRing R] (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).det = A.det ^ Fintype.card n * B.det ^ Fintype.card m :=
  det_kronecker A B

/-! ### Invertible and unitary Kronecker matrices -/

/-- The Kronecker product of two invertible matrices; its inverse is `x⁻¹ ⊗ y⁻¹`. -/
@[local simp]
noncomputable def New.kroneckerGL [CommSemiring R] (x : GL m R) (y : GL n R) : GL (m × n) R where
  val := x.val ⊗ₖ y.val
  inv := x⁻¹.val ⊗ₖ y⁻¹.val
  val_inv := by rw [← mul_kronecker_mul, Units.mul_inv, Units.mul_inv, one_kronecker_one]
  inv_val := by rw [← mul_kronecker_mul, Units.inv_mul, Units.inv_mul, one_kronecker_one]

/-- If `gᴴ S g = S` and `K` is inverse to `S`, then `g⁻¹ K (g⁻¹)ᴴ = K`. -/
lemma New.inv_mul_gramInv_mul_conjTranspose [CommRing R] [StarRing R] {S K : Matrix n n R}
    (hS : S * K = 1) {g : GL n R} (hg : g.valᴴ * S * g.val = S) :
    g⁻¹.val * K * (g⁻¹.val)ᴴ = K := by
  set a : Matrix n n R := g⁻¹.val with ha
  have hga : g.val * a = 1 := g.mul_inv
  -- invert the form identity: `aᴴ S a = S`
  have hform : aᴴ * S * a = S := by
    calc aᴴ * S * a = aᴴ * (g.valᴴ * S * g.val) * a := by rw [hg]
      _ = (g.val * a)ᴴ * S * (g.val * a) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = S := by rw [hga, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hleft : K * aᴴ * S * a = 1 := by
    have h : K * (aᴴ * S * a) = 1 := by rw [hform, mul_eq_one_comm.mp hS]
    simpa only [Matrix.mul_assoc] using h
  have hright : a * K * aᴴ * S = 1 := by
    have h := mul_eq_one_comm.mp hleft
    simpa only [Matrix.mul_assoc] using h
  calc a * K * aᴴ = a * K * aᴴ * (S * K) := by rw [hS, Matrix.mul_one]
    _ = K := by rw [← Matrix.mul_assoc, hright, Matrix.one_mul]

/-- For `S K = 1` and `J = T ⊗ Kᵀ`, the homomorphism `(g, h) ↦ h ⊗ (g⁻¹)ᵀ` from `U(S) × U(T)` to
`U(J)`: the matrix of `X ↦ h X g⁻¹`. -/
@[simps! apply_coe_val]
noncomputable def New.U.kroneckerHom [CommRing R] [StarRing R] {S K : Matrix n n R}
    {T : Matrix m m R} {J : Matrix (m × n) (m × n) R} (hS : S * K = 1) (h : J = T ⊗ₖ Kᵀ) :
    U S × U T →* U J :=
  MonoidHom.mk'
    (fun p ↦
      ⟨kroneckerGL p.2.val (transposeGL p.1.val⁻¹), by
        rw [mem_U]
        have hT : (p.2.val.val)ᴴ * T * p.2.val.val = T := mem_U.mp p.2.prop
        have hK := New.inv_mul_gramInv_mul_conjTranspose hS (mem_U.mp p.1.prop)
        have hsecond : (((p.1.val⁻¹).val)ᵀ)ᴴ * Kᵀ * ((p.1.val⁻¹).val)ᵀ = Kᵀ := by
          have htr := congrArg Matrix.transpose hK
          rw [transpose_mul, transpose_mul, ← Matrix.mul_assoc] at htr
          exact htr
        change (p.2.val.val ⊗ₖ ((p.1.val⁻¹).val)ᵀ)ᴴ * J *
          (p.2.val.val ⊗ₖ ((p.1.val⁻¹).val)ᵀ) = J
        rw [h, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hT, hsecond]⟩)
    (fun p q ↦ by
      refine Subtype.ext (Units.ext ?_)
      change (p.2.val.val * q.2.val.val) ⊗ₖ (((p.1.val * q.1.val)⁻¹).val)ᵀ =
        (p.2.val.val ⊗ₖ ((p.1.val⁻¹).val)ᵀ) * (q.2.val.val ⊗ₖ ((q.1.val⁻¹).val)ᵀ)
      rw [← mul_kronecker_mul, _root_.mul_inv_rev, Units.val_mul, transpose_mul])

/-- `kroneckerHom (g, h)` acts on the vector of entries of `X` by `X ↦ h X g⁻¹`. -/
lemma New.U.kroneckerHom_mulVec_vecEntries [CommRing R] [StarRing R] {S K : Matrix n n R}
    {T : Matrix m m R} {J : Matrix (m × n) (m × n) R} (hS : S * K = 1) (h : J = T ⊗ₖ Kᵀ)
    (p : U S × U T) (X : Matrix m n R) :
    (New.U.kroneckerHom hS h p).val.val *ᵥ vecEntries X =
      vecEntries (p.2.val.val * X * (p.1.val⁻¹).val) := by
  change (p.2.val.val ⊗ₖ ((p.1.val⁻¹).val)ᵀ) *ᵥ vecEntries X = _
  rw [kronecker_mulVec_vecEntries, transpose_transpose]

/-- Applying a ring homomorphism entrywise commutes with the Kronecker product. -/
lemma New.map_kronecker {a b c d R S : Type*} [Ring R] [Ring S] (f : R →+* S) (A : Matrix a b R)
    (B : Matrix c d R) :
    (A ⊗ₖ B).map f = A.map f ⊗ₖ B.map f := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [map_apply, kroneckerMap_apply, map_mul]
