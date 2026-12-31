import Lib.Speed

/-!
# Moving a matrix across the Hermitian dot product

For vectors with entries in a star ring, `⟨Bx, y⟩ = ⟨x, Bᴴy⟩`, where `⟨u, v⟩ = ∑ᵢ conj(uᵢ) vᵢ`.
The proof is the exchange of two finite sums. Almost every file imports this one, and with it the
speed settings of `Lib.Speed`.
-/

variable {A : Type*} [Semiring A]

open Matrix Finset in
/-- `⟨Bx, y⟩ = ⟨x, Bᴴy⟩`: both sides are `∑ᵢ ∑ⱼ conj(xⱼ) conj(Bᵢⱼ) yᵢ`. -/
lemma star_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n] [StarRing A] (B : Matrix m n A)
    (x : n → A) (y : m → A) :
    star (B *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ Bᴴ *ᵥ y := by
  have h_left : star (B *ᵥ x) ⬝ᵥ y = ∑ i, ∑ j, star (x j) * star (B i j) * y i := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_sum, star_mul, sum_mul]
  have h_right : star x ⬝ᵥ Bᴴ *ᵥ y = ∑ j, ∑ i, star (x j) * star (B i j) * y i := by
    simp only [dotProduct, mulVec, Pi.star_apply, conjTranspose_apply, mul_sum, mul_assoc]
  rw [h_left, h_right, sum_comm]
