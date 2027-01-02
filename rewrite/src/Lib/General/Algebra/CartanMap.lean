import Mathlib
import Lib.Base

/-!
# Multiplicative invariants of representations that are trivial on the projective ones

Model: a representation of a finite group over `ℤ/l` is a homomorphism into `d × d` matrices; a short
exact sequence is a block upper triangular form; projectivity relative to `Q` is Higman's averaging
identity `∑_{x ∈ G/Q} ρ(x) T ρ(x)⁻¹ = 1`.
-/

namespace New.DiscreteModule

open Matrix

/-- A matrix representation. -/
structure MatRep (G : Type) [Group G] (l : ℕ) where
  dim : ℕ
  ρ : G →* Matrix (Fin dim) (Fin dim) (ZMod l)

variable {G : Type} [Group G] {l : ℕ}

namespace MatRep

/-- Higman's criterion. -/
def IsHigmanProjective (Q : Subgroup G) [Fintype (G ⧸ Q)] (A : MatRep G l) : Prop :=
  ∃ T : Matrix (Fin A.dim) (Fin A.dim) (ZMod l),
    ∑ x : G ⧸ Q, A.ρ x.out * T * A.ρ x.out⁻¹ = 1

abbrev TrivialOn (Q : Subgroup G) (A : MatRep G l) : Prop := ∀ g ∈ Q, A.ρ g = 1

/-- Conjugation by `ρ g` depends only on the coset. -/
lemma TrivialOn.conj_apply_eq_of_mk_eq {Q : Subgroup G} {A : MatRep G l} (hA : A.TrivialOn Q)
    (T : Matrix (Fin A.dim) (Fin A.dim) (ZMod l)) {g g' : G}
    (h : (g : G ⧸ Q) = (g' : G ⧸ Q)) :
    A.ρ g * T * A.ρ g⁻¹ = A.ρ g' * T * A.ρ g'⁻¹ := by
  obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Q, g' = g * q := ⟨g⁻¹ * g', QuotientGroup.eq.1 h, by simp⟩
  simp [hA q hq, hA q⁻¹ (Q.inv_mem hq)]

lemma TrivialOn.isHigmanProjective_iff {Q : Subgroup G} [Fintype (G ⧸ Q)] {A : MatRep G l}
    (hA : A.TrivialOn Q) (s : G ⧸ Q → G) (hs : ∀ x : G ⧸ Q, (s x : G ⧸ Q) = x) :
    A.IsHigmanProjective Q ↔
      ∃ T, ∑ x : G ⧸ Q, A.ρ (s x) * T * A.ρ (s x)⁻¹ = 1 := by
  refine exists_congr fun T ↦ ?_
  rw [Finset.sum_congr rfl fun x _ ↦
    hA.conj_apply_eq_of_mk_eq T ((QuotientGroup.out_eq' x).trans (hs x).symm)]

/-- Averaging `[G:Q]⁻¹ · 1`. -/
lemma isHigmanProjective_of_coprime_index {Q : Subgroup G} [Fintype (G ⧸ Q)] {A : MatRep G l}
    (h_coprime : l.Coprime Q.index) : A.IsHigmanProjective Q := by
  have hu : (Q.index : ZMod l) * (Q.index : ZMod l)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one _ h_coprime.symm
  refine ⟨(Q.index : ZMod l)⁻¹ • 1, ?_⟩
  have h : ∀ x : G ⧸ Q, A.ρ x.out * ((Q.index : ZMod l)⁻¹ • 1) * A.ρ x.out⁻¹
      = (Q.index : ZMod l)⁻¹ • 1 := fun x ↦ by
    rw [mul_smul_comm, mul_one, smul_mul_assoc, ← map_mul, mul_inv_cancel, map_one]
  rw [Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, ← Subgroup.index, ← Nat.cast_smul_eq_nsmul (ZMod l), smul_smul, hu,
    one_smul]

/-- `Q` acts trivially and `ρ z - 1` is invertible. -/
structure FiniteKilledFixedInj (Q : Subgroup G) (z : G) (A : MatRep G l) : Prop where
  trivialOn : A.TrivialOn Q
  injective : IsUnit (A.ρ z - 1).det

/-- `0 → A → B → D → 0`: in a suitable basis `ρ_B` is block upper triangular with diagonal
blocks `ρ_A`, `ρ_D`. -/
def IsShortExact (A B D : MatRep G l) : Prop :=
  ∃ (e : Fin A.dim ⊕ Fin D.dim ≃ Fin B.dim) (c : G → Matrix (Fin A.dim) (Fin D.dim) (ZMod l))
    (P : (Matrix (Fin B.dim) (Fin B.dim) (ZMod l))ˣ),
    ∀ g, B.ρ g = P.val * reindex e e (fromBlocks (A.ρ g) (c g) 0 (D.ρ g)) * P⁻¹.val

/-- `det` of a block triangular matrix: `ρ z - 1` is invertible on `B` iff on `A` and on `D`. -/
lemma IsShortExact.det_sub_one {A B D : MatRep G l} (h : IsShortExact A B D) (g : G) :
    (B.ρ g - 1).det = (A.ρ g - 1).det * (D.ρ g - 1).det := by
  obtain ⟨e, c, P, hB⟩ := h
  have hb : B.ρ g - 1
      = P.val * reindex e e (fromBlocks (A.ρ g - 1) (c g) 0 (D.ρ g - 1)) * P⁻¹.val := by
    have : reindex e e (fromBlocks (A.ρ g - 1) (c g) 0 (D.ρ g - 1))
        = reindex e e (fromBlocks (A.ρ g) (c g) 0 (D.ρ g)) - 1 := by
      sorry -- subtract the identity block by block
    rw [this, mul_sub, sub_mul, mul_one, Units.mul_inv, hB]
  rw [hb, det_units_conj, det_reindex_self, det_fromBlocks_zero₂₁]

lemma FiniteKilledFixedInj.left_of_isShortExact {Q : Subgroup G} {z : G} {A B D : MatRep G l}
    (h : IsShortExact A B D) (hB : B.FiniteKilledFixedInj Q z) : A.FiniteKilledFixedInj Q z := by
  refine ⟨fun g hg ↦ ?_, isUnit_of_mul_isUnit_left (h.det_sub_one z ▸ hB.injective)⟩
  sorry -- the upper-left block of ρ_B g = 1 is ρ_A g

lemma FiniteKilledFixedInj.right_of_isShortExact {Q : Subgroup G} {z : G} {A B D : MatRep G l}
    (h : IsShortExact A B D) (hB : B.FiniteKilledFixedInj Q z) : D.FiniteKilledFixedInj Q z := by
  refine ⟨fun g hg ↦ ?_, isUnit_of_mul_isUnit_right (h.det_sub_one z ▸ hB.injective)⟩
  sorry -- the lower-right block of ρ_B g = 1 is ρ_D g

/-- `φ` is multiplicative in short exact sequences of representations of this kind. -/
def IsMultiplicative {Q : Subgroup G} {z : G}
    (φ : ∀ A : MatRep G l, A.FiniteKilledFixedInj Q z → ℚ≥0) : Prop :=
  ∀ (A B D : MatRep G l) (h : IsShortExact A B D) (hB : B.FiniteKilledFixedInj Q z),
    φ B hB = φ A (hB.left_of_isShortExact h) * φ D (hB.right_of_isShortExact h)

/-- A multiplicative invariant which is `1` on the relatively projective representations is `1`
(surjectivity of the Cartan map away from the fixed vectors of a central `z`). -/
lemma IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective [Finite G] [Fact l.Prime]
    (U : Subgroup G) [U.Normal] [Fintype (G ⧸ U)] {z : G}
    (hz_central : ∀ g : G, z * g * z⁻¹ * g⁻¹ ∈ U)
    (φ : ∀ A : MatRep G l, A.FiniteKilledFixedInj U z → ℚ≥0) (h_mul : IsMultiplicative φ)
    (h_higman : ∀ (B : MatRep G l) (hB : B.FiniteKilledFixedInj U z),
      B.IsHigmanProjective U → φ B hB = 1)
    (A : MatRep G l) (hA : A.FiniteKilledFixedInj U z) : φ A hA = 1 := by
  sorry -- reduce to a Sylow l-subgroup by induction; resolve by permutation matrices on which z - 1 is invertible; use finiteness so that φ takes values in a torsion-free group

end MatRep

end New.DiscreteModule
