import Lib.Base
import Mathlib

/-!
# Counting cosets of a product of subgroups

Model. The index is the number of points of the set of cosets (`0` if that set is infinite). A coset
of the box `∏ H i` is the tuple of its coordinate cosets, so the count is the product of the counts,
as the number of points of a finite box is the product of its side lengths.
-/

namespace New.Seesaw

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] (H : ∀ i, Subgroup (G i))

/-- The coordinates of a coset of the product subgroup. -/
def cosetCoords (x : (∀ i, G i) ⧸ Subgroup.pi Set.univ H) : ∀ i, G i ⧸ H i := fun i ↦
  Quotient.liftOn' x (fun g ↦ (g i : G i ⧸ H i)) fun a b hab ↦
    QuotientGroup.eq.2 (QuotientGroup.leftRel_apply.1 hab i (Set.mem_univ i))

@[simp] lemma cosetCoords_mk (g : ∀ i, G i) (i : I) : cosetCoords H (g : _ ⧸ _) i = g i := rfl

lemma cosetCoords_bijective : Function.Bijective (cosetCoords H) := by
  constructor
  · intro x y h
    induction x using QuotientGroup.induction_on with | H a => ?_
    induction y using QuotientGroup.induction_on with | H b => ?_
    exact QuotientGroup.eq.2 fun i _ ↦ QuotientGroup.eq.1 (congrFun h i)
  · intro y
    choose g hg using fun i ↦ QuotientGroup.mk_surjective (y i)
    exact ⟨QuotientGroup.mk g, funext fun i ↦ hg i⟩

/-- In a finite product of groups, the index of a product of subgroups is the product of the
indices; an infinite index is read as `0`. -/
lemma index_pi_univ [Fintype I] :
    (Subgroup.pi Set.univ H).index = ∏ i : I, (H i).index := by
  simp only [Subgroup.index_eq_card]
  rw [Nat.card_eq_of_bijective _ (cosetCoords_bijective H), Nat.card_pi]

end New.Seesaw
