import Mathlib
import Lib.Base

/-!
# Long exact sequences from block matrices, and the four and five lemmas

Model: a cochain complex is a sequence of matrices with `d ∘ d = 0`; a short exact sequence of
complexes is a block triangular matrix `[[d_A, h], [0, d_C]]`, whose connecting map is `c ↦ h c`.
Comparison statements are diagram chases on the resulting sequences of abelian groups.
-/

namespace New.Variety

open Function Matrix

/-- `0 → A⁰ → B⁰ → C⁰ → A¹ → ⋯`. -/
structure LongExactSeq.{u} where
  {A B C : ℕ → Type u}
  [groupA : ∀ n, AddCommGroup (A n)]
  [groupB : ∀ n, AddCommGroup (B n)]
  [groupC : ∀ n, AddCommGroup (C n)]
  f (n : ℕ) : A n →+ B n
  g (n : ℕ) : B n →+ C n
  δ (n : ℕ) : C n →+ A (n + 1)
  injective_f : Injective (f 0)
  exact_f_g (n : ℕ) : Exact (f n) (g n)
  exact_g_delta (n : ℕ) : Exact (g n) (δ n)
  exact_delta_f (n : ℕ) : Exact (δ n) (f (n + 1))

attribute [instance] LongExactSeq.groupA LongExactSeq.groupB LongExactSeq.groupC

/-- A ladder of commuting squares. -/
structure LongExactSeq.Hom (L L' : LongExactSeq) (a : ∀ n : ℕ, L.A n →+ L'.A n)
    (b : ∀ n : ℕ, L.B n →+ L'.B n) (c : ∀ n : ℕ, L.C n →+ L'.C n) : Prop where
  comm_f (n : ℕ) (x : L.A n) : b n (L.f n x) = L'.f n (a n x)
  comm_g (n : ℕ) (x : L.B n) : c n (L.g n x) = L'.g n (b n x)
  comm_delta (n : ℕ) (x : L.C n) : a (n + 1) (L.δ n x) = L'.δ n (c n x)

/-! ### Comparison up to a degree -/

variable {A B A' B' : ℕ → Type*} (f : ∀ n : ℕ, A n → B n) {r : ℕ}

def AllBijective {ι : Sort*} {A B : ι → Type*} (f : ∀ i : ι, A i → B i) : Prop :=
  ∀ i, Bijective (f i)

/-- Injective in degrees `2n < r`, surjective in degrees `2n + 1 < r`. -/
def BijectiveUpTo (r : ℕ) : Prop :=
  ∀ n : ℕ, (2 * n < r → Injective (f n)) ∧ (2 * n + 1 < r → Surjective (f n))

variable {f} {n : ℕ}

lemma BijectiveUpTo.injective (h : BijectiveUpTo f r) (hn : 2 * n < r) : Injective (f n) :=
  (h n).1 hn

lemma BijectiveUpTo.surjective (h : BijectiveUpTo f r) (hn : 2 * n + 1 < r) : Surjective (f n) :=
  (h n).2 hn

lemma allBijective_iff_forall_bijectiveUpTo : AllBijective f ↔ ∀ r : ℕ, BijectiveUpTo f r :=
  ⟨fun h r n ↦ ⟨fun _ ↦ (h n).injective, fun _ ↦ (h n).surjective⟩,
    fun h n ↦ ⟨(h (2 * n + 2)).injective (by omega), (h (2 * n + 2)).surjective (by omega)⟩⟩

lemma Comparison.bijective_iff_of_comm_sq {A B A' B' : Sort*} {f : A → B} {f' : A' → B'}
    {g : A → A'} {g' : B → B'} (h_comm : ∀ x : A, f' (g x) = g' (f x)) (hg : Bijective g)
    (hg' : Bijective g') : Bijective f ↔ Bijective f' := by
  have h : f' ∘ g = g' ∘ f := funext h_comm
  rw [← Bijective.of_comp_iff f' hg, h]
  exact (Bijective.of_comp_iff' hg' f).symm

lemma BijectiveUpTo.congr {g : ∀ n : ℕ, A' n → B' n} {a : (i : ℕ) → A i → A' i}
    {b : (i : ℕ) → B i → B' i} (ha : AllBijective a) (hb : AllBijective b)
    (h_sq : ∀ (n : ℕ) (x : A n), b n (f n x) = g n (a n x)) :
    BijectiveUpTo f r ↔ BijectiveUpTo g r := by
  refine forall_congr' fun n ↦ and_congr (imp_congr_right fun _ ↦ ?_)
    (imp_congr_right fun _ ↦ ?_)
  · rw [← Injective.of_comp_iff (hb n).injective (f n),
      show b n ∘ f n = g n ∘ a n from funext (h_sq n)]
    exact Injective.of_comp_iff' _ (ha n)
  · rw [← Surjective.of_comp_iff' (hb n) (f n),
      show b n ∘ f n = g n ∘ a n from funext (h_sq n)]
    exact Surjective.of_comp_iff _ (ha n).surjective

namespace LongExactSeq

/-- The sequence moved by one place. -/
def rotate (L : LongExactSeq) : LongExactSeq where
  A
    | 0 => PUnit
    | n + 1 => L.C n
  B := L.A
  C := L.B
  groupA
    | 0 => inferInstanceAs (AddCommGroup PUnit)
    | n + 1 => L.groupC n
  f
    | 0 => 0
    | n + 1 => L.δ n
  g := L.f
  δ := L.g
  injective_f := fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _
  exact_f_g
    | 0 => by
        intro y
        constructor
        · intro h
          exact ⟨PUnit.unit, (L.injective_f (by rw [h]; exact (map_zero (L.f 0)).symm)).symm⟩
        · rintro ⟨_, rfl⟩; simp
    | n + 1 => L.exact_delta_f n
  exact_g_delta := L.exact_f_g
  exact_delta_f := L.exact_g_delta

def rotateMap {L L' : LongExactSeq} (c : (n : ℕ) → L.C n →+ L'.C n) :
    (n : ℕ) → L.rotate.A n →+ L'.rotate.A n
  | 0 => by exact 0
  | n + 1 => c n

lemma Hom.rotate {L L' : LongExactSeq} {a : (n : ℕ) → L.A n →+ L'.A n}
    {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n} (h : Hom L L' a b c) :
    L.rotate.Hom L'.rotate (rotateMap c) a b where
  comm_f
    | 0 => fun _ ↦ by simp only [LongExactSeq.rotate, rotateMap]; exact map_zero (a 0)
    | n + 1 => h.comm_delta n
  comm_g := h.comm_f
  comm_delta := h.comm_g

namespace Hom

variable {L L' : LongExactSeq} {a : (n : ℕ) → L.A n →+ L'.A n}
  {b : (n : ℕ) → L.B n →+ L'.B n} {c : (n : ℕ) → L.C n →+ L'.C n} {n : ℕ}

lemma bijective_succ_family {ι : Type*} {L' : ι → LongExactSeq}
    {a : (i : ι) → (n : ℕ) → L.A n →+ (L' i).A n} {b : (i : ι) → (n : ℕ) → L.B n →+ (L' i).B n}
    {c : (i : ι) → (n : ℕ) → L.C n →+ (L' i).C n} (hom : ∀ i : ι, Hom L (L' i) (a i) (b i) (c i))
    (hb : Bijective (swap fun (i : ι) (x : L.B n) ↦ b i n x))
    (hc : Bijective (swap fun (i : ι) (x : L.C n) ↦ c i n x)) (hδ : Surjective (L.δ n))
    (hδ' : ∀ i : ι, Surjective ((L' i).δ n)) :
    Bijective (swap fun (i : ι) (x : L.A n.succ) ↦ a i n.succ x) := by
  sorry -- A(n+1) is the cokernel of g in both rows; compare cokernels componentwise

lemma eq_zero_of_delta_eq_zero (h : Hom L L' a b c) (ha : Surjective (a n))
    (hb : Injective (b n)) (x : L.C n) (hc : c n x = 0) (hδ : L.δ n x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (L.exact_g_delta n x).1 hδ
  obtain ⟨z, hz⟩ := (L'.exact_f_g n (b n y)).1 (by rw [← h.comm_g, hc])
  obtain ⟨w, rfl⟩ := ha z
  have : L.f n w = y := hb (by rw [h.comm_f, hz])
  rw [← this]; exact (L.exact_f_g n).apply_apply_eq_zero w

lemma exists_preimage_mod_f (h : Hom L L' a b c)
    (ha_inj : Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, (∃ w : L'.A n, y = b n z + L'.f n w) ∧ L.g n z = x := by
  have hδ : L.δ n x = 0 := ha_inj (by
    rw [map_zero]
    change a (n + 1) (L.δ n x) = 0
    rw [h.comm_delta, hxy, (L'.exact_g_delta n).apply_apply_eq_zero])
  obtain ⟨z, hz⟩ := (L.exact_g_delta n x).1 hδ
  obtain ⟨w, hw⟩ := (L'.exact_f_g n (y - b n z)).1 (by
    rw [map_sub, ← h.comm_g, hz, hxy, sub_self])
  exact ⟨z, ⟨w, by rw [hw]; abel⟩, hz⟩

lemma exists_preimage (h : Hom L L' a b c) (ha : Surjective (a n))
    (ha_inj : Injective (a n.succ)) (y : L'.B n) (x : L.C n) (hxy : c n x = L'.g n y) :
    ∃ z : L.B n, b n z = y ∧ L.g n z = x := by
  obtain ⟨z, ⟨w, hw⟩, hz⟩ := h.exists_preimage_mod_f ha_inj y x hxy
  obtain ⟨u, rfl⟩ := ha w
  refine ⟨z + L.f n u, by rw [map_add, h.comm_f, hw], ?_⟩
  rw [map_add, (L.exact_f_g n).apply_apply_eq_zero, add_zero, hz]

lemma rotateMap_injective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Injective (c m)) : Injective (rotateMap c n) := by
  cases n with
  | zero => exact fun _ _ _ ↦ Subsingleton.elim (α := PUnit) _ _
  | succ m => exact hc m rfl

lemma rotateMap_surjective (c : (m : ℕ) → L.C m →+ L'.C m)
    (hc : ∀ m : ℕ, n = m + 1 → Surjective (c m)) : Surjective (rotateMap c n) := by
  cases n with
  | zero => exact fun _ ↦ ⟨PUnit.unit, Subsingleton.elim (α := PUnit) _ _⟩
  | succ m => exact hc m rfl

lemma four_lemma (h : Hom L L' a b c) (hb : BijectiveUpTo (fun n : ℕ ↦ b n) r)
    (hc : BijectiveUpTo (fun n : ℕ ↦ c n) (r - 1)) :
    BijectiveUpTo (fun n : ℕ ↦ a n) r := by
  sorry -- induction on the degree with the two chases above applied to the rotated ladder

lemma five_lemma (h : Hom L L' a b c) (hc : AllBijective fun n : ℕ ↦ c n) :
    (AllBijective fun n : ℕ ↦ b n) ↔ AllBijective fun n : ℕ ↦ a n := by
  rw [allBijective_iff_forall_bijectiveUpTo, allBijective_iff_forall_bijectiveUpTo]
  rw [allBijective_iff_forall_bijectiveUpTo] at hc
  constructor
  · exact fun hb r ↦ h.four_lemma (hb r) (hc _)
  · intro ha r
    sorry -- four lemma for the rotated ladder (rows B, C, A shifted), using ha and hc

end Hom

lemma f_injective_of_g_surjective (L : LongExactSeq) {n : ℕ}
    (hg : ∀ m : ℕ, m < n → Surjective (L.g m)) : Injective (L.f n) := by
  cases n with
  | zero => exact L.injective_f
  | succ n =>
    refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
    obtain ⟨y, rfl⟩ := (L.exact_delta_f n x).1 hx
    obtain ⟨z, rfl⟩ := hg n n.lt_succ_self y
    exact (L.exact_g_delta n).apply_apply_eq_zero z

end LongExactSeq

/-! ### Complexes of matrices -/

/-- Cochain complex `R^{rank 0} → R^{rank 1} → ⋯`. -/
structure MatComplex (R : Type*) [CommRing R] where
  rank : ℕ → ℕ
  d (n : ℕ) : Matrix (Fin (rank (n + 1))) (Fin (rank n)) R
  d_comp (n : ℕ) : d (n + 1) * d n = 0

namespace MatComplex

variable {R : Type*} [CommRing R] (X : MatComplex R)

def cycles (n : ℕ) : Submodule R (Fin (X.rank n) → R) := LinearMap.ker (X.d n).mulVecLin

def boundaries : (n : ℕ) → Submodule R (Fin (X.rank n) → R)
  | 0 => ⊥
  | n + 1 => LinearMap.range (X.d n).mulVecLin

/-- `Hⁿ = ker dₙ / im dₙ₋₁`. -/
abbrev H (n : ℕ) : Type _ := X.cycles n ⧸ (X.boundaries n).submoduleOf (X.cycles n)

/-- Extension of complexes: `[[d_A, h], [0, d_C]]` squares to zero. -/
structure Extension (A C : MatComplex R) where
  h (n : ℕ) : Matrix (Fin (A.rank (n + 1))) (Fin (C.rank n)) R
  compat (n : ℕ) : A.d (n + 1) * h n + h (n + 1) * C.d n = 0

/-- The long exact cohomology sequence of a block triangular complex; `δ [c] = [h c]`. -/
lemma Extension.exists_longExactSeq {A C : MatComplex R} (E : Extension A C) :
    ∃ (B : MatComplex R) (L : LongExactSeq),
      (∀ n, B.rank n = A.rank n + C.rank n) ∧
      (∀ n, Nonempty (L.A n ≃+ A.H n) ∧ Nonempty (L.B n ≃+ B.H n) ∧
        Nonempty (L.C n ≃+ C.H n)) := by
  sorry -- snake lemma on the block matrices

end MatComplex

end New.Variety
