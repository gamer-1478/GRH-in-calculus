import Lib.Cohomology.Hodge.CupProduct

/-!
# Leray–Hirsch: a matrix in the classes `θᵢ`, checked degree by degree

`Φ` is an exact functor between categories of rules (pull-back along a bundle) and `θᵢ` are classes
in `H (Φ G) F (dᵢ)`. The Leray–Hirsch map sends a finitely supported family `(xᵢ)` of classes on the
base to `Σᵢ θᵢ ∘ Φ(xᵢ)`: a row matrix applied to a vector. Its bijectivity is proved on truncations,
where it is a diagram chase with the five lemma over short exact sequences of rules.
-/

noncomputable section

open CategoryTheory Function

namespace New.Variety

set_option linter.unusedSectionVars false

/-! ## Truncation of total cohomology -/

section Truncation

variable {D : Type 1} [Category.{0, 1} D] {M N F : AbFunctor D} {I : Type}

open scoped Classical in
/-- Keep the degrees `m` with `m + s < n`. -/
def truncBelow (s n : ℕ) : TotalH N F →+ TotalH N F :=
  DirectSum.map fun m ↦ if m + s < n then AddMonoidHom.id (H N F m) else 0

open scoped Classical in
lemma truncBelow_apply (s n : ℕ) (x : TotalH N F) (m : ℕ) :
    truncBelow s n x m = if m + s < n then x m else 0 := by
  refine (DirectSum.map_apply _ _ _).trans ?_
  split_ifs <;> rfl

open scoped Classical in
lemma truncBelow_of (s n m : ℕ) (x : H N F m) :
    truncBelow s n x.toTotalH = if m + s < n then x.toTotalH else 0 := by
  refine (DirectSum.map_of _ _ _).trans ?_
  split_ifs
  · rfl
  · exact map_zero (DirectSum.of (fun m ↦ H N F m) m)

lemma truncBelow_truncBelow (s n : ℕ) (x : TotalH N F) :
    truncBelow s n (truncBelow s n x) = truncBelow s n x := by
  refine DFinsupp.ext fun m ↦ ?_
  rw [truncBelow_apply, truncBelow_apply]
  split_ifs <;> rfl

lemma truncBelow_eq_self_iff (s n : ℕ) (x : TotalH N F) :
    truncBelow s n x = x ↔ ∀ m, n ≤ m + s → x m = 0 := by
  constructor
  · intro h m hm
    rw [← h, truncBelow_apply, if_neg (not_lt.2 hm)]
  · intro h
    refine DFinsupp.ext fun m ↦ ?_
    rw [truncBelow_apply]
    split_ifs with hm
    · rfl
    · exact (h m (not_lt.1 hm)).symm

/-- Truncate the `i`-th entry below `n - dᵢ`. -/
def degreeTrunc (d : I → ℕ) (n : ℕ) : (I →₀ TotalH N F) →ₗ[ℤ] (I →₀ TotalH N F) :=
  Finsupp.lsum ℤ fun i ↦ (Finsupp.lsingle i).comp (truncBelow (d i) n).toIntLinearMap

lemma degreeTrunc_single (d : I → ℕ) (n : ℕ) (i : I) (x : TotalH N F) :
    degreeTrunc d n (Finsupp.single i x) = Finsupp.single i (truncBelow (d i) n x) :=
  Finsupp.lsum_single ℤ _ i x

lemma degreeTrunc_apply (d : I → ℕ) (n : ℕ) (w : I →₀ TotalH N F) (i : I) :
    degreeTrunc d n w i = truncBelow (d i) n (w i) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, Finsupp.add_apply, hu, hv]
  | single j x =>
    classical
    rw [degreeTrunc_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rw [map_zero]

lemma degreeTrunc_degreeTrunc (d : I → ℕ) (n : ℕ) (w : I →₀ TotalH N F) :
    degreeTrunc d n (degreeTrunc d n w) = degreeTrunc d n w := by
  refine Finsupp.ext fun i ↦ ?_
  simp only [degreeTrunc_apply, truncBelow_truncBelow]

lemma mem_range_degreeTrunc (d : I → ℕ) (n : ℕ) (w : I →₀ TotalH N F) :
    w ∈ LinearMap.range (degreeTrunc d n) ↔ degreeTrunc d n w = w :=
  ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, degreeTrunc_degreeTrunc], fun h ↦ ⟨w, h⟩⟩

/-- Composing with a class of degree `e` raises the bound by `e`. -/
lemma comp_truncBelow (ξ : H M N e) (s n : ℕ) (x : TotalH N F) :
    TotalH.comp ξ.toTotalH (truncBelow s n x) =
      truncBelow s (n + e) (TotalH.comp ξ.toTotalH x) := by
  have h : (TotalH.comp (F := F) ξ.toTotalH).comp (truncBelow s n) =
      (truncBelow s (n + e)).comp (TotalH.comp ξ.toTotalH) := by
    refine DirectSum.addHom_ext fun m y ↦ ?_
    change TotalH.comp ξ.toTotalH (truncBelow s n y.toTotalH) =
      truncBelow s (n + e) (TotalH.comp ξ.toTotalH y.toTotalH)
    rw [TotalH.comp_of ξ y rfl, truncBelow_of, truncBelow_of]
    by_cases hm : m + s < n
    · rw [if_pos hm, if_pos (by omega), TotalH.comp_of ξ y rfl]
    · rw [if_neg hm, if_neg (by omega), map_zero]
  exact DFunLike.congr_fun h x

/-- The entrywise composition with a fixed class, on families. -/
abbrev compFamily (ξ : H M N e) : (I →₀ TotalH N F) →ₗ[ℤ] (I →₀ TotalH M F) :=
  Finsupp.mapRange.linearMap (TotalH.comp ξ.toTotalH).toIntLinearMap

lemma degreeTrunc_comp_precomp (ξ : H M N e) (d : I → ℕ) (n : ℕ) (w : I →₀ TotalH N F) :
    compFamily ξ (degreeTrunc d n w) = degreeTrunc d (n + e) (compFamily ξ w) := by
  refine Finsupp.ext fun i ↦ ?_
  change TotalH.comp ξ.toTotalH (degreeTrunc d n w i) = degreeTrunc d (n + e) (compFamily ξ w) i
  rw [degreeTrunc_apply, degreeTrunc_apply, comp_truncBelow]
  rfl

/-- Composition with `ξ` between consecutive levels. -/
def truncMap {d : I → ℕ} {n m : ℕ} (ξ : H M N e) (h : n + e = m) :
    LinearMap.range (degreeTrunc (N := N) (F := F) d n) →+
      LinearMap.range (degreeTrunc (N := M) (F := F) d m) :=
  (((compFamily ξ).comp (Submodule.subtype _)).codRestrict _ fun w ↦ by
    obtain ⟨u, hu⟩ := w.2
    exact ⟨compFamily ξ u, by rw [← h, ← degreeTrunc_comp_precomp, hu]; rfl⟩).toAddMonoidHom

@[simp]
lemma coe_truncMap {d : I → ℕ} {n m : ℕ} (ξ : H M N e) (h : n + e = m)
    (w : LinearMap.range (degreeTrunc (N := N) (F := F) d n)) :
    (truncMap ξ h w).1 = compFamily ξ w.1 := rfl

/-- Exactness of composition on total cohomology passes to every level. -/
lemma truncMap.exact_of_exact {L : AbFunctor D} {d : I → ℕ} {n m p : ℕ} {e e' : ℕ} (ξ : H M N e)
    (η : H L M e') (h : n + e = m) (h' : m + e' = p)
    (hex : Function.Exact (TotalH.comp (F := F) ξ.toTotalH) (TotalH.comp η.toTotalH)) :
    Function.Exact (truncMap (F := F) (d := d) ξ h) (truncMap (d := d) η h') := by
  classical
  intro y
  constructor
  · intro hy
    have hy0 (i : I) : TotalH.comp η.toTotalH (y.1 i) = 0 :=
      DFunLike.congr_fun (congrArg Subtype.val hy) i
    choose x hx using fun i ↦ (hex (y.1 i)).1 (hy0 i)
    let u : I →₀ TotalH N F := ∑ i ∈ y.1.support, Finsupp.single i (x i)
    have hu : compFamily ξ u = y.1 := by
      conv_rhs => rw [← y.1.sum_single]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact (Finsupp.mapRange_single).trans (congrArg (Finsupp.single i) (hx i))
    refine ⟨⟨degreeTrunc d n u, u, rfl⟩, Subtype.ext ?_⟩
    change compFamily ξ (degreeTrunc d n u) = y.1
    rw [degreeTrunc_comp_precomp, hu, h]
    exact (mem_range_degreeTrunc _ _ _).1 y.2
  · rintro ⟨x, rfl⟩
    refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
    exact (hex _).2 ⟨x.1 i, rfl⟩

/-- The long exact sequence of a short exact `0 → X₁ → X₂ → X₃ → 0` on truncated families. -/
def truncMap.longExact {X₁ X₂ X₃ : AbFunctor D} {α : X₁ ⟶ X₂} {β : X₂ ⟶ X₃} (h : IsShortExact α β)
    (d : I → ℕ) : LongExactSeq where
  A n := LinearMap.range (degreeTrunc (N := X₃) (F := F) d n)
  B n := LinearMap.range (degreeTrunc (N := X₂) (F := F) d n)
  C n := LinearMap.range (degreeTrunc (N := X₁) (F := F) d n)
  f n := truncMap (H.mk₀ β) (Nat.add_zero n)
  g n := truncMap (H.mk₀ α) (Nat.add_zero n)
  δ n := truncMap h.extClass rfl
  exact_f_g n := truncMap.exact_of_exact _ _ _ _ (TotalH.exact_triangle h F).1
  exact_g_delta n := truncMap.exact_of_exact _ _ _ _ (TotalH.exact_triangle h F).2.1
  exact_delta_f n := truncMap.exact_of_exact _ _ _ _ (TotalH.exact_triangle h F).2.2
  injective_f := by
    intro x y hxy
    -- level `0` of a family of classes on `X₃` vanishes
    have h0 (z : LinearMap.range (degreeTrunc (N := X₃) (F := F) d 0)) : z = 0 := by
      refine Subtype.ext (Finsupp.ext fun i ↦ ?_)
      rw [← (mem_range_degreeTrunc _ _ _).1 z.2, degreeTrunc_apply]
      refine DFinsupp.ext fun m ↦ ?_
      change truncBelow (d i) 0 (z.1 i) m = 0
      rw [truncBelow_apply, if_neg (Nat.not_lt_zero _)]
    rw [h0 x, h0 y]

end Truncation

/-! ## The Leray–Hirsch matrix -/

variable {A C : Type 1} [Category.{0, 1} A] [Category.{0, 1} C]
  (Φ : AbFunctor A ⥤ AbFunctor C) [IsExactFunctor Φ] {G : AbFunctor A} {F : AbFunctor C}
  {I : Type} {d : I → ℕ}

variable {Φ} (θ : ∀ i : I, H (Φ.obj G) F (d i))

/-- `(xᵢ) ↦ Σᵢ θᵢ ∘ Φ(xᵢ)`. -/
def lerayHirsch (S : AbFunctor A) : (I →₀ TotalH S G) →ₗ[ℤ] TotalH (Φ.obj S) F :=
  Finsupp.lsum ℤ fun i ↦ (TotalH.mapThenComp Φ (θ i).toTotalH).toIntLinearMap

/-- `θ` is a basis at `S`. -/
abbrev IsLerayHirschBasis (S : AbFunctor A) : Prop := Bijective (lerayHirsch θ S)

lemma lerayHirsch_single (S : AbFunctor A) (i : I) (x : TotalH S G) :
    lerayHirsch θ S (Finsupp.single i x) = TotalH.comp (TotalH.map Φ x) (θ i).toTotalH :=
  Finsupp.lsum_single ℤ _ i x

/-- Maps that intertwine each entry intertwine the two Leray–Hirsch maps. -/
lemma lerayHirsch_naturality {A' C' : Type 1} [Category.{0, 1} A'] [Category.{0, 1} C']
    {Φ' : AbFunctor A' ⥤ AbFunctor C'} [IsExactFunctor Φ'] {S : AbFunctor A} {G' T : AbFunctor A'}
    {F' : AbFunctor C'} {θ' : ∀ i : I, H (Φ'.obj G') F' (d i)} (r : TotalH S G →+ TotalH T G')
    {r' : TotalH (Φ.obj S) F →+ TotalH (Φ'.obj T) F'}
    (h_intertwine : ∀ (i : I) (x : TotalH S G),
      TotalH.mapThenComp Φ' (θ' i).toTotalH (r x) =
        r' (TotalH.mapThenComp Φ (θ i).toTotalH x))
    (w : I →₀ TotalH S G) :
    lerayHirsch θ' T (w.mapRange r r.map_zero) = r' (lerayHirsch θ S w) := by
  induction w using Finsupp.induction_linear with
  | zero => rw [Finsupp.mapRange_zero, map_zero, map_zero, map_zero]
  | add u v hu hv =>
    rw [Finsupp.mapRange_add (hf := r.map_zero) (fun x y ↦ map_add r x y), map_add, hu, hv,
      map_add, map_add]
  | single i x =>
    rw [Finsupp.mapRange_single, lerayHirsch_single, lerayHirsch_single]
    exact h_intertwine i x

/-- Naturality in `S`: precomposing every entry with `ξ` precomposes the image with `Φ ξ`. -/
lemma lerayHirsch_mapRange_comp {S S' : AbFunctor A} {ξ : TotalH S' S}
    {ζ : TotalH (Φ.obj S') (Φ.obj S)} (hξ : TotalH.map Φ ξ = ζ) (w : I →₀ TotalH S G) :
    lerayHirsch θ S' (w.mapRange (TotalH.comp ξ) (TotalH.comp ξ).map_zero) =
      TotalH.comp ζ (lerayHirsch θ S w) :=
  lerayHirsch_naturality θ (TotalH.comp ξ) (r' := TotalH.comp ζ)
    (fun _ _ ↦ TotalH.mapThenComp_comp Φ hξ) w

/-- `lsingle ()` regards a class on the total space as a family with one entry, of shift `0`. -/
lemma degreeTrunc_comp_lerayHirsch (S : AbFunctor A) (n : ℕ) :
    (Finsupp.lsingle () ∘ₗ lerayHirsch θ S) ∘ₗ degreeTrunc d n =
      degreeTrunc (fun _ : Unit ↦ 0) n ∘ₗ (Finsupp.lsingle () ∘ₗ lerayHirsch θ S) := by
  refine Finsupp.lhom_ext fun i x ↦ ?_
  have h : (truncBelow 0 n).comp (TotalH.mapThenComp Φ (θ i).toTotalH) =
      (TotalH.mapThenComp (N := S) Φ (θ i).toTotalH).comp (truncBelow (d i) n) := by
    refine DirectSum.addHom_ext fun m y ↦ ?_
    change truncBelow 0 n (TotalH.comp (TotalH.map Φ y.toTotalH) (θ i).toTotalH) =
      TotalH.comp (TotalH.map Φ (truncBelow (d i) n y.toTotalH)) (θ i).toTotalH
    have key : TotalH.comp (TotalH.map Φ y.toTotalH) (θ i).toTotalH =
        (H.yoneda (y.mapExactFunctor Φ) (θ i) rfl).toTotalH := by
      rw [TotalH.map_of]
      exact TotalH.comp_of _ _ rfl
    rw [truncBelow_of (d i), key, truncBelow_of]
    by_cases hm : m + d i < n
    · rw [if_pos hm, if_pos (by omega), key]
    · rw [if_neg hm, if_neg (by omega)]
      simp
  change Finsupp.single () (lerayHirsch θ S (degreeTrunc d n (Finsupp.single i x))) =
    degreeTrunc (fun _ : Unit ↦ 0) n (Finsupp.single () (lerayHirsch θ S (Finsupp.single i x)))
  rw [degreeTrunc_single, degreeTrunc_single, lerayHirsch_single, lerayHirsch_single]
  exact congrArg (Finsupp.single ()) (DFunLike.congr_fun h x).symm

/-- The Leray–Hirsch map between the levels `n` of the two truncations. -/
def lerayHirsch.trunc (S : AbFunctor A) (n : ℕ) :
    LinearMap.range (degreeTrunc (N := S) (F := G) d n) →+
      LinearMap.range (degreeTrunc (N := Φ.obj S) (F := F) (fun _ : Unit ↦ 0) n) :=
  (((Finsupp.lsingle () ∘ₗ lerayHirsch θ S).comp (Submodule.subtype _)).codRestrict _
    fun w ↦ by
      obtain ⟨u, hu⟩ := w.2
      refine ⟨(Finsupp.lsingle () ∘ₗ lerayHirsch θ S) u, ?_⟩
      refine (DFunLike.congr_fun (degreeTrunc_comp_lerayHirsch θ S n) u).symm.trans ?_
      exact congrArg (Finsupp.lsingle () ∘ₗ lerayHirsch θ S) hu).toAddMonoidHom

lemma isLerayHirschBasis_iff_allBijective_truncMap (S : AbFunctor A) :
    IsLerayHirschBasis θ S ↔ AllBijective fun n : ℕ ↦ ⇑(lerayHirsch.trunc θ S n) := by
  have comm (n : ℕ) (a : I →₀ TotalH S G) :
      lerayHirsch θ S (degreeTrunc d n a) = truncBelow 0 n (lerayHirsch θ S a) := by
    have h := DFunLike.congr_fun
      (DFunLike.congr_fun (degreeTrunc_comp_lerayHirsch θ S n) a) ()
    change (Finsupp.single () (lerayHirsch θ S (degreeTrunc d n a))) () =
      degreeTrunc (fun _ : Unit ↦ 0) n (Finsupp.single () (lerayHirsch θ S a)) () at h
    rwa [degreeTrunc_apply, Finsupp.single_eq_same, Finsupp.single_eq_same] at h
  have val (n : ℕ) (x : LinearMap.range (degreeTrunc (N := S) (F := G) d n)) :
      (lerayHirsch.trunc θ S n x).1 () = lerayHirsch θ S x.1 := by
    change (Finsupp.single () (lerayHirsch θ S x.1)) () = _
    rw [Finsupp.single_eq_same]
  constructor
  · intro h n
    refine ⟨fun x y hxy ↦ ?_, fun z ↦ ?_⟩
    · refine Subtype.ext (h.1 ?_)
      rw [← val, ← val, hxy]
    · obtain ⟨a, ha⟩ := h.2 (z.1 ())
      refine ⟨⟨degreeTrunc d n a, a, rfl⟩, Subtype.ext ?_⟩
      have hz : truncBelow 0 n (z.1 ()) = z.1 () := by
        have := DFunLike.congr_fun ((mem_range_degreeTrunc _ _ _).1 z.2) ()
        rwa [degreeTrunc_apply] at this
      refine Finsupp.ext fun _ ↦ ?_
      change (lerayHirsch.trunc θ S n ⟨degreeTrunc d n a, a, rfl⟩).1 () = z.1 ()
      rw [val]
      change lerayHirsch θ S (degreeTrunc d n a) = z.1 ()
      rw [comm, ha, hz]
  · intro h
    refine ⟨(injective_iff_map_eq_zero _).2 fun a ha ↦ ?_, fun b ↦ ?_⟩
    · have h_zero (n : ℕ) : degreeTrunc d n a = 0 := by
        have : (⟨degreeTrunc d n a, a, rfl⟩ :
            LinearMap.range (degreeTrunc (N := S) (F := G) d n)) = 0 := by
          refine (h n).1 (Subtype.ext (Finsupp.ext fun _ ↦ ?_))
          rw [map_zero, val]
          change lerayHirsch θ S (degreeTrunc d n a) = 0
          rw [comm, ha, map_zero]
        exact congrArg Subtype.val this
      refine Finsupp.ext fun i ↦ DFinsupp.ext fun m ↦ ?_
      have h_m := congrArg (fun w : I →₀ TotalH S G ↦ w i m) (h_zero (m + d i + 1))
      simp only [degreeTrunc_apply, truncBelow_apply] at h_m
      rwa [if_pos (by omega)] at h_m
    · induction b using DirectSum.induction_on with
      | zero => exact ⟨0, map_zero _⟩
      | of m z =>
        have hz : degreeTrunc (fun _ : Unit ↦ 0) (m + 1) (Finsupp.single () z.toTotalH) =
            Finsupp.single () z.toTotalH := by
          rw [degreeTrunc_single, truncBelow_of, if_pos (by omega)]
        obtain ⟨x, hx⟩ := (h (m + 1)).2 ⟨Finsupp.single () z.toTotalH, _, hz⟩
        refine ⟨x.1, ?_⟩
        have := congrArg (fun w ↦ w.1 ()) hx
        simp only [val] at this
        rwa [Finsupp.single_eq_same] at this
      | add b b' hb hb' =>
        obtain ⟨a, rfl⟩ := hb
        obtain ⟨a', rfl⟩ := hb'
        exact ⟨a + a', map_add _ _ _⟩

/-- The five and four lemma ladder: every square is naturality of the matrix. -/
lemma lerayHirsch.longExact_hom {X₁ X₂ X₃ : AbFunctor A} {α : X₁ ⟶ X₂} {β : X₂ ⟶ X₃}
    (h : IsShortExact α β) :
    (truncMap.longExact (F := G) h d).Hom
      (truncMap.longExact (F := F) (h.map_of_exact Φ) (fun _ : Unit ↦ 0))
      (lerayHirsch.trunc θ X₃) (lerayHirsch.trunc θ X₂) (lerayHirsch.trunc θ X₁) := by
  have square {S S' : AbFunctor A} (ξ : TotalH S' S) (ζ : TotalH (Φ.obj S') (Φ.obj S))
      (hξ : TotalH.map Φ ξ = ζ) (w : I →₀ TotalH S G) :
      Finsupp.single () (lerayHirsch θ S'
          (w.mapRange (TotalH.comp ξ) (TotalH.comp ξ).map_zero)) =
        (Finsupp.single () (lerayHirsch θ S w)).mapRange (TotalH.comp ζ)
          (TotalH.comp ζ).map_zero := by
    rw [lerayHirsch_mapRange_comp θ hξ, Finsupp.mapRange_single]
  refine ⟨fun n x ↦ Subtype.ext ?_, fun n x ↦ Subtype.ext ?_, fun n x ↦ Subtype.ext ?_⟩
  · exact square _ _ (TotalH.map_homClass Φ β) x.1
  · exact square _ _ (TotalH.map_homClass Φ α) x.1
  · exact square _ _ (TotalH.map_extClass Φ h) x.1

lemma lerayHirsch.devissage :
    Devissage fun (S : AbFunctor A) (n : ℕ) ↦ ⇑(lerayHirsch.trunc θ S n) := by
  refine
    { bijectiveUpTo_quotient := fun h ↦ (lerayHirsch.longExact_hom θ h).four_lemma
      isClosedClass := ⟨fun S hS ↦ (isLerayHirschBasis_iff_allBijective_truncMap θ S).1 ?_,
        fun _ _ _ _ _ h ↦ (lerayHirsch.longExact_hom θ h).five_lemma⟩ }
  -- both sides of the matrix vanish at a zero rule
  have h_src (n : ℕ) : Subsingleton (H S G n) := H.subsingleton_of_subsingleton hS G n
  have h_tgt (n : ℕ) : Subsingleton (H (Φ.obj S) F n) :=
    H.subsingleton_of_subsingleton (IsExactFunctor.zero (Φ := Φ) S hS) F n
  refine ⟨fun x y _ ↦ Finsupp.ext fun i ↦ DFinsupp.ext fun m ↦ (h_src m).elim _ _,
    fun y ↦ ⟨0, DFinsupp.ext fun m ↦ (h_tgt m).elim _ _⟩⟩

lemma isClosedClass_isLerayHirschBasis :
    IsClosedClass fun S : AbFunctor A ↦ IsLerayHirschBasis θ S := by
  have h : (fun S : AbFunctor A ↦ IsLerayHirschBasis θ S) =
      fun S ↦ AllBijective fun n : ℕ ↦ ⇑(lerayHirsch.trunc θ S n) :=
    funext fun S ↦ propext (isLerayHirschBasis_iff_allBijective_truncMap θ S)
  rw [h]
  exact (lerayHirsch.devissage θ).isClosedClass

/-! ## From representable rules to all rules -/

/-- Every rule `S` is a quotient of the free rule on a disjoint union of representables, one for
each element of `S`; induction on the number of degrees checked. -/
lemma Devissage.allBijective_of_allBijective_sigma_reprBy {D : Type 1} [Category.{0, 1} D]
    {M N : AbFunctor D → ℕ → Type*} {f : (S : AbFunctor D) → (n : ℕ) → M S n → N S n}
    (hf : Devissage f)
    (h_sum : ∀ (J : Type 1) (c : J → D),
      AllBijective (f (freeAb.obj (sigma fun j : J ↦ reprBy (c j))))) (S : AbFunctor D) :
    AllBijective (f S) := by
  refine allBijective_iff_forall_bijectiveUpTo.mpr fun r ↦ ?_
  induction r generalizing S with
  | zero => exact fun n ↦ ⟨fun h ↦ absurd h (Nat.not_lt_zero _),
      fun h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ r ih =>
    let J : Type 1 := Σ a : D, S.obj a
    let p : freeAb.obj (sigma fun j : J ↦ reprBy j.1) ⟶ S :=
      freeAb.desc (fun _ z ↦ S.map z.2.down z.1.2) fun B B' g z ↦ by
        change S.map (z.2.down ≫ g) z.1.2 = S.map g (S.map z.2.down z.1.2)
        rw [S.map_comp]
        rfl
    have hp (a : D) : Surjective (p.app a) := fun x ↦
      ⟨FreeAbelianGroup.of ⟨⟨a, x⟩, ULift.up (𝟙 a)⟩, by
        refine (FreeAbelianGroup.lift_apply_of _ _).trans ?_
        change S.map (𝟙 a) x = x
        rw [S.map_id]
        rfl⟩
    exact hf.bijectiveUpTo_quotient (abKer.shortExact p hp)
      (allBijective_iff_forall_bijectiveUpTo.mp (h_sum J fun j ↦ j.1) (r + 1)) (ih (abKer p))

/-- If finitely many classes form a basis at every representable rule, they form a basis at every
rule. -/
lemma isLerayHirschBasis_of_reprBy [Finite I] {φ : C ⥤ A}
    {θ : ∀ i : I, H ((restrictAlong φ).obj G) F (d i)}
    (h_repr : ∀ c : A, IsLerayHirschBasis θ (freeAb.obj (reprBy c))) (S : AbFunctor A) :
    IsLerayHirschBasis θ S := by
  refine (isLerayHirschBasis_iff_allBijective_truncMap θ S).2
    ((lerayHirsch.devissage θ).allBijective_of_allBijective_sigma_reprBy
      (fun J c ↦ (isLerayHirschBasis_iff_allBijective_truncMap θ _).1 ?_) S)
  -- classes on a disjoint union are families of classes on the summands
  have h_inj {D : Type 1} [Category.{0, 1} D] (Y : J → D ⥤ Type 1) (K : AbFunctor D)
      (x x' : TotalH (freeAb.obj (sigma Y)) K)
      (h : ∀ j, TotalH.pullbackAlong (freeAb.map (sigma.ι Y j)) x =
        TotalH.pullbackAlong (freeAb.map (sigma.ι Y j)) x') : x = x' := by
    refine DFinsupp.ext fun m ↦ (H.sigma_bijective Y K m).injective (funext fun j ↦ ?_)
    have h_m := congrArg (fun z : TotalH (freeAb.obj (Y j)) K ↦ z m) (h j)
    simpa only [TotalH.pullbackAlong_eq_map, DirectSum.map_apply] using h_m
  let Y (j : J) : A ⥤ Type 1 := reprBy (c j)
  let restr (x : I →₀ TotalH (freeAb.obj (sigma Y)) G) (j : J) :
      I →₀ TotalH (freeAb.obj (Y j)) G :=
    x.mapRange (TotalH.pullbackAlong (freeAb.map (sigma.ι Y j))) (map_zero _)
  have h_comm (x : I →₀ TotalH (freeAb.obj (sigma Y)) G) (j : J) :
      lerayHirsch θ (freeAb.obj (Y j)) (restr x j) =
        TotalH.pullbackAlong (freeAb.map (sigma.ι (fun j ↦ φ ⋙ Y j) j))
          (lerayHirsch θ (freeAb.obj (sigma Y)) x) :=
    lerayHirsch_mapRange_comp θ (TotalH.map_homClass (restrictAlong φ) _) x
  refine ⟨fun x x' h ↦ Finsupp.ext fun i ↦ h_inj Y G _ _ fun j ↦ ?_, fun y ↦ ?_⟩
  · have hj : restr x j = restr x' j := (h_repr (c j)).1 (by
      rw [h_comm, h_comm]
      exact congrArg _ h)
    exact DFunLike.congr_fun hj i
  · choose w hw using fun j ↦ (h_repr (c j)).2
      (TotalH.pullbackAlong (freeAb.map (sigma.ι (fun j ↦ φ ⋙ Y j) j)) y)
    -- representables have no higher classes, so only the degree `0` parts need gluing
    choose z hz using fun i ↦ (H.sigma_bijective Y G 0).surjective fun j ↦ w j i 0
    let x : I →₀ TotalH (freeAb.obj (sigma Y)) G :=
      Finsupp.equivFunOnFinite.symm fun i ↦ (z i).toTotalH
    have hx (j : J) : restr x j = w j := by
      refine Finsupp.ext fun i ↦ DFinsupp.ext fun m ↦ ?_
      change TotalH.pullbackAlong (freeAb.map (sigma.ι Y j)) (z i).toTotalH m = w j i m
      rw [TotalH.pullbackAlong_of]
      cases m with
      | zero => exact (DirectSum.of_eq_same (β := fun m ↦ H (freeAb.obj (Y j)) G m) _ _).trans
          (congrFun (hz i) j)
      | succ m => exact (H.subsingleton_repr (c j) G m).elim _ _
    refine ⟨x, h_inj (fun j ↦ φ ⋙ Y j) F _ _ fun j ↦ ?_⟩
    exact (h_comm x j).symm.trans ((congrArg _ (hx j)).trans (hw j))

end New.Variety

end
