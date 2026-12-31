import Lib.Cohomology.Etale.Basic

/-!
# When comparison maps of cochain cohomology are bijective

Tools: the long exact sequences of `Basic` (source and coefficients), cochains on disjoint unions as
products, the resolution of the image of `p : E ⟶ Y` by fibre powers of `E` (tuples with
witnesses), and universal points (representable fibres).
-/

noncomputable section

namespace New.Variety

open CategoryTheory Function

/-! ## Long exact sequences and their consequences -/

section Sequences

variable {C C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']
  {M₁ M₂ M₃ F G₁ G₂ G₃ N : AbFunctor C} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}

/-- `0 → H⁰(M₃) → H⁰(M₂) → H⁰(M₁) → H¹(M₃) → ⋯`. -/
abbrev LongExactSeq.contravariant (h : IsShortExact α β) (F : AbFunctor C) : LongExactSeq :=
  H.sourceSeq F h

/-- `0 → H⁰(N,G₁) → H⁰(N,G₂) → H⁰(N,G₃) → H¹(N,G₁) → ⋯`. -/
abbrev LongExactSeq.covariant {γ : G₁ ⟶ G₂} {δ : G₂ ⟶ G₃} (h : IsShortExact γ δ)
    (N : AbFunctor C) : LongExactSeq :=
  H.coeffSeq h N

/-- A comparison maps the source sequence to the source sequence. -/
lemma Comparison.pull_hom_contravariant {F' : AbFunctor C'} (c : Comparison F F')
    {M₁' M₂' M₃' : AbFunctor C'} {α' : M₁' ⟶ M₂'} {β' : M₂' ⟶ M₃'} (h : IsShortExact α β)
    (h' : IsShortExact α' β') (a₁ : M₁' ⟶ c.functor ⋙ M₁) (a₂ : M₂' ⟶ c.functor ⋙ M₂)
    (a₃ : M₃' ⟶ c.functor ⋙ M₃) (h₁ : α' ≫ a₂ = a₁ ≫ c.functor.whiskerLeft α)
    (h₂ : β' ≫ a₃ = a₂ ≫ c.functor.whiskerLeft β) :
    (LongExactSeq.contravariant h F).Hom (LongExactSeq.contravariant h' F')
      (c.pull a₃) (c.pull a₂) (c.pull a₁) where
  comm_f n x := (c.map_pull_eq_pull_map h₂ n x).symm
  comm_g n x := (c.map_pull_eq_pull_map h₁ n x).symm
  comm_delta n x := by
    change H.map F' a₃ (n + 1) (H.push _ c.coeffHom (n + 1)
        (H.restrict c.functor (n + 1) (H.deltaSource h F n x))) =
      H.deltaSource h' F' n (H.map F' a₁ n (H.push _ c.coeffHom n (H.restrict c.functor n x)))
    simp only [← H.mapExactFunctor_restrictAlong]
    rw [H.mapExactFunctor_deltaSource, H.push_deltaSource,
      H.deltaSource_natural (h.map_of_exact (restrictAlong c.functor)) h' a₁ a₂ a₃ h₁ h₂]
    rfl

/-- The comparison map along the coefficient maps and `α` is restriction, push, pull. -/
lemma Comparison.pull_apply {F' : AbFunctor C'} (c : Comparison F F') {N' : AbFunctor C'}
    (α : N' ⟶ c.functor ⋙ N) (n : ℕ) (x : H N F n) :
    c.pull α n x = H.map F' α n (H.push _ c.coeffHom n
      (x.mapExactFunctor (restrictAlong c.functor))) := by
  rw [H.mapExactFunctor_restrictAlong]
  rfl

/-- A comparison maps the coefficient sequence to the coefficient sequence. -/
lemma Comparison.pull_hom_covariant {G₁' G₂' G₃' N' : AbFunctor C'} {γ : G₁ ⟶ G₂} {δ : G₂ ⟶ G₃}
    {γ' : G₁' ⟶ G₂'} {δ' : G₂' ⟶ G₃'} (h : IsShortExact γ δ) (h' : IsShortExact γ' δ')
    {φ : C' ⥤ C} (a₁ : φ ⋙ G₁ ⟶ G₁') (a₂ : φ ⋙ G₂ ⟶ G₂') (a₃ : φ ⋙ G₃ ⟶ G₃')
    (h₁ : φ.whiskerLeft γ ≫ a₂ = a₁ ≫ γ') (h₂ : φ.whiskerLeft δ ≫ a₃ = a₂ ≫ δ')
    (α : N' ⟶ φ ⋙ N) :
    (LongExactSeq.covariant h N).Hom (LongExactSeq.covariant h' N')
      ((Comparison.of φ a₁).pull α) ((Comparison.of φ a₂).pull α)
      ((Comparison.of φ a₃).pull α) where
  comm_f n x := (Comparison.of φ a₁).pull_push a₂ γ γ' h₁ α x
  comm_g n x := (Comparison.of φ a₂).pull_push a₃ δ δ' h₂ α x
  comm_delta n x := by
    change H.map G₁' α (n + 1) (H.push _ a₁ (n + 1) (H.restrict φ (n + 1) (H.delta h N n x))) =
      H.delta h' N' n (H.map G₃' α n (H.push _ a₃ n (H.restrict φ n x)))
    rw [H.restrict_delta φ h (h.map_of_exact (restrictAlong φ)),
      H.push_delta (h.map_of_exact (restrictAlong φ)) h' a₁ a₂ a₃ h₁ h₂, H.map_delta]


/-- The pull-back along the inclusion of a short exact sequence is bijective iff the quotient has
no cohomology. -/
lemma isCohomEquiv_iff_subsingleton (h : IsShortExact α β) (F : AbFunctor C) :
    IsCohomEquiv F α ↔ ∀ n : ℕ, Subsingleton (H M₃ F n) := by
  let L := LongExactSeq.contravariant h F
  constructor
  · intro hα n
    have hf : Injective (L.f n) := L.f_injective_of_g_surjective fun m _ ↦ (hα m).surjective
    have h0 : ∀ x : H M₃ F n, L.f n x = 0 := fun x ↦
      (hα n).injective (((L.exact_f_g n).apply_apply_eq_zero x).trans (map_zero _).symm)
    exact ⟨fun x y ↦ hf ((h0 x).trans (h0 y).symm)⟩
  · intro h0 n
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨z, hz⟩ := (L.exact_f_g n x).1 hx
      have : z = (0 : H M₃ F n) := (h0 n).elim _ _
      rw [← hz, this]
      exact map_zero _
    · exact (L.exact_g_delta n y).1 ((h0 (n + 1)).elim _ _)

/-- If the subobject has no cohomology, the quotient map is an equivalence. -/
lemma isCohomEquiv_quotient_of_acyclic (h : IsShortExact α β)
    (h₁ : ∀ (n : ℕ) (x : H M₁ F n), x = 0) : IsCohomEquiv F β := by
  intro n
  let L := LongExactSeq.contravariant h F
  have hg (m : ℕ) : Surjective (L.g m) := fun z ↦ ⟨0, (map_zero _).trans (h₁ m z).symm⟩
  exact ⟨L.f_injective_of_g_surjective fun m _ ↦ hg m,
    fun y ↦ (L.exact_f_g n y).1 (h₁ n _)⟩

/-- A rule of groups with every value trivial has no cohomology. -/
lemma H.subsingleton_of_subsingleton (hN : ∀ A : C, Subsingleton (N.obj A)) (F : AbFunctor C)
    (n : ℕ) : Subsingleton (H N F n) := by
  have hred (A : C) : Subsingleton (RedFree (N.obj A)) := by
    have : ∀ f : RedFree (N.obj A) →+ RedFree (N.obj A), f = 0 := fun f ↦
      RedFree.hom_ext fun x ↦ by
        have hx : x = 0 := (hN A).elim _ _
        have h0 : RedFree.of x = 0 := by
          rw [hx]
          exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples _)
        simp [h0]
    exact ⟨fun a b ↦ by
      have h := DFunLike.congr_fun (this (AddMonoidHom.id _))
      exact (h a).trans (h b).symm⟩
  have hP (m : ℕ) : Subsingleton (Coch (redFree N) F m) := by
    refine ⟨fun c c' ↦ funext fun s ↦ DFunLike.ext _ _ fun t ↦ ?_⟩
    have : Subsingleton ((redFree N).obj (s.obj 0)) := hred (s.obj 0)
    have ht : t = 0 := Subsingleton.elim _ _
    rw [ht, map_zero, map_zero]
  have hQ (m : ℕ) : Subsingleton (Coch (relAb N) F m) := by
    refine ⟨fun c c' ↦ funext fun s ↦ DFunLike.ext _ _ fun t ↦ ?_⟩
    have : Subsingleton (RedFree (N.obj (s.obj 0))) := hred (s.obj 0)
    have ht : t = 0 := Subtype.ext (Subsingleton.elim _ _)
    rw [ht, map_zero, map_zero]
  have hT : Subsingleton ((resCx N F).X n) := by
    cases n with
    | zero => exact hP 0
    | succ m =>
      have := hP (m + 1)
      have := hQ m
      exact inferInstanceAs (Subsingleton (Coch (redFree N) F (m + 1) × Coch (relAb N) F m))
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  obtain ⟨w, rfl⟩ := (resCx N F).cls_surjective n y
  exact congrArg _ (Subtype.ext (hT.elim _ _))

/-- A zero rule has no cohomology. -/
lemma H.subsingleton_of_id_eq_zero (hN : 𝟙 N = 0) (F : AbFunctor C) (n : ℕ) :
    Subsingleton (H N F n) := by
  refine H.subsingleton_of_subsingleton (fun A ↦ ⟨fun x y ↦ ?_⟩) F n
  have h0 (z : N.obj A) : z = 0 := congrArg (fun f : N ⟶ N ↦ f.app A z) hN
  rw [h0 x, h0 y]

/-- A map into the middle term that dies in the quotient lifts to the first term. -/
lemma IsShortExact.exists_lift (h : IsShortExact α β) (k : N ⟶ M₂) (hk : k ≫ β = 0) :
    ∃ l : N ⟶ M₁, l ≫ α = k := by
  have hex (A : C) (z : N.obj A) : ∃ w : M₁.obj A, α.app A w = k.app A z :=
    (h.exact A _).1 (ConcreteCategory.congr_hom (NatTrans.congr_app hk A) z)
  choose l hl using hex
  refine ⟨{ app := fun A ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk' (l A) fun z z' ↦ h.inj A ?_)
            naturality := fun A B f ↦ ?_ }, ?_⟩
  · rw [map_add, hl, hl, hl, map_add]
  · refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun z ↦ h.inj B ?_)
    change α.app B (l B (N.map f z)) = α.app B (M₁.map f (l A z))
    rw [hl, NatTrans.naturality_apply α, hl, NatTrans.naturality_apply k]
  · ext A z
    exact hl A z

/-- Let `(γ, y)` map the quotient part of `0 → S₁ → S₂ → S₃ → 0` to that of
`0 → T₁ → T₂ → T₃ → 0`. Then `y_*x · β_*[T] = z_*(x · [S])`, where `z` is `β` on the induced map
`S₁ → T₁`. -/
lemma exists_map_extClass_comp {S₁ S₂ S₃ T₁ T₂ T₃ F : AbFunctor C} {f : S₁ ⟶ S₂} {g : S₂ ⟶ S₃}
    {f' : T₁ ⟶ T₂} {g' : T₂ ⟶ T₃} (hS : IsShortExact f g) (hT : IsShortExact f' g')
    (β : T₁ ⟶ F) {N : AbFunctor C} {n : ℕ} (x : H N S₃ n) (γ : S₂ ⟶ T₂) (y : S₃ ⟶ T₃)
    (h_comm : g ≫ y = γ ≫ g') :
    ∃ z : S₁ ⟶ F,
      (∀ (A : C) (s : S₁.obj A) (w : F.obj A),
        (∃ t : T₁.obj A, f'.app A t = γ.app A (f.app A s) ∧ β.app A t = w) → w = z.app A s) ∧
      H.yoneda (H.push N y n x) (H.push T₃ β 1 hT.extClass) rfl =
        H.push N z (n + 1) (H.delta hS N n x) := by
  obtain ⟨z₁, hz₁⟩ := hT.exists_lift (f ≫ γ) (by
    rw [Category.assoc, ← h_comm, ← Category.assoc, hS.comp_eq_zero, Limits.zero_comp])
  refine ⟨z₁ ≫ β, fun A s w ⟨t, ht, hw⟩ ↦ ?_, ?_⟩
  · have : t = z₁.app A s := hT.inj A
      (ht.trans (ConcreteCategory.congr_hom (NatTrans.congr_app hz₁ A) s).symm)
    rw [← hw, this]
    rfl
  · rw [← H.yoneda_push, ← H.delta_eq_yoneda, ← H.push_delta hS hT z₁ γ y hz₁.symm h_comm,
      ← H.push_comp]

/-- Cochains on a disjoint union are families of cochains. -/
lemma H.sigma_bijective {J : Type 1} (X : J → C ⥤ Type 1) (F : AbFunctor C) (n : ℕ) :
    Bijective fun (x : H (freeAb.obj (sigma X)) F n) (j : J) ↦
      H.map F (freeAb.map (sigma.ι X j)) n x := by
  sorry -- a function of a point of `⊔ Xⱼ` and a string is a family of such functions

/-- Every rule of groups is a quotient of `⊕ ℤ[h_A]` over its elements, which has no higher
cohomology; the sequence gives dimension shifting in the source. -/
lemma exists_acyclic_cover (M : AbFunctor C) :
    ∃ (P K : AbFunctor C) (i : K ⟶ P) (p : P ⟶ M), IsShortExact i p ∧
      ∀ (F : AbFunctor C) (n : ℕ), Subsingleton (H P (coind F) (n + 1)) :=
  sorry -- `P = ℤ[⊔_{A, x ∈ M(A)} h_A]`, `K` the objectwise kernel

/-- Cohomology of a product of coefficients is the product. -/
lemma H.pi_bijective {I : Type} (F : I → AbFunctor C) (N : AbFunctor C) (n : ℕ) :
    Bijective fun (x : H N (piAbFunctor F) n) (i : I) ↦ H.push N (piAbFunctor.π F i) n x := by
  sorry -- cochains with values in a product are products of cochains

end Sequences

/-! ## Tuples with witnesses and the class of a cocycle -/

section WitnessCocycles

open MonoidalCategory

variable {C : Type 1} [Category.{0, 1} C] {m n : ℕ} {V L : C ⥤ Type 1}
  (R : Subfunctor (V ⊗ L))

/-- A point `x` of `V` with `m` witnesses `lᵢ`, `(x, lᵢ) ∈ R`. -/
def witnessed (m : ℕ) : C ⥤ Type 1 where
  obj A := {t : V.obj A × (Fin m → L.obj A) // ∀ i, (t.1, t.2 i) ∈ R.obj A}
  map f := ↾fun t ↦ ⟨(V.map f t.1.1, fun i ↦ L.map f (t.1.2 i)), fun i ↦ R.map f (t.2 i)⟩

namespace witnessed

/-- The `i`-th new witness is the `g i`-th old one. -/
def reindexWitness (g : Fin m → Fin n) : witnessed R n ⟶ witnessed R m where
  app _ := ↾fun t ↦ ⟨(t.1.1, t.1.2 ∘ g), fun i ↦ t.2 (g i)⟩

/-- `∂ = ∑ (-1)ʲ (forget witness j)`. -/
def boundary (m : ℕ) : freeAb.obj (witnessed R (m + 1)) ⟶ freeAb.obj (witnessed R m) :=
  ∑ j : Fin (m + 1), (-1) ^ j.val • freeAb.map (reindexWitness R j.succAbove)

lemma boundary_comp_boundary (m : ℕ) : boundary R (m + 1) ≫ boundary R m = 0 := by
  sorry -- the double sum cancels in pairs: omit `i` then `j` equals omit `j'` then `i'`

def boundaryFromCoker (m : ℕ) : abCoker (boundary R (m + 1)) ⟶ freeAb.obj (witnessed R m) :=
  abCoker.desc (α := boundary R (m + 1)) (boundary R m) (boundary_comp_boundary R m)

lemma proj_comp_boundaryFromCoker (m : ℕ) :
    abCoker.π (boundary R (m + 1)) ≫ boundaryFromCoker R m = boundary R m := rfl

/-- Without witnesses a tuple is just a point. -/
def noWitness : witnessed R 0 ≅ V :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso
    { toFun := fun t ↦ t.1.1
      invFun := fun x ↦ ⟨(x, Fin.elim0), fun i ↦ i.elim0⟩
      left_inv := fun t ↦ Subtype.ext (Prod.ext rfl (funext fun i ↦ i.elim0))
      right_inv := fun _ ↦ rfl })

variable {R}

/-- A point with a witness is a boundary. -/
lemma proj_boundary_of_eq_zero {A : C} {t : (witnessed R 0).obj A}
    (h : ∃ l : L.obj A, (t.1.1, l) ∈ R.obj A) :
    (abCoker.π (boundary R 0)).app A (FreeAbelianGroup.of t) = 0 := by
  obtain ⟨l, hl⟩ := h
  refine (QuotientAddGroup.eq_zero_iff _).2
    ⟨FreeAbelianGroup.of ⟨(t.1.1, fun _ ↦ l), fun _ ↦ hl⟩, ?_⟩
  sorry -- `∂` of the one-witness tuple is its only face, which is `t`

/-- `0 → Cₘ₊₁/∂ → Cₘ → Cₘ/∂ → 0`: prepending a chosen witness contracts the complex. -/
lemma shortExact_boundaryFromCoker (m : ℕ) :
    IsShortExact (boundaryFromCoker R m) (abCoker.π (boundary R m)) where
  inj A := by
    sorry -- with `h (x; l) = (x; w(x), l)` for a chosen witness `w(x)`, `∂h + h∂ = id`
  exact A x := by
    refine (QuotientAddGroup.eq_zero_iff x).trans ⟨?_, ?_⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(abCoker.π (boundary R (m + 1))).app A y, rfl⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨y, rfl⟩ := abCoker.π_surjective (boundary R (m + 1)) A z
      exact ⟨y, rfl⟩
  surj A := abCoker.π_surjective _ A

variable {U : Subfunctor V} (hU : ∀ A : C, ∀ x ∈ U.obj A, ∃ l : L.obj A, (x, l) ∈ R.obj A)
  {F : AbFunctor C}

/-- `x ↦ [x]` from `ℤ[V]/ℤ[U]`; points of `U` have witnesses. -/
def fromRel : relFreeAb U ⟶ abCoker (boundary R 0) :=
  abCoker.desc (freeAb.map (noWitness R).inv ≫ abCoker.π (boundary R 0))
    (freeAb.hom_ext fun A x ↦ proj_boundary_of_eq_zero (hU A x.1 x.2))

/-- The universal class: apply `n` connecting maps to `fromRel`. -/
def universalClass : ∀ n : ℕ, H (relFreeAb U) (abCoker (boundary R n)) n
  | 0 => H.mk₀ (fromRel hU)
  | n + 1 => H.delta (shortExact_boundaryFromCoker (R := R) n) (relFreeAb U) n (universalClass n)

lemma universalClass_zero : universalClass hU 0 = H.mk₀ (fromRel hU) := rfl

lemma universalClass_succ (n : ℕ) :
    universalClass hU (n + 1) =
      H.delta (shortExact_boundaryFromCoker (R := R) n) (relFreeAb U) n (universalClass hU n) :=
  rfl

/-- The class of a cocycle `y` on tuples with `n` witnesses modulo boundaries. -/
def cocycleClass : (abCoker (boundary R n) ⟶ F) →+ H (relFreeAb U) F n :=
  AddMonoidHom.mk' (fun y ↦ H.push (relFreeAb U) y n (universalClass hU n)) fun y y' ↦
    DFunLike.congr_fun (map_add (H.pushHom (relFreeAb U) F n) y y') (universalClass hU n)

lemma cocycleClass_apply (y : abCoker (boundary R n) ⟶ F) :
    cocycleClass hU y = H.push (relFreeAb U) y n (universalClass hU n) := rfl

/-- An exact functor `Φ` carries classes of cocycles to classes of cocycles, given maps `q m` of
tuples with `m` witnesses compatible with reindexing and, in degree `0`, with `α`. -/
lemma map_cocycleClass {C' : Type 1} [Category.{0, 1} C'] {F' : AbFunctor C'}
    {V' L' : C' ⥤ Type 1} {R' : Subfunctor (V' ⊗ L')} {U' : Subfunctor V'}
    (hU' : ∀ A : C', ∀ x ∈ U'.obj A, ∃ l : L'.obj A, (x, l) ∈ R'.obj A)
    (Φ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ] (β : Φ.obj F ⟶ F')
    {α : relFreeAb U' ⟶ Φ.obj (relFreeAb U)}
    (q : ∀ m : ℕ, freeAb.obj (witnessed R' m) ⟶ Φ.obj (freeAb.obj (witnessed R m)))
    (h_deg_zero : ∀ (A : C') (x : V'.obj A),
      (α ≫ Φ.map (fromRel hU)).app A (relFreeAb.mk U' x) =
        (q 0 ≫ Φ.map (abCoker.π (boundary R 0))).app A
          (FreeAbelianGroup.of ((noWitness R').inv.app A x)))
    (h_reindex : ∀ (m n : ℕ) (g : Fin m → Fin n),
      freeAb.map (reindexWitness R' g) ≫ q m = q n ≫ Φ.map (freeAb.map (reindexWitness R g)))
    (y : abCoker (boundary R n) ⟶ F) :
    ∃ y' : abCoker (boundary R' n) ⟶ F',
      abCoker.π (boundary R' n) ≫ y' = q n ≫ Φ.map (abCoker.π (boundary R n) ≫ y) ≫ β ∧
      H.map F' α n (H.push (Φ.obj (relFreeAb U)) β n ((cocycleClass hU y).mapExactFunctor Φ)) =
        cocycleClass hU' y' := by
  have : Φ.Additive := IsExactFunctor.additive Φ
  -- the maps `q m` commute with `∂`, hence descend to the quotients by boundaries
  have h_bd (m : ℕ) : boundary R' m ≫ q m = q (m + 1) ≫ Φ.map (boundary R m) := by
    rw [boundary, boundary, Φ.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Φ.map_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul, h_reindex]
  have h0 (m : ℕ) : boundary R' m ≫ q m ≫ Φ.map (abCoker.π (boundary R m)) = 0 := by
    have hπ : boundary R m ≫ abCoker.π (boundary R m) = 0 := by
      ext A x
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
    rw [← Category.assoc, h_bd, Category.assoc, ← Φ.map_comp, hπ, Φ.map_zero, Limits.comp_zero]
  let k (m : ℕ) : abCoker (boundary R' m) ⟶ Φ.obj (abCoker (boundary R m)) :=
    abCoker.desc (q m ≫ Φ.map (abCoker.π (boundary R m))) (h0 m)
  have hk (m : ℕ) : abCoker.π (boundary R' m) ≫ k m = q m ≫ Φ.map (abCoker.π (boundary R m)) := by
    ext A x
    rfl
  -- the universal class is carried to the universal class, one connecting map at a time
  have h_cl (n : ℕ) : H.map (Φ.obj (abCoker (boundary R n))) α n
        ((universalClass hU n).mapExactFunctor Φ) =
      H.push (relFreeAb U') (k n) n (universalClass hU' n) := by
    induction n with
    | zero =>
      rw [universalClass_zero, universalClass_zero, H.mapExactFunctor_mk₀, H.map_mk₀, H.push_mk₀]
      exact congrArg H.mk₀ (relFreeAb.hom_ext fun A x ↦ h_deg_zero A x)
    | succ n ih =>
      have hS := shortExact_boundaryFromCoker (R := R) n
      have hS' := shortExact_boundaryFromCoker (R := R') n
      have h₁ : boundaryFromCoker R' n ≫ q n = k (n + 1) ≫ Φ.map (boundaryFromCoker R n) := by
        refine (cancel_epi (abCoker.π (boundary R' (n + 1)))).1 ?_
        rw [← Category.assoc, ← Category.assoc, hk, proj_comp_boundaryFromCoker, Category.assoc,
          ← Φ.map_comp, proj_comp_boundaryFromCoker]
        exact h_bd n
      rw [universalClass_succ, universalClass_succ, H.mapExactFunctor_delta, H.map_delta, ih]
      exact (H.push_delta hS' (hS.map_of_exact Φ) (k (n + 1)) (q n) (k n) h₁ (hk n) _ n _).symm
  refine ⟨k n ≫ Φ.map y ≫ β, ?_, ?_⟩
  · rw [← Category.assoc, hk, Category.assoc, Φ.map_comp, Category.assoc]
  · rw [cocycleClass_apply, cocycleClass_apply, H.mapExactFunctor_push, ← H.push_comp, H.map_push,
      h_cl, ← H.push_comp]

/-- Pulling back the class of a cocycle: read the cocycle through maps of points `u` and of
witnesses `v`. -/
lemma pull_cocycleClass {C' : Type 1} [Category.{0, 1} C'] {F' : AbFunctor C'}
    {V' L' : C' ⥤ Type 1} {R' : Subfunctor (V' ⊗ L')} {U' : Subfunctor V'}
    (hU' : ∀ A : C', ∀ x ∈ U'.obj A, ∃ l : L'.obj A, (x, l) ∈ R'.obj A)
    (c : Comparison F F') (u : V' ⟶ c.functor ⋙ V) (v : V' ⊗ L' ⟶ c.functor ⋙ L)
    (hR : ∀ A : C', ∀ x ∈ R'.obj A, (u.app A x.1, v.app A x) ∈ R.obj (c.functor.obj A))
    {y : abCoker (boundary R n) ⟶ F} {y' : abCoker (boundary R' n) ⟶ F'}
    (hy : ∀ (A : C') (t : (witnessed R' n).obj A),
      c.coeffHom.app A ((abCoker.π (boundary R n) ≫ y).app (c.functor.obj A)
          (FreeAbelianGroup.of ⟨(u.app A t.1.1, fun i ↦ v.app A (t.1.1, t.1.2 i)),
            fun i ↦ hR A _ (t.2 i)⟩)) =
        (abCoker.π (boundary R' n) ≫ y').app A (FreeAbelianGroup.of t))
    {α : relFreeAb U' ⟶ c.functor ⋙ relFreeAb U}
    (hα : ∀ (A : C') (x : V'.obj A),
      α.app A (relFreeAb.mk U' x) = relFreeAb.mk U (u.app A x)) :
    c.pull α n (cocycleClass hU y) = cocycleClass hU' y' := by
  -- `(u, v)` sends points with witnesses for `R'` to points with witnesses for `R`
  let q (m : ℕ) : witnessed R' m ⟶ c.functor ⋙ witnessed R m :=
    { app := fun A ↦ ↾fun t ↦
        ⟨(u.app A t.1.1, fun i ↦ v.app A (t.1.1, t.1.2 i)), fun i ↦ hR A _ (t.2 i)⟩
      naturality := fun A B f ↦ by
        ext t
        exact Subtype.ext (Prod.ext (NatTrans.naturality_apply u f t.1.1)
          (funext fun i ↦ NatTrans.naturality_apply v f (t.1.1, t.1.2 i))) }
  have h_zero (A : C') (x : V'.obj A) :
      (α ≫ (restrictAlong c.functor).map (fromRel hU)).app A (relFreeAb.mk U' x) =
        (freeAbMap (q 0) ≫ (restrictAlong c.functor).map (abCoker.π (boundary R 0))).app A
          (FreeAbelianGroup.of ((noWitness R').inv.app A x)) := by
    change (fromRel hU).app _ (α.app A (relFreeAb.mk U' x)) = _
    rw [hα]
    exact congrArg (fun t ↦ (abCoker.π (boundary R 0)).app _ (FreeAbelianGroup.of t))
      (Subtype.ext (Prod.ext rfl (funext fun i ↦ i.elim0)))
  obtain ⟨z, hz, h_coc⟩ := map_cocycleClass hU hU' (restrictAlong c.functor) c.coeffHom
    (α := α) (fun m ↦ freeAbMap (q m)) h_zero
    (fun _ _ _ ↦ freeAb.hom_ext fun _ _ ↦ rfl) y
  have e : z = y' := by
    refine (cancel_epi (abCoker.π (boundary R' n))).1 ?_
    rw [hz]
    exact freeAb.hom_ext fun A t ↦ hy A t
  rw [← e, ← h_coc, c.pull_apply]

end witnessed

end WitnessCocycles

/-! ## Closed classes, five and four lemmas, Čech descent -/

section CechDescent

variable {C C' D : Type 1} [Category.{0, 1} C] [Category.{0, 1} C'] [Category.{0, 1} D]
  {Y E : D ⥤ Type 1} (p : E ⟶ Y) {A B : (D ⥤ AddCommGrpCat.{1}) → ℕ → Type*}
  (f : ∀ (N : D ⥤ AddCommGrpCat.{1}) (n : ℕ), A N n → B N n)

/-- A class of rules of groups containing zero such that, in a short exact sequence whose first
term belongs, the middle belongs iff the last does. -/
def IsClosedClass (P : (D ⥤ AddCommGrpCat.{1}) → Prop) : Prop :=
  (∀ N : D ⥤ AddCommGrpCat.{1}, (∀ a, Subsingleton (N.obj a)) → P N) ∧
  ∀ (N₁ N₂ N₃ : D ⥤ AddCommGrpCat.{1}) (α : N₁ ⟶ N₂) (β : N₂ ⟶ N₃),
    IsShortExact α β → P N₁ → (P N₂ ↔ P N₃)

lemma IsClosedClass.iff_of_isIso {P : (D ⥤ AddCommGrpCat.{1}) → Prop} (hP : IsClosedClass P)
    {M N : D ⥤ AddCommGrpCat.{1}} (g : M ⟶ N) [IsIso g] : P M ↔ P N := by
  have hz : ∀ a, Subsingleton ((abCoker (𝟙 M)).obj a) := fun a ↦ ⟨fun x y ↦ by
    have h0 : ∀ z : (abCoker (𝟙 M)).obj a, z = 0 := fun z ↦ by
      obtain ⟨w, rfl⟩ := abCoker.π_surjective (𝟙 M) a z
      exact (QuotientAddGroup.eq_zero_iff w).2 ⟨w, rfl⟩
    rw [h0 x, h0 y]⟩
  have hbij (a : D) : Bijective (g.app a) := (ConcreteCategory.isIso_iff_bijective _).1 inferInstance
  refine hP.2 _ M N 0 g ⟨fun a x y _ ↦ (hz a).elim _ _, fun a x ↦ ?_, fun a ↦ (hbij a).2⟩
    (hP.1 _ hz)
  constructor
  · intro hx
    exact ⟨0, ((hbij a).1 (hx.trans (map_zero _).symm)).symm⟩
  · rintro ⟨w, rfl⟩
    exact map_zero _

/-- Four lemma along short exact sequences, degree by degree. -/
structure StepwiseFourLemma : Prop where
  bijectiveUpTo_quotient {N₁ N₂ N₃ : D ⥤ AddCommGrpCat.{1}} {α : N₁ ⟶ N₂} {β : N₂ ⟶ N₃} {r : ℕ} :
    IsShortExact α β → BijectiveUpTo (f N₂) r → BijectiveUpTo (f N₁) (r - 1) →
      BijectiveUpTo (f N₃) r

/-- Four and five lemmas for a family of maps indexed by rules of groups and degrees. -/
structure Devissage : Prop extends StepwiseFourLemma f where
  isClosedClass : IsClosedClass (fun N ↦ AllBijective (f N))

lemma Comparison.devissage {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F')
    (Φ : (D ⥤ AddCommGrpCat.{1}) ⥤ C ⥤ AddCommGrpCat.{1})
    {Φ' : (D ⥤ AddCommGrpCat.{1}) ⥤ C' ⥤ AddCommGrpCat.{1}}
    (η : Φ' ⟶ Φ ⋙ restrictAlong c.functor) [IsExactFunctor Φ] [IsExactFunctor Φ'] :
    Devissage fun (N : D ⥤ AddCommGrpCat.{1}) (n : ℕ) ↦ c.pull (η.app N) n := by
  have ladder {N₁ N₂ N₃ : D ⥤ AddCommGrpCat.{1}} {α : N₁ ⟶ N₂} {β : N₂ ⟶ N₃}
      (h : IsShortExact α β) :=
    c.pull_hom_contravariant (IsExactFunctor.short (Φ := Φ) α β h)
      (IsExactFunctor.short (Φ := Φ') α β h) (η.app N₁) (η.app N₂) (η.app N₃)
      (η.naturality α) (η.naturality β)
  refine
    { bijectiveUpTo_quotient := fun h ↦ (ladder h).four_lemma
      isClosedClass := ⟨fun N hN n ↦ ?_, fun _ _ _ _ _ h ↦ (ladder h).five_lemma⟩ }
  have := H.subsingleton_of_subsingleton (IsExactFunctor.zero (Φ := Φ) N hN) F n
  have := H.subsingleton_of_subsingleton (IsExactFunctor.zero (Φ := Φ') N hN) F' n
  exact ⟨injective_of_subsingleton _, surjective_to_subsingleton _⟩

variable {f}

instance : IsIso (cech.proj p 0 0) := by
  have (a : D) : IsIso ((cech.proj p 0 0).app a) := by
    refine (isIso_iff_bijective _).2 ⟨fun s t h ↦ ?_, fun x ↦ ⟨⟨fun _ ↦ x, fun _ _ ↦ rfl⟩, rfl⟩⟩
    refine Subtype.ext (funext fun i ↦ ?_)
    rw [Subsingleton.elim i 0]
    exact h
  exact NatIso.isIso_of_isIso_app _

/-- Čech descent: `r` conditions on `E` and `r - 1` on all its fibre powers give `r` on the image
of `p`. -/
theorem cech_descent_step (h4 : StepwiseFourLemma f) {r : ℕ}
    (hE : BijectiveUpTo (f (freeAb.obj E)) r)
    (hcech : ∀ m : ℕ, BijectiveUpTo (f (freeAb.obj (cech p m))) (r - 1)) :
    BijectiveUpTo (f (freeAb.obj (Subfunctor.range p).toFunctor)) r := by
  sorry -- `R = {(y, e) | p e = y}`: tuples with `m+1` witnesses are `cech p m`; four lemma on
  -- `shortExact_boundaryFromCoker`, by induction on the number of conditions, then at `m = 0`

lemma Devissage.allBijective_freeAb_range_of_cech (h : Devissage f)
    (hcech : ∀ m : ℕ, AllBijective (f (freeAb.obj (cech p m)))) :
    AllBijective (f (freeAb.obj (Subfunctor.range p).toFunctor)) := by
  have hE : AllBijective (f (freeAb.obj E)) :=
    (h.isClosedClass.iff_of_isIso (freeAb.map (cech.proj p 0 0))).1 (hcech 0)
  rw [allBijective_iff_forall_bijectiveUpTo]
  exact fun r ↦ cech_descent_step p h.toStepwiseFourLemma
    (allBijective_iff_forall_bijectiveUpTo.1 hE r)
    fun m ↦ allBijective_iff_forall_bijectiveUpTo.1 (hcech m) (r - 1)

/-- `p` is a cover for `F`: the image of `p` has the cohomology of `Y`. -/
def IsCover (F : AbFunctor D) : Prop := IsCohomEquiv F (freeAb.map (Subfunctor.range p).ι)

lemma IsPointwiseSurjective.isCover {p : E ⟶ Y} {F : AbFunctor D}
    (hp : IsPointwiseSurjective p) : IsCover p F := by
  have (a : D) : IsIso ((Subfunctor.range p).ι.app a) :=
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun y ↦ ⟨⟨y, hp a y⟩, rfl⟩⟩
  have : IsIso (Subfunctor.range p).ι := NatIso.isIso_of_isIso_app _
  exact IsCohomEquiv.of_isIso _

end CechDescent

/-! ## Pointwise bijections and pull-back squares -/

section Squares

variable {C : Type 1} [Category.{0, 1} C] {Y E W V : C ⥤ Type 1} {p : E ⟶ Y} {u : W ⟶ Y}
  {q : V ⟶ W} {v : V ⟶ E}

lemma IsCohomEquiv.of_bijective {F : AbFunctor C}
    (h : AllBijective fun A : C ↦ fun x ↦ p.app A x) : IsCohomEquiv F (freeAb.map p) := by
  have (A : C) : IsIso (p.app A) := (isIso_iff_bijective _).2 (h A)
  have : IsIso p := NatIso.isIso_of_isIso_app p
  exact IsCohomEquiv.of_isIso _

/-- `V` with `v, q` is the fibre product of `p` and `u`, checked on points. -/
def IsPointPullback (v : V ⟶ E) (q : V ⟶ W) (p : E ⟶ Y) (u : W ⟶ Y) : Prop :=
  (∀ (A : C) (z : V.obj A), p.app A (v.app A z) = u.app A (q.app A z)) ∧
  ∀ (A : C) (w : W.obj A) (x : E.obj A),
    p.app A x = u.app A w → ∃! z : V.obj A, q.app A z = w ∧ v.app A z = x

lemma isPullback_iff :
    IsPointPullback v q p u ↔
      (∀ (B : C) (z : V.obj B), p.app B (v.app B z) = u.app B (q.app B z)) ∧
      ∀ (B : C) (w : W.obj B) (x : E.obj B),
        p.app B x = u.app B w → ∃! z : V.obj B, q.app B z = w ∧ v.app B z = x := Iff.rfl

lemma isPullback_fibreProd : IsPointPullback (fibreProd.snd u p) (fibreProd.fst u p) p u :=
  ⟨fun _ z ↦ z.2.symm, fun _ w x h ↦
    ⟨⟨(w, x), h.symm⟩, ⟨rfl, rfl⟩, fun _ hz ↦ Subtype.ext (Prod.ext hz.1 hz.2)⟩⟩

/-- Dropping the first coordinate. -/
def cech.tail (p : E ⟶ Y) (m : ℕ) : cech p (m + 1) ⟶ cech p m where
  app _ := ↾fun t ↦ ⟨fun j ↦ t.1 j.succ, fun a b ↦ t.2 a.succ b.succ⟩

/-- An `(m+2)`-tuple is its head together with its tail. -/
lemma isPullback_cech {m : ℕ} :
    IsPointPullback (cech.proj p (m + 1) 0) (cech.tail p m) p (cech.proj p m 0 ≫ p) := by
  refine ⟨fun A t ↦ t.2 0 (Fin.succ 0), fun A a x (h : p.app A x = p.app A (a.1 0)) ↦ ?_⟩
  have hb : ∀ i j : Fin (m + 2), p.app A (Fin.cons (α := fun _ ↦ E.obj A) x a.1 i) =
      p.app A (Fin.cons (α := fun _ ↦ E.obj A) x a.1 j) := by
    have : ∀ i : Fin (m + 2), p.app A (Fin.cons (α := fun _ ↦ E.obj A) x a.1 i) = p.app A x := by
      intro i
      cases i using Fin.cases with
      | zero => simp
      | succ k => simpa using (a.2 k 0).trans h.symm
    exact fun i j ↦ (this i).trans (this j).symm
  refine ⟨⟨_, hb⟩, ⟨Subtype.ext (funext fun j ↦ by simp [cech.tail]), by simp [cech.proj]⟩, ?_⟩
  rintro z ⟨rfl, rfl⟩
  exact Subtype.ext (Fin.cons_self_tail z.1).symm

/-- A map `p → p'` of arrows acts on fibre powers. -/
def cechFunctor (m : ℕ) : Arrow (C ⥤ Type 1) ⥤ C ⥤ Type 1 where
  obj p := cech p.hom m
  map {p p'} s :=
    { app := fun A ↦ ↾fun t ↦ ⟨fun i ↦ s.left.app A (t.1 i), fun a b ↦ by
        have h (i) : p'.hom.app A (s.left.app A (t.1 i)) = s.right.app A (p.hom.app A (t.1 i)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app s.w A) (t.1 i)
        rw [h, h, t.2 a b]⟩
      naturality := fun A B g ↦ by
        ext t
        exact Subtype.ext (funext fun i ↦ NatTrans.naturality_apply s.left g (t.1 i)) }
  map_id _ := rfl
  map_comp _ _ := rfl

end Squares

/-! ## Bijective comparisons -/

section BijectiveComparisons

variable {C C' C'' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C'] [Category.{0, 1} C'']
  {F G N : AbFunctor C} {F' G' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {Y E : C ⥤ Type 1}
  {Y' E' : C' ⥤ Type 1} {r : ℕ} (c : Comparison F F') {A : C} {B : C'}

/-- Bijective in all degrees along `α`. -/
def Comparison.IsBijective {N : AbFunctor C} {N' : AbFunctor C'} (α : N' ⟶ c.functor ⋙ N) : Prop :=
  ∀ n : ℕ, Bijective (c.pull α n)

lemma isCohomEquiv_iff_isBijective {α : N ⟶ G} :
    IsCohomEquiv F α ↔ (Comparison.id F).IsBijective α :=
  forall_congr' fun n ↦ by rw [Comparison.id_pull]

alias ⟨IsCohomEquiv.bij, Comparison.IsBijective.eqv⟩ := isCohomEquiv_iff_isBijective

lemma H.push_bijective_of_isIso {γ : F ⟶ G} (hγ : IsIso γ) (n : ℕ) :
    Bijective (H.push N γ n) :=
  bijective_iff_has_inverse.2 ⟨H.push N (inv γ) n,
    fun x ↦ by rw [← H.push_comp, IsIso.hom_inv_id, H.push_id],
    fun x ↦ by rw [← H.push_comp, IsIso.inv_hom_id, H.push_id]⟩

lemma pointMap_comp (y : E.obj A) (p : E ⟶ Y) : pointMap y ≫ p = pointMap (p.app A y) := by
  ext D f
  exact NatTrans.naturality_apply p f.down y

/-- For `ψ` fully faithful, `c` represents `d ↦ Hom(ψ c, ψ d)`, universal point `𝟙`. -/
lemma pointMap_id_bijective_of_fullyFaithful {C C' : Type 1} [Category.{0, 1} C]
    [Category.{0, 1} C'] (ψ : C ⥤ C') [ψ.Full] [ψ.Faithful] (c : C) :
    AllBijective fun d : C ↦ fun x ↦
      (pointMap (Y := ψ ⋙ reprBy (ψ.obj c)) (A := c) (ULift.up (𝟙 (ψ.obj c)))).app d x := by
  intro d
  have e (x : (reprBy c).obj d) :
      (pointMap (Y := ψ ⋙ reprBy (ψ.obj c)) (A := c) (ULift.up (𝟙 (ψ.obj c)))).app d x =
        ULift.up (ψ.map x.down) := by
    change ULift.up (𝟙 (ψ.obj c) ≫ ψ.map x.down) = _
    rw [Category.id_comp]
  refine ⟨fun x y h ↦ ?_, fun w ↦ ⟨ULift.up (ψ.preimage w.down), ?_⟩⟩
  · rw [e, e] at h
    exact ULift.down_injective (ψ.map_injective (congrArg ULift.down h))
  · refine (e _).trans (ULift.down_injective ?_)
    exact ψ.map_preimage w.down

/-- `Y` represented by `B` with universal point `z`: maps `ℤ[Y] → F` are values at `z`, and there
is no higher cohomology. -/
lemma projective_and_eval_bijective (F : AbFunctor C) {B : C} (z : Y.obj B)
    (hz : AllBijective fun A : C ↦ fun x ↦ (pointMap z).app A x) :
    (∀ (G : AbFunctor C) (n : ℕ), Subsingleton (H (freeAb.obj Y) G (n + 1))) ∧
      Bijective fun s : freeAb.obj Y ⟶ F ↦ s.app B (FreeAbelianGroup.of z) := by
  sorry -- transport `H.subsingleton_repr` and `homReprEquiv` along the iso `h_B ≅ Y`

/-- `x ∈ F(A) ↦` the section `y ↦ β(F(u y) x)` on `Y'`. -/
def Comparison.homOfValue (u : Y' ⟶ c.functor ⋙ reprBy A) :
    F.obj A →+ (freeAb.obj Y' ⟶ F') :=
  AddMonoidHom.mk'
    (fun x ↦ freeAbMap u ≫ c.functor.whiskerLeft ((homReprEquiv A F).symm x) ≫ c.coeffHom)
    fun x y ↦ by
      sorry -- both sides agree on points

namespace Comparison

variable {c} {c' : Comparison F' F''} {α : N' ⟶ c.functor ⋙ N} {α' : N'' ⟶ c'.functor ⋙ N'}
  (u : Y' ⟶ c.functor ⋙ reprBy A)

lemma IsBijective.trans_iff (h' : c'.IsBijective α') {γ : N'' ⟶ c'.functor ⋙ c.functor ⋙ N}
    (hγ : α' ≫ c'.functor.whiskerLeft α = γ) :
    (c.trans c').IsBijective γ ↔ c.IsBijective α := by
  refine forall_congr' fun n ↦ ?_
  have e : ⇑((c.trans c').pull γ n) = c'.pull α' n ∘ c.pull α n := by
    funext x
    rw [← hγ]
    exact (c.pull_trans c' α α' x).symm
  rw [e]
  exact Bijective.of_comp_iff' (h' n) _

lemma IsBijective.trans (h : c.IsBijective α) (h' : c'.IsBijective α')
    {γ : N'' ⟶ c'.functor ⋙ c.functor ⋙ N} (hγ : α' ≫ c'.functor.whiskerLeft α = γ) :
    (c.trans c').IsBijective γ :=
  (IsBijective.trans_iff h' hγ).2 h

lemma isBijective_iff_of_coeff_iso {β : c.functor ⋙ G ⟶ G'} (γ : F ⟶ G) (γ' : F' ⟶ G')
    [IsIso γ] [IsIso γ'] (w : c.functor.whiskerLeft γ ≫ β = c.coeffHom ≫ γ') :
    c.IsBijective α ↔ (Comparison.of c.functor β).IsBijective α :=
  forall_congr' fun n ↦ Comparison.bijective_iff_of_comm_sq (g := H.push N γ n)
    (g' := H.push N' γ' n) (fun x ↦ c.pull_push β γ γ' w α x)
    (H.push_bijective_of_isIso inferInstance n) (H.push_bijective_of_isIso inferInstance n)

lemma homOfValue_app (x : F.obj A) (B : C') (y : Y'.obj B) :
    (c.homOfValue u x).app B (FreeAbelianGroup.of y) =
      c.coeffHom.app B (F.map (u.app B y).down x) := by
  sorry -- unfold `homReprEquiv.symm` on a point

/-- Representable target: bijective iff `homOfValue` is and `Y'` has no higher cohomology. -/
lemma isBijective_reprBy_iff :
    c.IsBijective (freeAbMap u) ↔
      Bijective (c.homOfValue u) ∧ ∀ n : ℕ, Subsingleton (H (freeAb.obj Y') F' (n + 1)) := by
  sorry -- degree `0` is Yoneda (`H.homEquiv₀`); in degrees `> 0` the source vanishes

lemma isBijective_of_repr (z : Y'.obj B)
    (hz : AllBijective fun D : C' ↦ fun x ↦ (pointMap z).app D x)
    (h : Bijective fun x : F.obj A ↦ c.coeffHom.app B (F.map (u.app B z).down x)) :
    c.IsBijective (freeAbMap u) := by
  obtain ⟨hvan, heval⟩ := projective_and_eval_bijective F' z hz
  refine (isBijective_reprBy_iff u).2 ⟨?_, hvan F'⟩
  refine (Bijective.of_comp_iff' heval _).1 ?_
  have e : (fun s : freeAb.obj Y' ⟶ F' ↦ s.app B (FreeAbelianGroup.of z)) ∘ c.homOfValue u =
      fun x ↦ c.coeffHom.app B (F.map (u.app B z).down x) :=
    funext fun x ↦ homOfValue_app u x B z
  rw [e]
  exact h

end Comparison

end BijectiveComparisons

section ComparisonDescent

variable {C C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C'] {F : AbFunctor C}
  {F' : AbFunctor C'} {Y E : C ⥤ Type 1} {Y' E' : C' ⥤ Type 1} {r : ℕ} {c : Comparison F F'}
  {u : Y' ⟶ c.functor ⋙ Y} {v : E' ⟶ c.functor ⋙ E} {p : E ⟶ Y} {p' : E' ⟶ Y'}

namespace Comparison

lemma IsBijective.precomp_of_bijective (h : c.IsBijective (freeAbMap u))
    {v : E' ⟶ c.functor ⋙ Y} (p' : E' ⟶ Y') (w : p' ≫ u = v)
    (hp' : AllBijective fun B : C' ↦ fun x ↦ p'.app B x) :
    c.IsBijective (freeAbMap v) := by
  subst w
  intro n
  have e : ⇑(c.pull (freeAbMap (p' ≫ u)) n) =
      H.map F' (freeAb.map p') n ∘ c.pull (freeAbMap u) n := by
    funext x
    change H.map F' (freeAbMap (p' ≫ u)) n _ = H.map F' (freeAb.map p') n
      (H.map F' (freeAbMap u) n _)
    rw [← H.map_comp]
    congr 2
    exact freeAb.hom_ext fun _ _ ↦ rfl
  rw [e]
  exact ((IsCohomEquiv.of_bijective hp') n).comp (h n)

/-- Descent along covers: `v` bijective and the fibre powers bijective up to `r - 1` give `u` up to
`r`. -/
lemma bijectiveUpTo_of_cech_pred (w : p' ≫ u = v ≫ c.functor.whiskerLeft p)
    (hp : IsCover p F) (hp' : IsCover p' F') (hv : c.IsBijective (freeAbMap v))
    (hcech : ∀ m : ℕ, BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap (Y := cech p m)
      (Y' := cech p' m) ((cechFunctor m).map (Arrow.homMk (u := v) (v := u) w.symm :
        Arrow.mk p' ⟶ (Arrow.mk (c.functor.whiskerLeft p))))) n) (r - 1)) :
    BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap u) n) r := by
  sorry -- `cech_descent_step` on the category of arrows with `Comparison.devissage`, then `hp`, `hp'`

/-- It is enough to test the fibres over the points of `E`. -/
lemma isBijective_of_fibres (t : E ⟶ Y)
    (hpb : IsPointPullback v p' (c.functor.whiskerLeft t) u)
    (hfib : ∀ (A : C) (x : E.obj A), c.IsBijective
      (freeAbMap (fibreProd.snd u (c.functor.whiskerLeft (pointMap (t.app A x)))))) :
    c.IsBijective (freeAbMap v) := by
  sorry -- induction on the number of conditions, all base changes at once: cover `E` by
  -- `⊔ h_A` over its points (`H.sigma_bijective`) and apply `bijectiveUpTo_of_cech_pred`

variable (c u) in
/-- `(x, s)` over `B` represents the fibre of `u` over `y`, with equal coefficients. -/
structure IsUnivPoint {A : C} (y : Y.obj A) {B : C'} (x : Y'.obj B) (s : A ⟶ c.functor.obj B) :
    Prop where
  apply_eq_map : u.app B x = Y.map s y
  existsUnique_hom (D : C') (z : Y'.obj D) (f : A ⟶ c.functor.obj D) (hz : u.app D z = Y.map f y) :
    ∃! g : B ⟶ D, Y'.map g x = z ∧ s ≫ c.functor.map g = f
  coeff_bijective : Bijective fun a : F.obj A ↦ c.coeffHom.app B (F.map s a)

variable (c u) in
def HasUniversalPoints : Prop :=
  ∀ (A : C) (y : Y.obj A), ∃ (B : C') (x : Y'.obj B) (s : A ⟶ c.functor.obj B),
    c.IsUnivPoint u y x s

lemma HasUniversalPoints.isBijective_of_isPullback (h : c.HasUniversalPoints u) (p' : E' ⟶ Y')
    (t : E ⟶ Y) (hpb : IsPointPullback v p' (c.functor.whiskerLeft t) u) :
    c.IsBijective (freeAbMap v) := by
  refine isBijective_of_fibres t hpb fun A y ↦ ?_
  obtain ⟨B, x, s, hu⟩ := h A (t.app A y)
  have hz : u.app B x = (pointMap (t.app A y)).app (c.functor.obj B) ⟨s⟩ := hu.apply_eq_map
  refine isBijective_of_repr _ ⟨(x, ⟨s⟩), hz⟩ (fun D ↦ ?_) hu.coeff_bijective
  refine (bijective_iff_existsUnique _).2 fun ⟨⟨z, ⟨f⟩⟩, hzf⟩ ↦ ?_
  obtain ⟨g, ⟨hg₁, hg₂⟩, huniq⟩ := hu.existsUnique_hom D z f hzf
  refine ⟨⟨g⟩, Subtype.ext (Prod.ext hg₁ (ULift.down_injective hg₂)), fun g' hg' ↦ ?_⟩
  exact ULift.down_injective (huniq g'.down
    ⟨congrArg (fun q ↦ q.1.1) hg', congrArg (fun q ↦ q.1.2.down) hg'⟩)

lemma HasUniversalPoints.isBijective (h : c.HasUniversalPoints u) :
    c.IsBijective (freeAbMap u) := by
  refine h.isBijective_of_isPullback (𝟙 Y') (𝟙 Y) ⟨fun _ _ ↦ rfl, fun A w x hx ↦ ?_⟩
  exact ⟨w, ⟨rfl, hx.symm⟩, fun _ hz ↦ hz.1⟩

lemma HasUniversalPoints.isBijective_subfunctor (h : c.HasUniversalPoints u) (U : Subfunctor Y) :
    c.IsBijective (freeAbMap (Y := U.toFunctor) ((U.whisker c.functor).fromPreimage u)) := by
  refine h.isBijective_of_isPullback (Subfunctor.ι _) U.ι ⟨fun _ _ ↦ rfl, fun A w x hx ↦ ?_⟩
  have hw : w ∈ ((U.whisker c.functor).preimage u).obj A := by
    change u.app A w ∈ U.obj (c.functor.obj A)
    rw [← show x.1 = u.app A w from hx]
    exact x.2
  exact ⟨⟨w, hw⟩, ⟨rfl, Subtype.ext (Eq.symm hx)⟩, fun _ hz ↦ Subtype.ext hz.1⟩

lemma HasUniversalPoints.isCohomEquiv_incl_iff (h : c.HasUniversalPoints u) (U : Subfunctor Y)
    {S : Subfunctor Y'} (hS : S = (U.whisker c.functor).preimage u) :
    IsCohomEquiv F (freeAb.map U.ι) ↔ IsCohomEquiv F' (freeAb.map S.ι) := by
  subst hS
  have hcomm : freeAb.map ((U.whisker c.functor).preimage u).ι ≫ freeAbMap u =
      freeAbMap ((U.whisker c.functor).fromPreimage u) ≫
        c.functor.whiskerLeft (freeAb.map U.ι) :=
    freeAb.hom_ext fun _ _ ↦ rfl
  exact forall_congr' fun n ↦ Comparison.bijective_iff_of_comm_sq
    (fun x ↦ c.map_pull_eq_pull_map hcomm n x) (h.isBijective n) (h.isBijective_subfunctor U n)

/-- An adjunction `φ ⊣ U` identifies the two cohomologies. -/
lemma isBijective_of_adj {φ : C' ⥤ C} {U : C ⥤ C'} (a : φ ⊣ U) {Y' : C' ⥤ Type 1}
    {F : AbFunctor C} :
    (Comparison.of (F := φ ⋙ F) U (Functor.whiskerRight a.counit F)).IsBijective
      (freeAbMap (𝟙 (U ⋙ Y'))) := by
  refine HasUniversalPoints.isBijective fun A y ↦
    ⟨φ.obj A, Y'.map (a.unit.app A) y, a.unit.app A, rfl, fun D z f hz ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := (a.homEquiv A D).surjective f
    rw [a.homEquiv_unit] at hg
    refine ⟨g, ⟨?_, hg⟩, fun g' hg' ↦ (a.homEquiv A D).injective ?_⟩
    · have : Y'.map g (Y'.map (a.unit.app A) y) = Y'.map f y := by
        rw [← hg, Functor.map_comp_apply]
        sorry -- naturality of `Y'` along `g` against the unit
      exact this.trans hz.symm
    · rw [a.homEquiv_unit, a.homEquiv_unit, hg]
      exact hg'.2
  · have tri (x : F.obj (φ.obj A)) :
        F.map (a.counit.app (φ.obj A)) (F.map (φ.map (a.unit.app A)) x) = x := by
      rw [← Functor.map_comp_apply, a.left_triangle_components, Functor.map_id_apply]
    exact bijective_iff_has_inverse.2 ⟨fun x ↦ x, tri, tri⟩

lemma bijectiveUpTo_congr (w : p' ≫ u = v ≫ c.functor.whiskerLeft p)
    (hp : IsCohomEquiv F (freeAb.map p)) (hp' : IsCohomEquiv F' (freeAb.map p')) :
    BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap u) n) r ↔
      BijectiveUpTo (fun n : ℕ ↦ c.pull (freeAbMap v) n) r := by
  have hcomm : freeAb.map p' ≫ freeAbMap u = freeAbMap v ≫ c.functor.whiskerLeft (freeAb.map p) := by
    refine freeAb.hom_ext fun A x ↦ ?_
    exact congrArg FreeAbelianGroup.of (ConcreteCategory.congr_hom (NatTrans.congr_app w A) x)
  exact BijectiveUpTo.congr hp hp' fun n x ↦ c.map_pull_eq_pull_map hcomm n x

lemma isBijective_congr (w : p' ≫ u = v ≫ c.functor.whiskerLeft p)
    (hp : IsCohomEquiv F (freeAb.map p)) (hp' : IsCohomEquiv F' (freeAb.map p')) :
    c.IsBijective (freeAbMap u) ↔ c.IsBijective (freeAbMap v) :=
  allBijective_iff_forall_bijectiveUpTo.trans
    ((forall_congr' fun _ ↦ bijectiveUpTo_congr w hp hp').trans
      allBijective_iff_forall_bijectiveUpTo.symm)

end Comparison

end ComparisonDescent

end New.Variety

end
