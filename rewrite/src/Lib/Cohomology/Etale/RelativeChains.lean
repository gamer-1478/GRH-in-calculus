import Lib.Cohomology.Etale.DenseSubfunctors
import Lib.Cohomology.Hodge.CupProduct

/-!
# Relative chains: functions vanishing on a subfunctor

Model. `ℤ[V]/ℤ[U]` is the free group on the points of `V` outside `U`, so an additive map out of its
value at `A` is a function on `V(A)` vanishing on `U(A)` (`relFreeAb.lift`). Every short exact
sequence between such groups is split at each object by extending functions by zero. Transfer is a
finite sum over sheets; gluing over a finite cover is the Mayer–Vietoris chase.
-/

noncomputable section

namespace New.Variety

open CategoryTheory Function MonoidalCategory

variable {C : Type 1} [Category.{0, 1} C]
  {V V' V'' : C ⥤ Type 1} {F M N : AbFunctor C} {U : Subfunctor V} {U' : Subfunctor V'}
  {U'' : Subfunctor V''} {α : M ⟶ N}

/-! ## Functions vanishing on `U` -/

lemma freeAb_map_injective {X Y : Type*} (f : X → Y) (hf : Injective f) :
    Injective (FreeAbelianGroup.map f) := by
  classical
  intro s t h
  let r : FreeAbelianGroup Y →+ FreeAbelianGroup X :=
    FreeAbelianGroup.lift fun y ↦
      if hy : ∃ x, f x = y then FreeAbelianGroup.of hy.choose else 0
  have hr : r.comp (FreeAbelianGroup.map f) = AddMonoidHom.id _ := by
    refine FreeAbelianGroup.lift_ext _ _ fun x ↦ ?_
    have hx : ∃ x', f x' = f x := ⟨x, rfl⟩
    simp only [AddMonoidHom.comp_apply, FreeAbelianGroup.map_of_apply, r,
      FreeAbelianGroup.lift_apply_of, dif_pos hx, AddMonoidHom.id_apply]
    rw [hf hx.choose_spec]
  have := congrArg r h
  rwa [show r (FreeAbelianGroup.map f s) = s from DFunLike.congr_fun hr s,
    show r (FreeAbelianGroup.map f t) = t from DFunLike.congr_fun hr t] at this

/-- `0 → ℤ[U] → ℤ[V] → ℤ[V]/ℤ[U] → 0` is exact at every object. -/
lemma relFreeAb.shortExact (U : Subfunctor V) :
    IsShortExact (freeAb.map U.ι) (relFreeAb.π U) :=
  abCoker.shortExact _ fun _ ↦ freeAb_map_injective _ Subtype.val_injective

/-- `ℤ[U] → ℤ[V]` is an equivalence for `F` iff all `Hⁿ(V, U)` vanish. -/
lemma relFreeAb.isCohomEquiv_iff_subsingleton_rel (U : Subfunctor V) :
    IsCohomEquiv F (freeAb.map U.ι) ↔ ∀ n : ℕ, Subsingleton (H (relFreeAb U) F n) :=
  isCohomEquiv_iff_subsingleton (relFreeAb.shortExact U) F

lemma relFreeAb.mk_eq_zero {A : C} {x : V.obj A} (hx : x ∈ U.obj A) : relFreeAb.mk U x = 0 :=
  ((relFreeAb.shortExact U).exact A _).2 ⟨FreeAbelianGroup.of ⟨x, hx⟩, rfl⟩

/-- A function on `V(A)` vanishing on `U(A)`, extended additively to `ℤ[V(A)]/ℤ[U(A)]`. -/
def relFreeAb.lift {G : Type*} [AddCommGroup G] {A : C} (g : V.obj A → G)
    (hg : ∀ x ∈ U.obj A, g x = 0) : (relFreeAb U).obj A →+ G :=
  QuotientAddGroup.lift ((freeAb.map U.ι).app A).hom.range (FreeAbelianGroup.lift g) (by
    rintro _ ⟨s, rfl⟩
    have : (FreeAbelianGroup.lift g).comp ((freeAb.map U.ι).app A).hom = 0 :=
      FreeAbelianGroup.lift_ext _ _ fun y ↦
        (FreeAbelianGroup.lift_apply_of g y.1).trans (hg _ y.2)
    exact DFunLike.congr_fun this s)

@[simp]
lemma relFreeAb.lift_mk {G : Type*} [AddCommGroup G] {A : C} (g : V.obj A → G)
    (hg : ∀ x ∈ U.obj A, g x = 0) (x : V.obj A) :
    relFreeAb.lift g hg (relFreeAb.mk U x) = g x :=
  FreeAbelianGroup.lift_apply_of g x

/-- Induction on relative chains: generators, sums and negatives. -/
lemma relFreeAb.mem_of_mk_mem {A : C} (S : AddSubgroup ((relFreeAb U).obj A))
    (h_gen : ∀ y : V.obj A, relFreeAb.mk U y ∈ S) :
    ∀ s : (relFreeAb U).obj A, s ∈ S := by
  intro s
  obtain ⟨t, rfl⟩ := (relFreeAb.shortExact U).surj A s
  induction t using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact S.zero_mem
  | of y => exact h_gen y
  | neg y _ => rw [map_neg]; exact S.neg_mem (h_gen y)
  | add s t hs ht => rw [map_add]; exact S.add_mem hs ht

/-- Two additive maps out of relative chains agree if they agree on points. -/
lemma relFreeAb.addHom_ext {G : Type*} [AddCommGroup G] {A : C}
    {f g : (relFreeAb U).obj A →+ G}
    (h : ∀ x : V.obj A, f (relFreeAb.mk U x) = g (relFreeAb.mk U x)) (s : (relFreeAb U).obj A) :
    f s = g s :=
  relFreeAb.mem_of_mk_mem (AddMonoidHom.eqLocus f g) h s

/-- The free abelian groups `ℤ[V(A)]` are flat. -/
instance : HasFlatValues (freeAb.obj V) :=
  ⟨fun A ↦ inferInstanceAs (Module.Flat ℤ (FreeAbelianGroup (V.obj A)))⟩

/-- Extending by zero splits `ℤ[V(A)] → ℤ[V(A)]/ℤ[U(A)]`, so the quotient is flat. -/
instance : HasFlatValues (relFreeAb U) := by
  refine ⟨fun A ↦ ?_⟩
  classical
  let g : V.obj A → FreeAbelianGroup (V.obj A) :=
    fun x ↦ if x ∈ U.obj A then 0 else FreeAbelianGroup.of x
  let s := relFreeAb.lift (U := U) g fun x hx ↦ if_pos hx
  have hs : ((relFreeAb.π U).app A).hom.comp s = AddMonoidHom.id _ := by
    refine DFunLike.ext _ _ fun t ↦ relFreeAb.addHom_ext (fun x ↦ ?_) t
    change (relFreeAb.π U).app A (s (relFreeAb.mk U x)) = relFreeAb.mk U x
    rw [show s (relFreeAb.mk U x) = g x from relFreeAb.lift_mk _ _ x]
    by_cases hx : x ∈ U.obj A
    · simp only [g, if_pos hx, map_zero, relFreeAb.mk_eq_zero hx]
    · simp only [g, if_neg hx]
  have : Module.Flat ℤ (FreeAbelianGroup (V.obj A)) := inferInstance
  exact Module.Flat.of_retract (M := FreeAbelianGroup (V.obj A)) s.toIntLinearMap
    ((relFreeAb.π U).app A).hom.toIntLinearMap
    (LinearMap.ext fun t ↦ DFunLike.congr_fun hs t)

/-- `[(x, y)] ↦ [x] ⊗ [y]`. -/
def freeAb.prod (X Y : C ⥤ Type 1) :
    freeAb.obj (X ⊗ Y) ⟶ (abTensor.obj (freeAb.obj X)).obj (freeAb.obj Y) :=
  freeAb.desc (fun _ x ↦ FreeAbelianGroup.of x.1 ⊗ₜ[ℤ] FreeAbelianGroup.of x.2)
    fun _ _ _ _ ↦ rfl

instance : IsIso (freeAb.prod V V') := by
  have h : AllBijective fun A : C ↦ fun t ↦ (freeAb.prod V V').app A t := by
    intro A
    let f : FreeAbelianGroup (V.obj A × V'.obj A) →+
        FreeAbelianGroup (V.obj A) ⊗[ℤ] FreeAbelianGroup (V'.obj A) :=
      FreeAbelianGroup.lift fun x ↦ FreeAbelianGroup.of x.1 ⊗ₜ[ℤ] FreeAbelianGroup.of x.2
    -- the inverse: the bilinear extension of `(x, y) ↦ [(x, y)]`
    let b : FreeAbelianGroup (V.obj A) →+
        FreeAbelianGroup (V'.obj A) →+ FreeAbelianGroup (V.obj A × V'.obj A) :=
      FreeAbelianGroup.lift fun x ↦ FreeAbelianGroup.lift fun y ↦ FreeAbelianGroup.of (x, y)
    let g := TensorProduct.liftAddHom b fun r m n ↦ by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]
    have h1 : g.comp f = AddMonoidHom.id _ := by
      refine FreeAbelianGroup.lift_ext _ _ fun x ↦ ?_
      simp [f, g, b]
    have h2 : f.comp g = AddMonoidHom.id _ := by
      have hb (x : V.obj A) (y : V'.obj A) :
          f (b (FreeAbelianGroup.of x) (FreeAbelianGroup.of y)) =
            FreeAbelianGroup.of x ⊗ₜ[ℤ] FreeAbelianGroup.of y := by
        simp [f, b]
      have hb' : b.compr₂ f = AddMonoidHom.mk'
          (fun s : FreeAbelianGroup (V.obj A) ↦ AddMonoidHom.mk'
            (fun t : FreeAbelianGroup (V'.obj A) ↦ s ⊗ₜ[ℤ] t)
            fun _ _ ↦ TensorProduct.tmul_add ..)
          (fun _ _ ↦ AddMonoidHom.ext fun _ ↦ TensorProduct.add_tmul ..) :=
        FreeAbelianGroup.lift_ext _ _ fun x ↦ FreeAbelianGroup.lift_ext _ _ fun y ↦ hb x y
      refine DFunLike.ext _ _ fun t ↦ ?_
      induction t using TensorProduct.induction_on with
      | zero => rw [map_zero, map_zero]
      | tmul s t => exact DFunLike.congr_fun (DFunLike.congr_fun hb' s) t
      | add s t hs ht => rw [map_add, map_add, hs, ht]
    exact bijective_iff_has_inverse.2
      ⟨g, fun t ↦ DFunLike.congr_fun h1 t, fun t ↦ DFunLike.congr_fun h2 t⟩
  exact (isoOfAppBijective _ h).isIso_hom

/-- If `φ` is constant modulo `S` on the fibres of `u` and lands in `S` over `U`, it maps the kernel
of `ℤ[V'] → ℤ[V]/ℤ[U]` into `S`. -/
lemma relFreeAb.mem_of_map_eq_zero (u : V' ⟶ V) (φ : freeAb.obj V' ⟶ N) {A : C}
    (S : AddSubgroup (N.obj A))
    (h_fib : ∀ x y : V'.obj A, u.app A x = u.app A y →
      φ.app A (FreeAbelianGroup.of x) - φ.app A (FreeAbelianGroup.of y) ∈ S)
    (h_over : ∀ x : V'.obj A, u.app A x ∈ U.obj A → φ.app A (FreeAbelianGroup.of x) ∈ S)
    (t : (freeAb.obj V').obj A) (ht : (freeAb.map u ≫ relFreeAb.π U).app A t = 0) :
    φ.app A t ∈ S := by
  classical
  let q := QuotientAddGroup.mk' S
  -- the function on `V(A)` that `φ` induces modulo `S`, extended by zero off the image of `u`
  let g : V.obj A → N.obj A ⧸ S := fun v ↦
    if h : ∃ x, u.app A x = v then q (φ.app A (FreeAbelianGroup.of h.choose)) else 0
  have hg : ∀ v ∈ U.obj A, g v = 0 := by
    intro v hv
    by_cases h : ∃ x, u.app A x = v
    · simp only [g, dif_pos h]
      exact (QuotientAddGroup.eq_zero_iff _).2 (h_over _ (h.choose_spec.symm ▸ hv))
    · simp only [g, dif_neg h]
  have hfac : (relFreeAb.lift (U := U) g hg).comp
      ((freeAb.map u ≫ relFreeAb.π U).app A).hom = q.comp (φ.app A).hom := by
    refine FreeAbelianGroup.lift_ext _ _ fun x ↦ ?_
    change relFreeAb.lift g hg (relFreeAb.mk U (u.app A x)) = q (φ.app A (FreeAbelianGroup.of x))
    have h : ∃ x', u.app A x' = u.app A x := ⟨x, rfl⟩
    rw [relFreeAb.lift_mk]
    simp only [g, dif_pos h]
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (h_fib _ _ h.choose_spec)
  refine (QuotientAddGroup.eq_zero_iff _).1 ?_
  calc q (φ.app A t)
      = relFreeAb.lift g hg ((freeAb.map u ≫ relFreeAb.π U).app A t) :=
        (DFunLike.congr_fun hfac t).symm
    _ = 0 := by rw [ht, map_zero]

/-! ## Locally zero rules, local isomorphisms and the transfer -/

/-- The points `0` of the rule of sets underlying `N`. -/
def zeroSection (N : AbFunctor C) : Subfunctor (N ⋙ forget AddCommGrpCat.{1}) where
  obj A := {x | x = (0 : N.obj A)}
  map {A B} f x hx := by
    change N.map f x = 0
    rw [show x = (0 : N.obj A) from hx, map_zero]

/-- The `s ∈ N(A)` such that the maps killing `s` are dense for `F`. -/
def locallyZero (F N : AbFunctor C) (A : C) : AddSubgroup (N.obj A) where
  carrier := {s | IsCohomDense F
    ((zeroSection N).preimage (pointMap (Y := N ⋙ forget AddCommGrpCat.{1}) s))}
  zero_mem' := IsCohomDense.of_top_le fun B f _ ↦ by
    change N.map f.down 0 = 0
    rw [map_zero]
  add_mem' {s t} hs ht := (hs.inf ht).mono fun B f h ↦ by
    change N.map f.down (s + t) = 0
    have h1 : N.map f.down s = 0 := h.1
    have h2 : N.map f.down t = 0 := h.2
    rw [map_add, h1, h2, add_zero]
  neg_mem' {s} hs := hs.mono fun B f h ↦ by
    change N.map f.down (-s) = 0
    have h1 : N.map f.down s = 0 := h
    rw [map_neg, h1, neg_zero]

/-- A locally zero rule has no cohomology. -/
theorem cohomology_eq_zero_of_locallyZero {N : AbFunctor C}
    (h_zero : ∀ (A : C) (s : N.obj A), s ∈ locallyZero F N A) (n : ℕ) (x : H N F n) :
    x = 0 := by
  -- induction on `n` for all rules at once, along `0 → K → ℤ[N]/ℤ[0] → N → 0`
  induction n using Nat.strong_induction_on generalizing N with
  | _ n ih =>
    let Z := zeroSection N
    let π : relFreeAb Z ⟶ N := abCoker.desc
      (freeAb.desc (Y := N ⋙ forget AddCommGrpCat.{1}) (fun _ s ↦ s) fun _ _ _ _ ↦ rfl)
      (freeAb.hom_ext fun _ s ↦ (FreeAbelianGroup.lift_apply_of _ _).trans s.2)
    have hπ (A : C) : Surjective (π.app A) := fun s ↦
      ⟨relFreeAb.mk Z s, FreeAbelianGroup.lift_apply_of _ _⟩
    have hZ : IsCohomDense F Z := fun A s ↦ (h_zero A s).isCohomEquiv
    have hM := (relFreeAb.isCohomEquiv_iff_subsingleton_rel (F := F) Z).1 hZ.isCohomEquiv n
    have hMz (A : C) : ∀ s : (relFreeAb Z).obj A, s ∈ locallyZero F (relFreeAb Z) A :=
      relFreeAb.mem_of_mk_mem _ fun s ↦ (h_zero A s).mono fun B f hf ↦
        relFreeAb.mk_eq_zero (U := Z) hf
    have hKz (A : C) (s : (abKer π).obj A) : s ∈ locallyZero F (abKer π) A :=
      (hMz A s.1).mono fun B f hf ↦ Subtype.ext hf
    let L := LongExactSeq.contravariant (abKer.shortExact π hπ) F
    have hinj : Injective (L.f n) := L.f_injective_of_g_surjective fun m hm y ↦
      ⟨0, (map_zero _).trans (ih m hm hKz y).symm⟩
    exact hinj (hM.elim _ _)

/-- A map with locally zero kernel and cokernel is an equivalence. -/
lemma isCohomEquiv_of_locallyZero
    (h_ker : ∀ (c : C) (s : M.obj c), α.app c s = 0 → s ∈ locallyZero F M c)
    (h_coker : ∀ (c : C) (t : N.obj c),
      (abCoker.π α).app c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α := by
  -- factor `α` through its image
  let I := abKer (abCoker.π α)
  let onto : M ⟶ I :=
    { app := fun A ↦ AddCommGrpCat.ofHom ((α.app A).hom.codRestrict
        ((abCoker.π α).app A).hom.ker fun s ↦ (QuotientAddGroup.eq_zero_iff _).2 ⟨s, rfl⟩)
      naturality := fun _ _ f ↦ AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun s ↦
        Subtype.ext (NatTrans.naturality_apply α f s)) }
  have honto (A : C) : Surjective (onto.app A) := fun y ↦ by
    obtain ⟨s, hs⟩ := (QuotientAddGroup.eq_zero_iff _).1 y.2
    exact ⟨s, Subtype.ext hs⟩
  have hker : ∀ (n : ℕ) (x : H (abKer onto) F n), x = 0 :=
    cohomology_eq_zero_of_locallyZero fun A s ↦
      (h_ker A s.1 (congrArg Subtype.val s.2)).mono fun _ _ hs ↦ Subtype.ext hs
  have e₁ : IsCohomEquiv F onto :=
    isCohomEquiv_quotient_of_acyclic (abKer.shortExact onto honto) hker
  have hcok (n : ℕ) : Subsingleton (H (abCoker α) F n) := by
    have h0 := cohomology_eq_zero_of_locallyZero (F := F) (N := abCoker α) (fun A s ↦ by
      obtain ⟨t, rfl⟩ := abCoker.π_surjective α A s
      exact h_coker A t) n
    exact ⟨fun x y ↦ (h0 x).trans (h0 y).symm⟩
  have e₂ : IsCohomEquiv F (abKer.ι (abCoker.π α)) :=
    (isCohomEquiv_iff_subsingleton
      (abKer.shortExact (abCoker.π α) (abCoker.π_surjective α)) F).2 hcok
  have e : onto ≫ abKer.ι (abCoker.π α) = α := by
    ext A s
    rfl
  rw [← e]
  exact (IsCohomEquiv.comp_iff e₁).2 e₂

lemma LocalIso.isCohomEquiv
    (h :
      (∀ (c : C) (s : M.obj c), α.app c s = 0 → s ∈ locallyZero F M c) ∧
      ∀ (c : C) (t : N.obj c), (abCoker.π α).app c t ∈ locallyZero F (abCoker α) c) :
    IsCohomEquiv F α :=
  isCohomEquiv_of_locallyZero h.1 h.2

/-- The pairs in a fibre of `p` whose tuples `(fᵢ w)` agree up to a permutation. -/
def permutedPairs {ι : Type*} (f : ι → (V' ⟶ V'')) (p : V' ⟶ V) : Subfunctor (cech p 1) where
  obj A := {x | ∃ e : ι ≃ ι, ∀ i : ι, (f i).app A (x.1 1) = (f (e i)).app A (x.1 0)}
  map {A B} g x hx := by
    obtain ⟨e, he⟩ := hx
    refine ⟨e, fun i ↦ ?_⟩
    change (f i).app B (V'.map g (x.1 1)) = (f (e i)).app B (V'.map g (x.1 0))
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, he i]

/-- Transfer along finitely many maps `fᵢ` over `V` which are permuted on fibres. -/
lemma exists_transfer_map {ι : Type*} [Fintype ι] {f : ι → (V' ⟶ V'')} {p : V' ⟶ V}
    {p' : V'' ⟶ V} (h : ∀ i : ι, f i ≫ p' = p) :
    ∃ (Q : AbFunctor C) (m : freeAb.obj V' ⟶ Q) (l : Q ⟶ freeAb.obj V)
      (ν : Q ⟶ freeAb.obj V''),
      m ≫ l = freeAb.map p ∧
      m ≫ ν = ∑ i : ι, freeAb.map (f i) ∧
      ν ≫ freeAb.map p' = Fintype.card ι • l ∧
      ∀ F : AbFunctor C, IsCohomDense F (Subfunctor.range p) →
        IsCohomDense F (permutedPairs f p) → IsCohomEquiv F (N' := Q) l := by
  let P := permutedPairs f p
  -- `Q` identifies the two points of a permuted pair
  let d : freeAb.obj P.toFunctor ⟶ freeAb.obj V' :=
    freeAb.map (P.ι ≫ cech.proj p 1 0) - freeAb.map (P.ι ≫ cech.proj p 1 1)
  have hd (A : C) (x : P.toFunctor.obj A) : d.app A (FreeAbelianGroup.of x) =
      FreeAbelianGroup.of (x.1.1 0) - FreeAbelianGroup.of (x.1.1 1) := rfl
  have hp : d ≫ freeAb.map p = 0 := by
    refine freeAb.hom_ext fun A x ↦ ?_
    change (freeAb.map p).app A (d.app A (FreeAbelianGroup.of x)) = 0
    rw [hd, map_sub, sub_eq_zero]
    exact congrArg FreeAbelianGroup.of (x.1.2 0 1)
  have hsum : d ≫ (∑ i, freeAb.map (f i)) = 0 := by
    refine freeAb.hom_ext fun A x ↦ ?_
    change (∑ i, freeAb.map (f i)).app A (d.app A (FreeAbelianGroup.of x)) = 0
    obtain ⟨e, he⟩ := x.2
    rw [hd, map_sub, sub_eq_zero, sum_app_apply, sum_app_apply]
    exact (Fintype.sum_equiv e _ _ fun i ↦ congrArg FreeAbelianGroup.of (he i)).symm
  let l : abCoker d ⟶ freeAb.obj V := abCoker.desc d (freeAb.map p) hp
  refine ⟨abCoker d, abCoker.π d, l, abCoker.desc d (∑ i, freeAb.map (f i)) hsum, rfl, rfl, ?_,
    fun F hrange hP ↦ isCohomEquiv_of_locallyZero ?_ ?_⟩
  · refine (cancel_epi (abCoker.π d)).1 ?_
    have e₁ : abCoker.π d ≫ abCoker.desc d (∑ i, freeAb.map (f i)) hsum =
        ∑ i, freeAb.map (f i) := rfl
    have e₂ : abCoker.π d ≫ l = freeAb.map p := rfl
    have e₃ (i : ι) : freeAb.map (f i) ≫ freeAb.map p' = freeAb.map p := by
      rw [← Functor.map_comp, h i]
    rw [← Category.assoc, e₁, Preadditive.sum_comp, Preadditive.comp_nsmul, e₂]
    simp only [e₃, Finset.sum_const, Finset.card_univ]
  · -- the kernel of `l` is spanned by differences of points in one fibre; these die on `P`
    have hdiff (c : C) (x y : V'.obj c) (hxy : p.app c x = p.app c y) :
        (abCoker.π d).app c (FreeAbelianGroup.of x) -
          (abCoker.π d).app c (FreeAbelianGroup.of y) ∈ locallyZero F (abCoker d) c := by
      let w : (cech p 1).obj c := ⟨![x, y], fun a b ↦ by
        fin_cases a <;> fin_cases b <;> simp [hxy]⟩
      refine hP.of_preimage_le (pointMap w) fun B g hg ↦ ?_
      change (abCoker d).map g.down ((abCoker.π d).app c (FreeAbelianGroup.of x) -
        (abCoker.π d).app c (FreeAbelianGroup.of y)) = 0
      rw [map_sub, ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← map_sub]
      exact (QuotientAddGroup.eq_zero_iff _).2 ⟨FreeAbelianGroup.of ⟨_, hg⟩, rfl⟩
    intro c s hs
    obtain ⟨t, rfl⟩ := abCoker.π_surjective d c s
    refine relFreeAb.mem_of_map_eq_zero (U := ⊥) p (abCoker.π d) _ (hdiff c)
      (fun x hx ↦ (hx : False).elim) t ?_
    change (relFreeAb.π ⊥).app c ((freeAb.map p).app c t) = 0
    rw [show (freeAb.map p).app c t = 0 from hs, map_zero]
  · -- the cokernel of `l` is spanned by points of `V`; these die on the image of `p`
    have hgen (c : C) (y : V.obj c) :
        (abCoker.π l).app c (FreeAbelianGroup.of y) ∈ locallyZero F (abCoker l) c := by
      refine hrange.of_preimage_le (pointMap y) fun B g hg ↦ ?_
      obtain ⟨x, hx⟩ := hg
      change (abCoker l).map g.down ((abCoker.π l).app c (FreeAbelianGroup.of y)) = 0
      rw [← NatTrans.naturality_apply]
      refine (QuotientAddGroup.eq_zero_iff _).2
        ⟨(abCoker.π d).app B (FreeAbelianGroup.of x), ?_⟩
      exact congrArg FreeAbelianGroup.of hx
    intro c t
    induction t using FreeAbelianGroup.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | of y => exact hgen c y
    | neg y _ => rw [map_neg]; exact neg_mem (hgen c y)
    | add s t hs ht => rw [map_add]; exact add_mem hs ht

/-! ## Maps of pairs -/

namespace relFreeAb

variable (v : V'' ⟶ V') (u : V' ⟶ V) (h : U'' ≤ U'.preimage v) (h' : U' ≤ U.preimage u)

/-- The map of relative chains induced by a map of pairs. -/
def map : relFreeAb U' ⟶ relFreeAb U :=
  abCoker.desc _ (freeAb.map u ≫ relFreeAb.π U) (freeAb.hom_ext fun A x ↦
    relFreeAb.mk_eq_zero (U := U) (h' A x.2))

lemma π_map : relFreeAb.π U' ≫ map u h' = freeAb.map u ≫ relFreeAb.π U := rfl

lemma map_mk {A : C} (x : V'.obj A) :
    (map u h').app A (relFreeAb.mk U' x) = relFreeAb.mk U (u.app A x) := rfl

@[simp]
lemma map_comp_map : map v h ≫ map u h' = map (v ≫ u) (fun A _ hx ↦ h' A (h A hx)) :=
  relFreeAb.hom_ext fun _ _ ↦ rfl

/-- The basic split sequence: `V'` injects into `V`, `U'` is the preimage of `U`, and `W` is the
union of the image and `U`. -/
lemma isShortExact_of (u : V' ⟶ V) (hu : ∀ A : C, Injective fun x ↦ u.app A x)
    {U W : Subfunctor V} {U' : Subfunctor V'}
    (hU' : ∀ (A : C) (x : V'.obj A), x ∈ U'.obj A ↔ u.app A x ∈ U.obj A)
    (hW : ∀ (A : C) (y : V.obj A), y ∈ W.obj A ↔ (∃ x, u.app A x = y) ∨ y ∈ U.obj A)
    (h₁ : U' ≤ U.preimage u) (h₂ : U ≤ W.preimage (𝟙 V)) :
    IsShortExact (map u h₁) (map (𝟙 V) h₂) := by
  classical
  -- `r` restricts to `V'`, and `s` extends a function by zero on `W`
  have hr (A : C) : ∃ r : (relFreeAb U).obj A →+ (relFreeAb U').obj A,
      ∀ y, r (relFreeAb.mk U y) =
        if h : ∃ x, u.app A x = y then relFreeAb.mk U' h.choose else 0 := by
    refine ⟨relFreeAb.lift _ fun y hy ↦ ?_, fun y ↦ relFreeAb.lift_mk _ _ y⟩
    by_cases h : ∃ x, u.app A x = y
    · rw [dif_pos h]
      exact relFreeAb.mk_eq_zero ((hU' A _).2 (h.choose_spec.symm ▸ hy))
    · rw [dif_neg h]
  choose r hr using hr
  have hs (A : C) : ∃ s : (relFreeAb W).obj A →+ (relFreeAb U).obj A,
      ∀ y, s (relFreeAb.mk W y) = if y ∈ W.obj A then 0 else relFreeAb.mk U y :=
    ⟨relFreeAb.lift _ fun y hy ↦ if_pos hy, fun y ↦ relFreeAb.lift_mk _ _ y⟩
  choose s hs using hs
  have hri (A : C) (t : (relFreeAb U').obj A) : r A ((map u h₁).app A t) = t := by
    refine relFreeAb.addHom_ext (U := U') (f := (r A).comp ((map u h₁).app A).hom)
      (g := AddMonoidHom.id _) (fun x ↦ ?_) t
    have h : ∃ x', u.app A x' = u.app A x := ⟨x, rfl⟩
    change r A (relFreeAb.mk U (u.app A x)) = relFreeAb.mk U' x
    rw [hr, dif_pos h]
    exact congrArg _ (hu A h.choose_spec)
  have hsplit (A : C) (t : (relFreeAb U).obj A) :
      (map u h₁).app A (r A t) + s A ((map (𝟙 V) h₂).app A t) = t := by
    refine relFreeAb.addHom_ext (U := U)
      (f := ((map u h₁).app A).hom.comp (r A) + (s A).comp ((map (𝟙 V) h₂).app A).hom)
      (g := AddMonoidHom.id _) (fun y ↦ ?_) t
    change (map u h₁).app A (r A (relFreeAb.mk U y)) + s A (relFreeAb.mk W y) = relFreeAb.mk U y
    rw [hr, hs]
    by_cases h : ∃ x, u.app A x = y
    · rw [dif_pos h, if_pos ((hW A y).2 (Or.inl h)), add_zero, map_mk, h.choose_spec]
    · rw [dif_neg h, map_zero, zero_add]
      by_cases hy : y ∈ W.obj A
      · rw [if_pos hy, relFreeAb.mk_eq_zero (((hW A y).1 hy).resolve_left h)]
      · rw [if_neg hy]
  have hcomp (A : C) (t : (relFreeAb U').obj A) :
      (map (𝟙 V) h₂).app A ((map u h₁).app A t) = 0 := by
    refine relFreeAb.addHom_ext (U := U')
      (f := ((map (𝟙 V) h₂).app A).hom.comp ((map u h₁).app A).hom) (g := 0) (fun x ↦ ?_) t
    change relFreeAb.mk W (u.app A x) = 0
    exact relFreeAb.mk_eq_zero ((hW A _).2 (Or.inl ⟨x, rfl⟩))
  refine ⟨fun A ↦ (show LeftInverse (r A) ((map u h₁).app A) from hri A).injective,
    fun A t ↦ ⟨fun ht ↦ ⟨r A t, ?_⟩, ?_⟩, fun A ↦ ?_⟩
  · have := hsplit A t
    rwa [ht, map_zero, add_zero] at this
  · rintro ⟨w, rfl⟩
    exact hcomp A w
  · intro t
    have : t ∈ ((map (𝟙 V) h₂).app A).hom.range :=
      relFreeAb.mem_of_mk_mem (U := W) _ (fun y ↦ ⟨relFreeAb.mk U y, rfl⟩) t
    exact this

/-- `0 → ℤ[V']/ℤ[u⁻¹U] → ℤ[V]/ℤ[U] → ℤ[V]/ℤ[u(V') ∪ U] → 0` for a monomorphism `u`. -/
lemma shortExact_triple (U : Subfunctor V) [Mono u] :
    IsShortExact (map u (U' := U.preimage u) le_rfl)
      (map (𝟙 V) (U' := U) (U := Subfunctor.range u ⊔ U)
        (le_sup_right (a := Subfunctor.range u) (b := U))) :=
  isShortExact_of u (fun A ↦ (mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app u).1 inferInstance A)) (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) _ _

/-- If `U'` is dense in `U`, then `ℤ[V]/ℤ[U'] → ℤ[V]/ℤ[U]` is an equivalence. -/
lemma isCohomEquiv_of_le {U' U : Subfunctor V} (h_le : U' ≤ U)
    (h_dense : IsCohomDense F (U'.preimage U.ι)) :
    IsCohomEquiv F (map (𝟙 V) h_le) := by
  have h0 := (isCohomEquiv_iff_subsingleton_rel _).1 h_dense.isCohomEquiv
  have hse : IsShortExact (map U.ι (U' := U'.preimage U.ι) (U := U') le_rfl)
      (map (𝟙 V) h_le) := by
    refine isShortExact_of U.ι (fun _ ↦ Subtype.val_injective) (fun _ _ ↦ Iff.rfl)
      (fun A y ↦ ⟨fun hy ↦ Or.inl ⟨⟨y, hy⟩, rfl⟩, ?_⟩) _ _
    rintro (⟨x, rfl⟩ | hy)
    · exact x.2
    · exact h_le A hy
  exact isCohomEquiv_quotient_of_acyclic hse fun n x ↦ (h0 n).elim x 0

/-- Excision. -/
lemma excision (h : IsCohomDense F (Subfunctor.range u ⊔ U)) [Mono u]
    (h_pre : U' = U.preimage u) :
    IsCohomEquiv F (map u h_pre.le) := by
  subst h_pre
  exact (isCohomEquiv_iff_subsingleton (shortExact_triple u U) F).2
    ((isCohomEquiv_iff_subsingleton_rel _).1 h.isCohomEquiv)

end relFreeAb

/-! ## Gluing relative classes over a finite cover, and products of pairs -/

section Gluing

variable {X : C ⥤ Type 1} (U : Subfunctor V) {A B : Subfunctor V} (h : A ≤ B)

/-- `ℤ[A]/ℤ[U ∩ A] → ℤ[B]/ℤ[U ∩ B]`. -/
abbrev relFreeAb.restrict : relFreeAb (U.preimage A.ι) ⟶ relFreeAb (U.preimage B.ι) :=
  relFreeAb.map (Subfunctor.homOfLe h) (fun _ _ hx ↦ hx)

lemma relFreeAb.shortExact_restrict_of_inf_eq {A B D : Subfunctor V} (hD : A ⊓ B = D) :
    IsShortExact (relFreeAb.restrict U (hD.ge.trans inf_le_right))
      (relFreeAb.map (𝟙 B.toFunctor) (U' := U.preimage B.ι)
        (U := A.preimage B.ι ⊔ U.preimage B.ι)
        (le_sup_right (a := A.preimage B.ι) (b := U.preimage B.ι))) := by
  subst hD
  refine relFreeAb.isShortExact_of (Subfunctor.homOfLe (inf_le_right : A ⊓ B ≤ B))
    (fun _ x y hxy ↦ Subtype.ext (congrArg (fun z ↦ z.1) hxy)) (fun _ _ ↦ Iff.rfl)
    (fun c y ↦ or_congr_left ⟨fun hy ↦ ⟨⟨y.1, hy, y.2⟩, rfl⟩, ?_⟩) _ _
  rintro ⟨x, rfl⟩
  exact x.2.1

/-- On the union of the `W i`: classes of degree `≤ d` vanishing on every `W i` vanish, and
compatible classes of degree `d` glue. -/
lemma relFreeAb.eq_zero_and_exists_glued_of_iSup {F : AbFunctor C} {d : ℕ}
    (S : Set (Subfunctor V)) (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n)) {r : ℕ}
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S)
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (relFreeAb.restrict U inf_le_left) d (x i) =
        H.map F (relFreeAb.restrict U inf_le_right) d (x j)) :
    (∀ n ≤ d, ∀ {z : H (relFreeAb (U.preimage (iSup W).ι)) F n},
      (∀ i : Fin r, H.map F (relFreeAb.restrict U (le_iSup W i)) n z = 0) → z = 0) ∧
    ∃ y : H (relFreeAb (U.preimage (iSup W).ι)) F d,
      ∀ i : Fin r, H.map F (relFreeAb.restrict U (le_iSup W i)) d y = x i := by
  induction r with
  | zero =>
    -- the empty union has no points
    have hsub : ∀ n, Subsingleton (H (relFreeAb (U.preimage (iSup W).ι)) F n) := fun n ↦ by
      refine H.subsingleton_of_subsingleton (fun c ↦ ?_) F n
      have h0 (t : (relFreeAb (U.preimage (iSup W).ι)).obj c) : t = 0 := by
        have : t ∈ (⊥ : AddSubgroup _) :=
          relFreeAb.mem_of_mk_mem (U := U.preimage (iSup W).ι) ⊥ (fun y ↦ by
            have hy := y.2
            rw [iSup_of_empty, Subfunctor.bot_obj] at hy
            exact hy.elim) t
        exact this
      exact ⟨fun s t ↦ (h0 s).trans (h0 t).symm⟩
    exact ⟨fun n _ {z} _ ↦ (hsub n).elim z 0, 0, fun i ↦ i.elim0⟩
  | succ r ih =>
    let T : Subfunctor V := iSup W
    let A : Subfunctor V := ⨆ i : Fin r, W i.succ
    let B : Subfunctor V := W 0
    let D : Subfunctor V := A ⊓ B
    have hAT : A ≤ T := iSup_le fun i ↦ le_iSup W i.succ
    have hBT : B ≤ T := le_iSup W 0
    have hDA : D ≤ A := inf_le_left
    have hDB : D ≤ B := inf_le_right
    have hDsup : D = ⨆ i : Fin r, W i.succ ⊓ W 0 := Subfunctor.iSup_min _ _
    have hWD : ∀ i : Fin r, W i.succ ⊓ W 0 ∈ S := fun i ↦ hS (hW i.succ) (hW 0)
    -- the induction hypothesis on the pieces of `D` and of `A`
    have injD : ∀ n ≤ d, ∀ z : H (relFreeAb (U.preimage D.ι)) F n,
        (∀ (i : Fin r) (hi : W i.succ ⊓ W 0 ≤ D),
          H.map F (relFreeAb.restrict U hi) n z = 0) → z = 0 := by
      rw [hDsup]
      exact fun n hn z hz ↦ (ih _ hWD 0 (by simp)).1 n hn fun i ↦ hz i _
    obtain ⟨injA, y, hy⟩ := ih _ (fun i ↦ hW i.succ) _ fun i j ↦ hx i.succ j.succ
    -- the two long exact sequences and the excision map between their relative terms
    have h₁ := relFreeAb.shortExact_restrict_of_inf_eq U (inf_of_le_left hAT : A ⊓ T = A)
    have h₂ := relFreeAb.shortExact_restrict_of_inf_eq U (rfl : A ⊓ B = D)
    let e := relFreeAb.map (Subfunctor.homOfLe hBT)
      (U' := A.preimage B.ι ⊔ U.preimage B.ι) (U := A.preimage T.ι ⊔ U.preimage T.ι)
      (fun _ _ hv ↦ hv)
    have he : IsCohomEquiv F e := by
      refine relFreeAb.excision _ (IsCohomDense.of_top_le fun c v _ ↦ ?_) rfl
      have hv : v.1 ∈ (W 0).obj c ∨ v.1 ∈ A.obj c := by
        have := v.2
        simp only [T, A, Subfunctor.iSup_obj, Set.mem_iUnion, Fin.exists_fin_succ] at this ⊢
        exact this
      rcases hv with hv | hv
      · exact Or.inl ⟨⟨v.1, hv⟩, rfl⟩
      · exact Or.inr (Or.inl hv)
    let L₁ := LongExactSeq.contravariant h₁ F
    let L₂ := LongExactSeq.contravariant h₂ F
    have sq₁ : relFreeAb.restrict U hDB ≫ relFreeAb.restrict U hBT =
        relFreeAb.restrict U hDA ≫ relFreeAb.restrict U hAT :=
      relFreeAb.hom_ext fun _ _ ↦ rfl
    have natδ (n : ℕ) (a : H (relFreeAb (U.preimage A.ι)) F n) :
        H.map F e (n + 1) (H.deltaSource h₁ F n a) =
          H.deltaSource h₂ F n (H.map F (relFreeAb.restrict U hDA) n a) :=
      H.deltaSource_natural h₁ h₂ (relFreeAb.restrict U hDA) (relFreeAb.restrict U hBT) e sq₁
        (relFreeAb.hom_ext fun _ _ ↦ rfl) F n a
    have comm (n : ℕ) (z : H (relFreeAb (U.preimage T.ι)) F n) :
        H.map F (relFreeAb.restrict U hDB) n (H.map F (relFreeAb.restrict U hBT) n z) =
          H.map F (relFreeAb.restrict U hDA) n (H.map F (relFreeAb.restrict U hAT) n z) := by
      rw [← H.map_comp, ← H.map_comp, sq₁]
    have uniq : ∀ n ≤ d, ∀ {z : H (relFreeAb (U.preimage T.ι)) F n},
        H.map F (relFreeAb.restrict U hAT) n z = 0 →
          H.map F (relFreeAb.restrict U hBT) n z = 0 → z = 0 := by
      intro n hn z hA hB
      obtain ⟨w, rfl⟩ := (L₁.exact_f_g n z).1 hA
      have hw : L₂.f n (H.map F e n w) = 0 := by
        refine Eq.trans ?_ hB
        change H.map F _ n (H.map F e n w) =
          H.map F (relFreeAb.restrict U hBT) n (H.map F _ n w)
        rw [← H.map_comp, ← H.map_comp]
        congr 2
        exact relFreeAb.hom_ext fun _ _ ↦ rfl
      have hw0 : H.map F e n w = 0 := by
        cases n with
        | zero => exact L₂.injective_f (hw.trans (map_zero (L₂.f 0)).symm)
        | succ n =>
          obtain ⟨v, hv⟩ := (L₂.exact_delta_f n _).1 hw
          have : v = 0 := injD n (by omega) v fun i _ ↦ (h_vanish _ (hWD i) n (by omega)).elim _ _
          rw [← hv, this]
          exact map_zero (L₂.δ n)
      have : w = 0 := (he n).injective (hw0.trans (map_zero _).symm)
      rw [this]
      exact map_zero (L₁.f n)
    refine ⟨fun n hn {z} hz ↦ uniq n hn (injA n hn fun i ↦ ?_) (hz 0), ?_⟩
    · rw [← H.map_comp]
      refine Eq.trans ?_ (hz i.succ)
      congr 2
      exact relFreeAb.hom_ext fun _ _ ↦ rfl
    · have hD : H.map F (relFreeAb.restrict U hDA) d y =
          H.map F (relFreeAb.restrict U hDB) d (x 0) := by
        rw [← sub_eq_zero]
        refine injD d le_rfl _ fun i hi ↦ ?_
        have hiA : W i.succ ≤ A := le_iSup (fun i : Fin r ↦ W i.succ) i
        have hL : relFreeAb.restrict U hi ≫ relFreeAb.restrict U hDA =
            relFreeAb.restrict U (inf_le_left : W i.succ ⊓ W 0 ≤ W i.succ) ≫
              relFreeAb.restrict U hiA := relFreeAb.hom_ext fun _ _ ↦ rfl
        have hR : relFreeAb.restrict U hi ≫ relFreeAb.restrict U hDB =
            relFreeAb.restrict U (inf_le_right : W i.succ ⊓ W 0 ≤ W 0) :=
          relFreeAb.hom_ext fun _ _ ↦ rfl
        rw [map_sub, ← H.map_comp, ← H.map_comp, hL, hR, H.map_comp, hy i, sub_eq_zero]
        exact hx i.succ 0
      -- `y` extends to the union since its obstruction dies after excision
      have hδ : H.deltaSource h₁ F d y = 0 := by
        refine (he (d + 1)).injective ?_
        rw [map_zero, natδ, hD]
        exact (L₂.exact_g_delta d).apply_apply_eq_zero (x 0)
      obtain ⟨z, hz⟩ := (L₁.exact_g_delta d y).1 hδ
      change H.map F (relFreeAb.restrict U hAT) d z = y at hz
      -- correct `z` by a relative class so that it also restricts to `x 0`
      have hdiff : H.map F (relFreeAb.restrict U hDB) d
          (x 0 - H.map F (relFreeAb.restrict U hBT) d z) = 0 := by
        rw [map_sub, comm, hz, hD, sub_self]
      have hex : ∃ v, L₂.f d v = x 0 - H.map F (relFreeAb.restrict U hBT) d z :=
        (L₂.exact_f_g d _).1 hdiff
      obtain ⟨v, hv⟩ := hex
      obtain ⟨w, hw⟩ := (he d).surjective v
      have hwA : H.map F (relFreeAb.restrict U hAT) d (L₁.f d w) = 0 :=
        (L₁.exact_f_g d).apply_apply_eq_zero w
      have hwB : H.map F (relFreeAb.restrict U hBT) d (L₁.f d w) = L₂.f d v := by
        rw [← hw]
        change H.map F (relFreeAb.restrict U hBT) d (H.map F _ d w) =
          H.map F _ d (H.map F e d w)
        rw [← H.map_comp, ← H.map_comp]
        congr 2
        exact relFreeAb.hom_ext fun _ _ ↦ rfl
      refine ⟨z + L₁.f d w, fun i ↦ ?_⟩
      have hzA : H.map F (relFreeAb.restrict U hAT) d (z + L₁.f d w) = y := by
        rw [map_add, hz, hwA, add_zero]
      have hzB : H.map F (relFreeAb.restrict U hBT) d (z + L₁.f d w) = x 0 := by
        rw [map_add, hwB, hv, add_sub_cancel]
      induction i using Fin.cases with
      | zero => exact hzB
      | succ i =>
        have hiA : W i.succ ≤ A := le_iSup (fun i : Fin r ↦ W i.succ) i
        have hc : relFreeAb.restrict U hiA ≫ relFreeAb.restrict U hAT =
            relFreeAb.restrict U (le_iSup W i.succ) := relFreeAb.hom_ext fun _ _ ↦ rfl
        rw [← hc, H.map_comp, hzA]
        exact hy i

/-- Gluing in `Hᵈ(V, U)` over finitely many `W i` covering `V` together with `U`. -/
lemma relFreeAb.exists_glued_class {r : ℕ} {F : AbFunctor C} {d : ℕ} (S : Set (Subfunctor V))
    (hS : InfClosed S)
    (h_vanish : ∀ A ∈ S, ∀ n < d, Subsingleton (H (relFreeAb (U.preimage A.ι)) F n))
    (W : Fin r → Subfunctor V) (hW : ∀ i : Fin r, W i ∈ S) (hd : IsCohomDense F (iSup W ⊔ U))
    (x : ∀ i : Fin r, H (relFreeAb (U.preimage (W i).ι)) F d)
    (hx : ∀ i j : Fin r,
      H.map F (relFreeAb.restrict U inf_le_left) d (x i) =
        H.map F (relFreeAb.restrict U inf_le_right) d (x j)) :
    ∃ y : H (relFreeAb U) F d, ∀ i : Fin r,
      H.map F (relFreeAb.map (W i).ι (U' := U.preimage (W i).ι) le_rfl) d y = x i := by
  obtain ⟨-, z, hz⟩ := relFreeAb.eq_zero_and_exists_glued_of_iSup U S hS h_vanish W hW x hx
  have h_dense : IsCohomDense F (Subfunctor.range (iSup W).ι ⊔ U) := by
    rwa [Subfunctor.range_ι]
  obtain ⟨y, rfl⟩ := (relFreeAb.excision (iSup W).ι (U := U) h_dense rfl d).surjective z
  refine ⟨y, fun i ↦ ?_⟩
  have hc : relFreeAb.restrict U (le_iSup W i) ≫
      relFreeAb.map (iSup W).ι (U' := U.preimage (iSup W).ι) (U := U) le_rfl =
      relFreeAb.map (W i).ι (U' := U.preimage (W i).ι) le_rfl :=
    relFreeAb.hom_ext fun _ _ ↦ rfl
  rw [← hc, H.map_comp]
  exact hz i

/-- `ℤ[V × X]/ℤ[U × X ∪ V × W] → ℤ[V]/ℤ[U] ⊗ ℤ[X]/ℤ[W]`, `[(v, w)] ↦ [v] ⊗ [w]`. -/
def relFreeAb.prod (W : Subfunctor X) :
    relFreeAb (U.preimage (CartesianMonoidalCategory.fst V X) ⊔
        W.preimage (CartesianMonoidalCategory.snd V X)) ⟶
      (abTensor.obj (relFreeAb U)).obj (relFreeAb W) :=
  abCoker.desc _
    (freeAb.desc (fun _ x ↦ relFreeAb.mk U x.1 ⊗ₜ[ℤ] relFreeAb.mk W x.2) fun _ _ f x ↦ rfl)
    (freeAb.hom_ext fun A p ↦ by
      obtain ⟨⟨v, w⟩, hp⟩ := p
      change relFreeAb.mk U v ⊗ₜ[ℤ] relFreeAb.mk W w = 0
      rcases (show v ∈ U.obj A ∨ w ∈ W.obj A from hp) with h | h
      · rw [relFreeAb.mk_eq_zero h, TensorProduct.zero_tmul]
      · rw [relFreeAb.mk_eq_zero h, TensorProduct.tmul_zero])

end Gluing

end New.Variety

end
