import Lib.Cohomology.Etale.BijectiveComparisons

/-!
# Dense subfunctors, Mayer–Vietoris and splitting by idempotents

A set of points `U ⊆ Y` closed under maps is dense for `F` when, over every point of `Y`, cochains
on `U` compute the same cohomology. The tools are the sequence
`0 → ℤ[U∩V] → ℤ[U] ⊕ ℤ[V] → ℤ[U∪V] → 0` and the splitting of a ring along an idempotent.
-/

noncomputable section

namespace New.Variety

open CategoryTheory Function

/-! ## Mayer–Vietoris -/

section MayerVietoris

universe u v

variable {C : Type u} [Category.{v} C] {Y E : C ⥤ Type 1} {U V : Subfunctor Y} {g : E ⟶ Y}

lemma mono_of_app_injective (h : ∀ A : C, Injective fun x ↦ g.app A x) : Mono g := by
  have (A : C) : Mono (g.app A) := (mono_iff_injective _).2 (h A)
  exact NatTrans.mono_of_mono_app g

/-- Pairs, object by object. -/
def prodAb (M N : C ⥤ AddCommGrpCat.{1}) : C ⥤ AddCommGrpCat.{1} where
  obj A := AddCommGrpCat.of (M.obj A × N.obj A)
  map f := AddCommGrpCat.ofHom ((M.map f).hom.prodMap (N.map f).hom)
  map_id A := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
    change (M.map (𝟙 A) x.1, N.map (𝟙 A) x.2) = x
    simp
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
    change (M.map (f ≫ g) x.1, N.map (f ≫ g) x.2) =
      (M.map g (M.map f x.1), N.map g (N.map f x.2))
    simp

variable (U V)

/-- `x ↦ (x, -x)`. -/
def mvLeft : freeAb.obj (U ⊓ V).toFunctor ⟶
    prodAb (freeAb.obj U.toFunctor) (freeAb.obj V.toFunctor) where
  app A := AddCommGrpCat.ofHom
    (((freeAb.map (Subfunctor.homOfLe (inf_le_left : U ⊓ V ≤ U))).app A).hom.prod
      (-((freeAb.map (Subfunctor.homOfLe (inf_le_right : U ⊓ V ≤ V))).app A).hom))
  naturality _ _ f := by
    sorry -- both components are natural

/-- `(a, b) ↦ a + b`. -/
def mvRight : prodAb (freeAb.obj U.toFunctor) (freeAb.obj V.toFunctor) ⟶
    freeAb.obj (U ⊔ V).toFunctor where
  app A := AddCommGrpCat.ofHom
    (((freeAb.map (Subfunctor.homOfLe (le_sup_left : U ≤ U ⊔ V))).app A).hom.coprod
      ((freeAb.map (Subfunctor.homOfLe (le_sup_right : V ≤ U ⊔ V))).app A).hom)
  naturality _ _ f := by
    sorry -- both summands are natural

lemma mayer_vietoris_shortExact : IsShortExact (mvLeft U V) (mvRight U V) := by
  sorry -- left: `ℤ[U∩V] → ℤ[U]` is injective on a basis. Surjective: a point of `U ∪ V` lies in
  -- `U` or `V`. Middle: if `a + b = 0`, the projection `ℤ[U∪V] → ℤ[U]` (kill points outside `U`)
  -- shows that `b` is supported on `U ∩ V` and `a = -b`.

variable {U V} {F : AbFunctor C}

end MayerVietoris

section Dense

variable {C : Type 1} [Category.{0, 1} C] {F : AbFunctor C} {Y E : C ⥤ Type 1}
  {U V : Subfunctor Y} {g : E ⟶ Y}

/-- An injective map with image `U` is an equivalence iff the inclusion of `U` is. -/
lemma isCohomEquiv_iff_range (hg : ∀ A : C, Injective fun x ↦ g.app A x)
    (h : Subfunctor.range g = U) :
    IsCohomEquiv F (freeAb.map g) ↔ IsCohomEquiv F (freeAb.map U.ι) := by
  subst h
  have (A : C) : IsIso ((Subfunctor.toRange g).app A) :=
    (isIso_iff_bijective _).2 ⟨fun a b hab ↦ hg A (congrArg Subtype.val hab),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  have : IsIso (Subfunctor.toRange g) := NatIso.isIso_of_isIso_app _
  have e : freeAb.map g =
      freeAb.map (Subfunctor.toRange g) ≫ freeAb.map (Subfunctor.range g).ι := by
    rw [← Functor.map_comp, Subfunctor.toRange_ι]
  rw [e]
  exact IsCohomEquiv.comp_iff (IsCohomEquiv.of_isIso _)

namespace IsCohomDense

lemma isCohomEquiv (h : IsCohomDense F U) : IsCohomEquiv F (freeAb.map U.ι) := by
  sorry -- `Comparison.isBijective_of_fibres`: the fibre over `y` is `U.preimage (pointMap y)`

lemma preimage (h : IsCohomDense F U) (p : E ⟶ Y) : IsCohomDense F (U.preimage p) := by
  intro A y
  have key := h A (p.app A y)
  rw [← pointMap_comp] at key
  exact key

lemma of_top_le (h : ⊤ ≤ U) : IsCohomDense F U := by
  intro A y
  have (B : C) : IsIso ((U.preimage (pointMap y)).ι.app B) :=
    (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, h B trivial⟩, rfl⟩⟩
  have : IsIso (U.preimage (pointMap y)).ι := NatIso.isIso_of_isIso_app _
  exact IsCohomEquiv.of_isIso _

/-- Transitivity: `V` dense in `Y` and `U ∩ V` dense in `V` give `U` dense in `Y`. -/
lemma trans (h : IsCohomDense F V) (k : IsCohomDense F (U.preimage V.ι)) : IsCohomDense F U := by
  sorry -- over a point, compare the preimages `U_y`, `V_y` of `h_A` through `U_y ∩ V_y`:
  -- `U_y∩V_y ⊆ V_y ⊆ h_A` are equivalences, and `U_y∩V_y ⊆ U_y` is one by `h.preimage`

lemma mono (h : IsCohomDense F U) (hU : U ≤ V) : IsCohomDense F V :=
  h.trans (of_top_le fun A x _ ↦ hU A x.2)

lemma of_preimage_le (h : IsCohomDense F U) (p : E ⟶ Y) {W : Subfunctor E}
    (hW : U.preimage p ≤ W) : IsCohomDense F W :=
  (h.preimage p).mono hW

lemma inf (h : IsCohomDense F U) (hV : IsCohomDense F V) : IsCohomDense F (U ⊓ V) :=
  h.trans (hV.of_preimage_le U.ι fun _ x hx ↦ ⟨x.2, hx⟩)

end IsCohomDense

end Dense

/-! ## Closed classes -/

section ClosedClasses

variable {C D : Type 1} [Category.{0, 1} C] [Category.{0, 1} D]
  {P : (C ⥤ AddCommGrpCat.{1}) → Prop} {E Y : C ⥤ Type 1}

lemma IsClosedClass.freeAb_of_bijective (hP : IsClosedClass P) (g : E ⟶ Y)
    (h : AllBijective fun A : C ↦ fun x ↦ g.app A x) (hE : P (freeAb.obj E)) :
    P (freeAb.obj Y) := by
  have (A : C) : IsIso (g.app A) := (isIso_iff_bijective _).2 (h A)
  have : IsIso g := NatIso.isIso_of_isIso_app g
  exact (hP.iff_of_isIso (freeAb.map g)).1 hE

/-- A closed class containing `ℤ[V]` for all `V` in an intersection-closed family contains `ℤ` of
every finite union (Mayer–Vietoris and induction on the number of sets). -/
lemma IsClosedClass.freeAb_iSup (hP : IsClosedClass P) (S : Set (Subfunctor Y))
    (hPS : ∀ V ∈ S, P (freeAb.obj V.toFunctor)) (hS : ∀ V ∈ S, ∀ W ∈ S, V ⊓ W ∈ S) {ι : Type}
    [Finite ι] {U : ι → Subfunctor Y} (hU : ∀ i, U i ∈ S) :
    P (freeAb.obj (iSup U).toFunctor) := by
  sorry -- `W = ⋃_{i<n} Uᵢ`, `W ∩ Uₙ = ⋃ (Uᵢ ∩ Uₙ)`; use `mayer_vietoris_shortExact` and the
  -- split sequence `0 → ℤ[W] → ℤ[W] ⊕ ℤ[Uₙ] → ℤ[Uₙ] → 0`

lemma IsClosedClass.comap (h : IsClosedClass P)
    (Φ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1})) [IsExactFunctor Φ] :
    IsClosedClass fun N : D ⥤ AddCommGrpCat.{1} ↦ P (Φ.obj N) :=
  ⟨fun N hN ↦ h.1 _ (IsExactFunctor.zero N hN),
    fun _ _ _ α β hs ↦ h.2 _ _ _ _ _ (IsExactFunctor.short α β hs)⟩

end ClosedClasses

/-! ## Relations among pull-backs -/

section Relations

variable {C : Type 1} [Category.{0, 1} C] {Y W : C ⥤ Type 1} {F : AbFunctor C} {n : ℕ} {ι : Type*}
  [Fintype ι] (c : ι → ℤ) (f : ι → (W ⟶ Y))

/-- The points `x` of `W` with `∑ cᵢ [fᵢ x] = 0`. -/
def relationLocus : Subfunctor W where
  obj A := {x | Cancels c fun i ↦ (f i).app A x}
  map g x hx := by
    change Cancels c fun i ↦ (f i).app _ (W.map g x)
    refine Cancels.mono hx fun i j hij ↦ ?_
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hij]

lemma relationLocus_sum_eq_zero :
    freeAb.map (relationLocus c f).ι ≫ ∑ i, c i • freeAb.map (f i) = 0 := by
  sorry -- on a point `x` of the locus this is the defining identity

lemma H.sum_map_eq_zero_of_relationLocus
    (h : IsCohomEquiv F (freeAb.map (relationLocus c f).ι)) (x : H (freeAb.obj Y) F n) :
    ∑ i, c i • H.map F (freeAb.map (f i)) n x = 0 := by
  apply (h n).injective
  let ρ := freeAb.map (relationLocus c f).ι
  have key := DFunLike.congr_fun
    (congrArg (H.mapHom F (freeAb.obj (relationLocus c f).toFunctor) (freeAb.obj Y) n)
      (relationLocus_sum_eq_zero c f)) x
  rw [map_zero, AddMonoidHom.zero_apply] at key
  rw [map_zero, map_sum]
  have e : (ρ ≫ ∑ i, c i • freeAb.map (f i)) = ∑ i, c i • (ρ ≫ freeAb.map (f i)) := by
    rw [Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Preadditive.comp_zsmul _ _ _
  rw [e, map_sum, AddMonoidHom.finset_sum_apply] at key
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans key
  rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]
  exact congrArg (c i • ·) (H.map_comp ρ (freeAb.map (f i)) n x).symm

end Relations

/-! ## Splitting by idempotents and Zariski descent -/

section Partitions

variable {C : Type 1} [Category.{0, 1} C] {Y : C ⥤ Type 1} {ι : C ⥤ CommRingCat.{0}}
  {F : AbFunctor C} {A : C} (e : ι.obj A)

lemma H.push_bijective_of_points {G : AbFunctor C} (β : F ⟶ G)
    (hβ : ∀ A : C, Y.obj A → Bijective fun x ↦ β.app A x) (n : ℕ) :
    Bijective (H.push (freeAb.obj Y) β n) := by
  have huniv : (Comparison.of (𝟭 C) β).HasUniversalPoints (𝟙 Y) := fun A y ↦
    ⟨A, y, 𝟙 A, ⟨(Functor.map_id_apply Y A y).symm,
      fun D z f hz ↦ ⟨f, ⟨hz.symm, Category.id_comp f⟩,
        fun g hg ↦ (Category.id_comp g).symm.trans hg.2⟩,
      by
        have : (fun a : F.obj A ↦ β.app A (F.map (𝟙 A) a)) = fun a ↦ β.app A a := by
          simp
        exact this ▸ hβ A y⟩⟩
  have h := huniv.isBijective n
  have e : (Comparison.of (𝟭 C) β).pull (freeAbMap (φ := 𝟭 C) (𝟙 Y)) n =
      H.push (freeAb.obj Y) β n := by
    have h1 : freeAbMap (φ := 𝟭 C) (𝟙 Y) = 𝟙 (freeAb.obj Y) := freeAb.map_id Y
    rw [h1]
    exact Comparison.pull_id_eq_push β
  rwa [e] at h

/-- A member `z` of `U ⊆ h_A` through which all members factor uniquely represents `U`. -/
lemma pointMap_bijective_of_existsUnique {L : C} (U : Subfunctor (reprBy A)) (z : U.toFunctor.obj L)
    (h : ∀ (D : C) (y : A ⟶ D), ULift.up y ∈ U.obj D → ∃! a : L ⟶ D, z.1.down ≫ a = y) :
    AllBijective fun D : C ↦ fun x ↦ (pointMap (Y := U.toFunctor) z).app D x := by
  refine fun D ↦ (bijective_iff_existsUnique _).2 fun y ↦ ?_
  obtain ⟨a, ha, huniq⟩ := h D y.1.down y.2
  refine ⟨⟨a⟩, Subtype.ext (ULift.down_injective ha), fun b hb ↦ ULift.down_injective ?_⟩
  exact huniq b.down (congrArg (fun w ↦ w.1.down) hb)

/-- Outside a maximal ideal, `g` divides the image of an idempotent outside it. -/
lemma exists_dvd_idempotent_of_notMem {E B : Type*} [Mul E] [CommRing B] {f : E → B}
    (hc : IsComparableRing f) {m : Ideal B} {g : B} (hm : m.IsMaximal) (hg : g ∉ m) :
    ∃ e : E, f e ∉ m ∧ IsIdempotentElem e ∧ g ∣ f e := by
  obtain ⟨b, d, hd, h1⟩ := hm.exists_inv hg
  obtain ⟨e, he, ⟨a, ha⟩, ⟨a', ha'⟩⟩ := hc g d
  -- `f e = g (b f e + a)` since `1 = b g + d` and `f e · d = g a`
  refine ⟨e, fun hfe ↦ hg ?_, he, b * f e + a, by linear_combination ha - f e * h1⟩
  -- if `f e ∈ m` then `g = f e g + (1 - f e) g` with `(1 - f e) g` a multiple of `d`
  have : (1 - f e) * g ∈ m := ha' ▸ Ideal.mul_mem_right _ _ hd
  have key : g = (1 - f e) * g + f e * g := by ring
  rw [key]
  exact m.add_mem this (Ideal.mul_mem_right _ _ hfe)

/-- The maps out of `A` that kill `e`. -/
abbrev elemKillingMaps : Subfunctor (reprBy A) where
  obj B := {f | ι.map f.down e = 0}
  map g f hf := by
    change ι.map (f.down ≫ g) e = 0
    rw [Functor.map_comp, CommRingCat.comp_apply, hf, map_zero]

lemma preimage_pointMap_elemKillingMaps_sup {B : C} (k : A ⟶ B) :
    (elemKillingMaps e ⊔ elemKillingMaps (1 - e)).preimage
        (pointMap (Y := reprBy A) (ULift.up k)) =
      elemKillingMaps (ι.map k e) ⊔ elemKillingMaps (1 - ι.map k e) := by
  ext D f
  change (ι.map (k ≫ f.down) e = 0 ∨ ι.map (k ≫ f.down) (1 - e) = 0) ↔
    (ι.map f.down (ι.map k e) = 0 ∨ ι.map f.down (1 - ι.map k e) = 0)
  simp [Functor.map_comp]

lemma HasPartitions.eq_zero_of_zero_ring (hF : HasPartitions ι F)
    (hz : ∀ B : C, Y.obj B → (0 : ι.obj B) = 1) (n : ℕ) (x : H (freeAb.obj Y) F n) : x = 0 := by
  have htriv (B : C) (y : Y.obj B) : Subsingleton (F.obj B) := by
    have : Subsingleton (ι.obj B) := subsingleton_of_zero_eq_one (hz B y)
    have h := hF.bijective_prod (𝟙 B) (𝟙 B)
      ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨c, hc⟩ := h.2 (F.map (𝟙 B) a, F.map (𝟙 B) b)
    have h1 := congrArg Prod.fst hc
    have h2 := congrArg Prod.snd hc
    simp only [Functor.map_id_apply] at h1 h2
    exact h1.symm.trans h2
  have h0 := H.push_bijective_of_points (Y := Y) (0 : F ⟶ F) (fun B y ↦
    have := htriv B y
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun c ↦ ⟨0, Subsingleton.elim _ _⟩⟩) n
  refine h0.injective ?_
  have hz0 : ∀ z : H (freeAb.obj Y) F n, H.push (freeAb.obj Y) (0 : F ⟶ F) n z = 0 := fun z ↦
    DFunLike.congr_fun (map_zero (H.pushHom (freeAb.obj Y) F n)) z
  rw [hz0, hz0]

/-- An idempotent splits the ring: `x ↦ (π x, ρ x)` is bijective. -/
lemma bijective_map_prod_map_of_idempotent {B E : C} {π : A ⟶ B} {ρ : A ⟶ E}
    (he : IsIdempotentElem e) (π0 : ι.map π e = 0) (πs : Surjective (ι.map π))
    (πk : RingHom.ker (ι.map π).hom ≤ Ideal.span {e}) (ρ0 : ι.map ρ (1 - e) = 0)
    (ρs : Surjective (ι.map ρ)) (ρk : RingHom.ker (ι.map ρ).hom ≤ Ideal.span {1 - e}) :
    Bijective fun x : ι.obj A ↦ (ι.map π x, ι.map ρ x) := by
  have hee : e * e = e := he
  have ρ1 : ι.map ρ e = 1 := by
    rw [map_sub, map_one, sub_eq_zero] at ρ0
    exact ρ0.symm
  constructor
  · intro x y hxy
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 (πk (show x - y ∈ RingHom.ker (ι.map π).hom by
      change ι.map π (x - y) = 0
      rw [map_sub, sub_eq_zero]; exact congrArg Prod.fst hxy))
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (ρk (show x - y ∈ RingHom.ker (ι.map ρ).hom by
      change ι.map ρ (x - y) = 0
      rw [map_sub, sub_eq_zero]; exact congrArg Prod.snd hxy))
    -- `d = e a = (1 - e) b` so `d = e d = e (1 - e) b = 0`
    have : x - y = 0 := by
      linear_combination (1 - e) * ha + e * hb + (a - b) * hee
    exact sub_eq_zero.1 this
  · rintro ⟨b, c⟩
    obtain ⟨x, rfl⟩ := πs b
    obtain ⟨z, rfl⟩ := ρs c
    refine ⟨(1 - e) * x + e * z, Prod.ext ?_ ?_⟩
    · simp [π0]
    · simp [ρ1]

/-- The two pieces of an idempotent form a dense set of maps out of `A`. -/
lemma HasPartitions.isCohomDense_partition (hF : HasPartitions ι F) (e : ι.obj A)
    (he : IsIdempotentElem e) :
    IsCohomDense F (elemKillingMaps e ⊔ elemKillingMaps (1 - e)) := by
  sorry -- by `preimage_pointMap_elemKillingMaps_sup` it suffices at `h_A`; the pieces are
  -- `h_B`, `h_E` (the quotients), their intersection lives over zero rings, so Mayer–Vietoris
  -- and `hF.bijective_prod` give `H⁰ = F(B) × F(E) = F(A)` and vanishing above

/-- Zariski descent: the elements `a` for which `U ∪ {a = 0}` is dense form an ideal; idempotents
show it lies in no maximal ideal. -/
lemma HasPartitions.hasZariskiDescent (hF : HasPartitions ι F) {κ : C ⥤ CommRingCat.{0}}
    (η : ι ⟶ κ) (hη : ∀ (A : C) (x : ι.obj A), η.app A x = 0 → x = 0)
    (hc : ∀ A : C, IsComparableRing fun x : ι.obj A ↦ η.app A x) :
    HasZariskiDescent κ F := by
  intro Y U hU A y
  sorry -- with `I = {a ∈ κ(A) | {a = 0} ∪ U_y dense}` (an ideal by `IsCohomDense.inf`, `.mono`):
  -- `exists_dvd_idempotent_of_notMem` and `isCohomDense_partition` give `I = ⊤`, then cancel

end Partitions

/-! ## Equivalences over dense subfunctors -/

section DenseRestriction

variable {C : Type 1} [Category.{0, 1} C] {F : AbFunctor C} {Y X K : C ⥤ Type 1} {n : ℕ}
  {W : Subfunctor Y}

lemma H.map_map (u : X ⟶ Y) (v : Y ⟶ K) (x : H (freeAb.obj K) F n) :
    H.map F (freeAb.map u) n (H.map F (freeAb.map v) n x) =
      H.map F (freeAb.map (u ≫ v)) n x := by
  rw [Functor.map_comp, H.map_comp]

lemma IsCohomDense.isCohomEquiv_of_fromPreimage {u : X ⟶ Y} (hd : IsCohomDense F W)
    (h : IsCohomEquiv F (freeAb.map (W.fromPreimage u))) :
    IsCohomEquiv F (freeAb.map u) := by
  refine (hd.preimage u).isCohomEquiv.comp_iff.1 ?_
  have e : freeAb.map (W.preimage u).ι ≫ freeAb.map u =
      freeAb.map (W.fromPreimage u) ≫ freeAb.map W.ι := by
    rw [← Functor.map_comp, ← Functor.map_comp, W.fromPreimage_ι]
  rw [e]
  exact (h.comp_iff).2 hd.isCohomEquiv

end DenseRestriction

/-! ## Locally constant coefficients on test rings -/

section LocConstPartitions

/-- In a reduced ring an idempotent generates a radical ideal. -/
lemma IsTest.isRadical_span_idempotent {A : Type*} [CommRing A] (h : IsTest A) {e : A}
    (he : IsIdempotentElem e) : (Ideal.span {e}).IsRadical := by
  have := h.isReduced
  have hee : e * e = e := he
  rintro x ⟨n, hn⟩
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.1 hn
  -- `x (1 - e)` is nilpotent, hence zero
  have h0 : x * (1 - e) = 0 := by
    refine IsReduced.eq_zero _ ⟨n + 1, ?_⟩
    have h1 : (1 - e) * (1 - e) = 1 - e := by linear_combination hee
    have h2 : (1 - e) ^ (n + 1) = 1 - e := IsIdempotentElem.pow_succ_eq n h1
    rw [mul_pow, h2, pow_succ, ha]
    linear_combination (-a * x) * hee
  exact Ideal.mem_span_singleton.2 ⟨x, by linear_combination h0⟩

/-- Test rings split along idempotents, and step functions on a product are pairs. -/
lemma hasPartitions_locConstCoeff {Λ : AddCommGrpCat.{0}} :
    HasPartitions testIncl (locConstCoeff Λ) := by
  refine ⟨fun A e he _ ↦ ?_, fun {A B₁ B₂} π₁ π₂ h ↦ ?_⟩
  · have hq := A.property.quotient (A.property.isRadical_span_idempotent he)
    refine ⟨⟨CommRingCat.of (A.obj ⧸ Ideal.span {e}), hq⟩,
      ⟨CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {e}))⟩,
      Ideal.Quotient.mk_singleton_self e, fun B f hf ↦ ?_, Ideal.Quotient.mk_surjective,
      Ideal.mk_ker.le⟩
    have hker : ∀ a ∈ Ideal.span {e}, f.hom.hom a = 0 :=
      fun a ha ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker f.hom.hom)).2 hf ha
    refine ⟨⟨CommRingCat.ofHom (Ideal.Quotient.lift _ f.hom.hom hker)⟩, ?_, fun g hg ↦ ?_⟩
    · sorry -- `lift ∘ mk = f`
    · sorry -- `mk` is surjective, so `g` is determined by `g ∘ mk = f`
  · sorry -- `A ≅ B₁ × B₂` gives `A[Λ] ≅ B₁[Λ] × B₂[Λ]`, and being group-like with augmentation
    -- one is checked factor by factor

end LocConstPartitions

end New.Variety

end
