import Lib.Cohomology.Etale.BijectiveComparisons

/-!
# Products of cochain cohomology classes

Model. The tensor product of two rules of groups is formed object by object, and a map out of it is
a biadditive map of the value groups. `TotalH N F` is the group of finitely supported families
`(x₀, x₁, …)` with `xₙ ∈ Hⁿ(N, F)`; the product is the convolution
`(x · y)ₙ = ∑_{a+b=n} x_a · y_b` of the Yoneda products of `Etale.Basic`. The external product of
`x` and `y` is `(M ⊗ y) · (x ⊗ G)`, and all its naturality statements are moves of a map from one
factor of a product to the other.
-/

noncomputable section

namespace New.Variety

open CategoryTheory TensorProduct DirectSum Function

variable {C C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C']
  {M N N' F F' G G' K : AbFunctor C} {a b e n : ℕ}

/-! ### Kernels, object by object -/

/-- `A ↦ ker (g_A)`. -/
def abKer (g : M ⟶ N) : AbFunctor C where
  obj A := AddCommGrpCat.of (g.app A).hom.ker
  map {A B} f := AddCommGrpCat.ofHom
    (((M.map f).hom.comp (g.app A).hom.ker.subtype).codRestrict (g.app B).hom.ker fun x ↦ by
      have hx : g.app A x.1 = 0 := x.2
      change g.app B (M.map f x.1) = 0
      rw [NatTrans.naturality_apply, hx, map_zero])
  map_id A := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ Subtype.ext ?_)
    change M.map (𝟙 A) x.1 = x.1
    simp
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ Subtype.ext ?_)
    change M.map (f ≫ g) x.1 = M.map g (M.map f x.1)
    simp

def abKer.ι (g : M ⟶ N) : abKer g ⟶ M where
  app A := AddCommGrpCat.ofHom (g.app A).hom.ker.subtype

lemma abKer.shortExact (g : M ⟶ N) (h : ∀ A : C, Surjective (g.app A)) :
    IsShortExact (abKer.ι g) g where
  inj _ := Subtype.val_injective
  exact _ x := ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  surj := h

/-! ### The pointwise tensor product and flat rules -/

@[ext high]
lemma addCommGrp_tensor_hom_ext {A B X : AddCommGrpCat.{1}}
    {f g : AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ X}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ b) = g (a ⊗ₜ b)) :
    f = g := by
  refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun t ↦ ?_)
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul a b => exact h a b
  | add s t hs ht => rw [map_add, map_add, hs, ht]

/-- `a ⊗ b ↦ f a ⊗ g b`. -/
abbrev abTensorMap {A B A' B' : AddCommGrpCat.{1}} (f : A ⟶ B) (g : A' ⟶ B') :
    AddCommGrpCat.of (A ⊗[ℤ] A') ⟶ AddCommGrpCat.of (B ⊗[ℤ] B') :=
  AddCommGrpCat.ofHom (TensorProduct.map f.hom.toIntLinearMap g.hom.toIntLinearMap).toAddMonoidHom

/-- `A ↦ F(A) ⊗ G(A)`. -/
def abTensorObj (F G : AbFunctor C) : AbFunctor C where
  obj c := AddCommGrpCat.of (F.obj c ⊗[ℤ] G.obj c)
  map f := abTensorMap (F.map f) (G.map f)
  map_id c := addCommGrp_tensor_hom_ext fun a b ↦ by
    change F.map (𝟙 c) a ⊗ₜ[ℤ] G.map (𝟙 c) b = a ⊗ₜ[ℤ] b
    simp
  map_comp f g := addCommGrp_tensor_hom_ext fun a b ↦ by
    change F.map (f ≫ g) a ⊗ₜ[ℤ] G.map (f ≫ g) b =
      F.map g (F.map f a) ⊗ₜ[ℤ] G.map g (G.map f b)
    simp

/-- `β ⊗ γ`. -/
def abTensorHom (β : F ⟶ F') (γ : G ⟶ G') : abTensorObj F G ⟶ abTensorObj F' G' where
  app c := abTensorMap (β.app c) (γ.app c)
  naturality c c' f := addCommGrp_tensor_hom_ext fun a b ↦ by
    change β.app c' (F.map f a) ⊗ₜ[ℤ] γ.app c' (G.map f b) =
      F'.map f (β.app c a) ⊗ₜ[ℤ] G'.map f (γ.app c b)
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply]

/-- The pointwise tensor product as a functor of two variables. -/
def abTensor : AbFunctor C ⥤ AbFunctor C ⥤ AbFunctor C where
  obj F :=
    { obj := fun G ↦ abTensorObj F G
      map := fun γ ↦ abTensorHom (𝟙 F) γ
      map_id := fun _ ↦ NatTrans.ext (funext fun _ ↦ addCommGrp_tensor_hom_ext fun _ _ ↦ rfl)
      map_comp := fun _ _ ↦
        NatTrans.ext (funext fun _ ↦ addCommGrp_tensor_hom_ext fun _ _ ↦ rfl) }
  map β :=
    { app := fun G ↦ abTensorHom β (𝟙 G)
      naturality := fun _ _ _ ↦
        NatTrans.ext (funext fun _ ↦ addCommGrp_tensor_hom_ext fun _ _ ↦ rfl) }
  map_id _ := NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    addCommGrp_tensor_hom_ext fun _ _ ↦ rfl))
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    addCommGrp_tensor_hom_ext fun _ _ ↦ rfl))

/-- Maps out of `F ⊗ G` are determined by the pure tensors at each object. -/
lemma abTensor_hom_ext {H' : AbFunctor C} {f g : (abTensor.obj F).obj G ⟶ H'}
    (h_tmul : ∀ (c : C) (a : F.obj c) (b : G.obj c), f.app c (a ⊗ₜ b) = g.app c (a ⊗ₜ b)) :
    f = g :=
  NatTrans.ext (funext fun c ↦ addCommGrp_tensor_hom_ext (h_tmul c))

/-- Every value of `F` is a flat `ℤ`-module. -/
class HasFlatValues (F : AbFunctor C) : Prop where
  flat (c : C) : Module.Flat ℤ (F.obj c)

instance (φ : C' ⥤ C) [HasFlatValues F] : HasFlatValues (C := C') (φ ⋙ F) :=
  ⟨fun c ↦ HasFlatValues.flat (F := F) (φ.obj c)⟩

private lemma subsingleton_tensor_of (A B : Type 1) [AddCommGroup A] [AddCommGroup B]
    (h : (∀ a : A, a = 0) ∨ ∀ b : B, b = 0) : Subsingleton (A ⊗[ℤ] B) := by
  have h0 (t : A ⊗[ℤ] B) : t = 0 := by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      rcases h with h | h
      · rw [h a, TensorProduct.zero_tmul]
      · rw [h b, TensorProduct.tmul_zero]
    | add s t hs ht => rw [hs, ht, add_zero]
  exact ⟨fun s t ↦ (h0 s).trans (h0 t).symm⟩

/-- Tensoring with a flat rule keeps short exact sequences (injectivity is flatness; the rest is
right exactness). -/
instance (F : AbFunctor C) [HasFlatValues F] : IsExactFunctor (abTensor.obj F) where
  zero N h c := subsingleton_tensor_of (F.obj c) (N.obj c)
    (Or.inr fun b ↦ (h c).elim b 0)
  short α β h :=
    { inj := fun c ↦ by
        have := HasFlatValues.flat (F := F) c
        exact Module.Flat.lTensor_preserves_injective_linearMap (M := F.obj c)
          (α.app c).hom.toIntLinearMap (h.inj c)
      exact := fun c ↦ lTensor_exact (F.obj c) (f := (α.app c).hom.toIntLinearMap)
        (g := (β.app c).hom.toIntLinearMap) (h.exact c) (h.surj c)
      surj := fun c ↦ LinearMap.lTensor_surjective (F.obj c)
        (g := (β.app c).hom.toIntLinearMap) (h.surj c) }

instance (F : AbFunctor C) [HasFlatValues F] : IsExactFunctor (abTensor.flip.obj F) where
  zero N h c := subsingleton_tensor_of (N.obj c) (F.obj c)
    (Or.inl fun a ↦ (h c).elim a 0)
  short α β h :=
    { inj := fun c ↦ by
        have := HasFlatValues.flat (F := F) c
        exact Module.Flat.rTensor_preserves_injective_linearMap (M := F.obj c)
          (α.app c).hom.toIntLinearMap (h.inj c)
      exact := fun c ↦ rTensor_exact (F.obj c) (f := (α.app c).hom.toIntLinearMap)
        (g := (β.app c).hom.toIntLinearMap) (h.exact c) (h.surj c)
      surj := fun c ↦ LinearMap.rTensor_surjective (F.obj c)
        (g := (β.app c).hom.toIntLinearMap) (h.surj c) }

instance (F : AbFunctor C) [HasFlatValues F] : (abTensor.obj F).Additive :=
  IsExactFunctor.additive _

instance (F : AbFunctor C) [HasFlatValues F] : (abTensor.flip.obj F).Additive :=
  IsExactFunctor.additive _

/-! ### Total cohomology and the Yoneda product -/

/-- The sum of two classes, as a named constant. -/
@[reducible]
def H.add (x y : H N F a) : H N F a := x + y

/-- The abelian group structure of `Hᵃ(N, F)` (already an instance in `Etale.Basic`). -/
abbrev addCommGroupH : AddCommGroup (H N F a) := inferInstance

/-- Finitely supported families of classes, one in each degree. -/
abbrev TotalH (N F : AbFunctor C) : Type 1 := DirectSum ℕ fun n ↦ H N F n

/-- A class of degree `n` as the family concentrated in degree `n`. -/
abbrev H.toTotalH (x : H N F n) : TotalH N F := DirectSum.of (fun m ↦ H N F m) n x

/-- The convolution product: `x_a · y_b` lands in degree `a + b`. -/
@[irreducible]
def TotalH.comp : TotalH M N →+ TotalH N F →+ TotalH M F :=
  toAddMonoid fun a ↦ AddMonoidHom.flip <| toAddMonoid fun b ↦ AddMonoidHom.flip <|
    (H.yonedaHom (rfl : a + b = a + b)).compr₂ (DirectSum.of (fun m ↦ H M F m) (a + b))

/-- `comp` as the biadditive extension of the Yoneda products in each pair of degrees. -/
lemma TotalH.comp_def :
    (TotalH.comp : TotalH M N →+ TotalH N F →+ TotalH M F) =
      toAddMonoid fun a ↦ AddMonoidHom.flip <| toAddMonoid fun b ↦ AddMonoidHom.flip <|
        (H.yonedaHom (rfl : a + b = a + b)).compr₂ (DirectSum.of (fun m ↦ H M F m) (a + b)) := by
  unfold TotalH.comp
  rfl

/-- On families concentrated in one degree the product is the Yoneda product. -/
lemma TotalH.comp_of (x : H M N a) (y : H N F b) (h : a + b = n) :
    TotalH.comp x.toTotalH y.toTotalH = (H.yoneda x y h).toTotalH := by
  subst h
  rw [TotalH.comp_def]
  simp only [H.toTotalH, toAddMonoid_of, AddMonoidHom.flip_apply]
  rfl

namespace TotalH

section Exact

variable (Φ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ]

/-- An exact functor applied degree by degree. -/
def map : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F) :=
  DirectSum.map fun a ↦ H.mapExactFunctorHom Φ N F a

lemma map_def :
    (map Φ : TotalH N F →+ TotalH (Φ.obj N) (Φ.obj F)) =
      DirectSum.map fun a ↦ H.mapExactFunctorHom Φ N F a := rfl

@[simp]
lemma map_of (x : H N F a) :
    map Φ (DirectSum.of (fun m ↦ H N F m) a x) = (x.mapExactFunctor Φ).toTotalH :=
  DirectSum.map_of _ _ _

lemma map_map {A : Type 1} [Category.{0, 1} A] (Θ : AbFunctor C' ⥤ AbFunctor A)
    [IsExactFunctor Θ] (x : TotalH N F) : map Θ (map Φ x) = map (Φ ⋙ Θ) x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of a x =>
    rw [map_of, map_of, map_of]
    exact congrArg H.toTotalH (H.mapExactFunctor_mapExactFunctor Φ Θ x)

/-- `x ↦ Φx · u`. -/
def mapThenComp {K : AbFunctor C'} (u : TotalH (Φ.obj F) K) :
    TotalH N F →+ TotalH (Φ.obj N) K :=
  (comp.flip u).comp (map (N := N) Φ)

end Exact

variable {x : TotalH M N} {y : TotalH N F}

lemma comp_assoc (x : TotalH M N) (y : TotalH N F) (z : TotalH F G) :
    comp (comp x y) z = comp x (comp y z) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, AddMonoidHom.add_apply, hy, hy']
    | of b y =>
      induction z using DirectSum.induction_on with
      | zero => simp
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | of c z =>
        rw [comp_of x y rfl, comp_of y z rfl, comp_of (H.yoneda x y rfl) z rfl,
          comp_of x (H.yoneda y z rfl) (add_assoc a b c).symm]
        exact congrArg H.toTotalH (H.yoneda_assoc x y z rfl rfl rfl)

/-- A map `N ⟶ F` in degree zero. -/
abbrev homClass (f : N ⟶ F) : TotalH N F := (H.mk₀ f).toTotalH

/-- Precomposition with `f`. -/
abbrev pullbackAlong (f : N ⟶ F) : TotalH F G →+ TotalH N G := comp (homClass f)

lemma pullbackAlong_of (f : N ⟶ F) (x : H F G n) :
    pullbackAlong f x.toTotalH = (H.map G f n x).toTotalH := by
  change comp (H.mk₀ f).toTotalH x.toTotalH = _
  rw [comp_of (H.mk₀ f) x (Nat.zero_add n), H.mk₀_yoneda]

lemma of_comp_homClass (f : N ⟶ F) (x : H M N n) :
    comp x.toTotalH (homClass f) = (H.push M f n x).toTotalH := by
  change comp x.toTotalH (H.mk₀ f).toTotalH = _
  rw [comp_of x (H.mk₀ f) (Nat.add_zero n), H.yoneda_mk₀]

@[simp]
lemma comp_id (x : TotalH M N) : comp x (homClass (𝟙 N)) = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | of a x => exact (of_comp_homClass (𝟙 N) x).trans (congrArg H.toTotalH (H.push_id a x))

lemma pullbackAlong_eq_map (f : N ⟶ F) :
    (pullbackAlong f : TotalH F G →+ TotalH N G) = DirectSum.map fun n ↦ H.map G f n := by
  refine DirectSum.addHom_ext fun n x ↦ ?_
  rw [DirectSum.map_of]
  exact pullbackAlong_of f x

lemma pullbackAlong_id (x : TotalH M N) : pullbackAlong (𝟙 M) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, hx, hx']
  | of a x => exact (pullbackAlong_of (𝟙 M) x).trans (congrArg H.toTotalH (H.map_id a x))

lemma homClass_comp (f : N ⟶ F) (g : F ⟶ G) :
    homClass (f ≫ g) = comp (homClass f) (homClass g) :=
  ((of_comp_homClass g (H.mk₀ f)).trans (congrArg H.toTotalH (H.push_mk₀ f g))).symm

section Exact

variable (Φ : AbFunctor C ⥤ AbFunctor C') [IsExactFunctor Φ]

lemma map_homClass (f : N ⟶ F) : map Φ (homClass f) = homClass (Φ.map f) := by
  rw [map_of, H.mapExactFunctor_mk₀]

lemma map_comp (x : TotalH M N) (y : TotalH N F) :
    map Φ (comp x y) = comp (map Φ x) (map Φ y) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, AddMonoidHom.add_apply, hx, hx']
  | of a x =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | of b y =>
      rw [comp_of x y rfl, map_of, map_of, map_of,
        comp_of (x.mapExactFunctor Φ) (y.mapExactFunctor Φ) rfl]
      exact congrArg H.toTotalH (H.mapExactFunctor_comp Φ x y rfl)

lemma map_pullbackAlong {f : G ⟶ M} (x : TotalH M N) :
    map Φ (pullbackAlong f x) = pullbackAlong (Φ.map f) (map Φ x) :=
  (map_comp Φ _ _).trans (by rw [map_homClass])

lemma map_extClass {F₁ F₂ F₃ : AbFunctor C} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) :
    map Φ h.extClass.toTotalH = (h.map_of_exact Φ).extClass.toTotalH := by
  rw [map_of, H.mapExactFunctor_extClass]

/-- `Φ(x · y) · u = Φx · (Φy · u)`. -/
lemma map_comp_assoc (x : TotalH M N) (y : TotalH N F) {K : AbFunctor C'}
    (u : TotalH (Φ.obj F) K) :
    comp (map Φ (comp x y)) u = comp (map Φ x) (comp (map Φ y) u) := by
  rw [map_comp, comp_assoc]

lemma mapThenComp_comp {K : AbFunctor C'} {z : TotalH (Φ.obj M) (Φ.obj N)}
    {u : TotalH (Φ.obj F) K} (h : map Φ x = z) :
    mapThenComp Φ u (comp x y) = comp z (mapThenComp Φ u y) := by
  subst h
  exact map_comp_assoc Φ x y u

end Exact

lemma map_id (x : TotalH N F) : map (𝟭 (AbFunctor C)) x = x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of a x =>
    rw [map_of]
    exact congrArg H.toTotalH (H.mapExactFunctor_id x)

/-- A map of exact functors moves from one side of a class to the other. -/
lemma naturality {Φ Ψ : AbFunctor C ⥤ AbFunctor C'} [IsExactFunctor Φ] [IsExactFunctor Ψ]
    (η : Φ ⟶ Ψ) (x : TotalH N F) :
    comp (map Φ x) (homClass (η.app F)) = pullbackAlong (η.app N) (map Ψ x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, AddMonoidHom.add_apply, hx, hy]
  | of n x =>
    rw [map_of, map_of, of_comp_homClass, pullbackAlong_of]
    exact congrArg H.toTotalH (H.mapExactFunctor_naturality Φ η x)

/-- A scalar acting on the coefficients is the product with its action map. -/
lemma smul_eq_comp {R : Type*} [Ring R] [CoeffAction R F] (r : R) (y : TotalH N F) :
    r • y = comp y (homClass (End.asHom (CoeffAction.act (F := F) r))) := by
  induction y using DirectSum.induction_on with
  | zero => simp
  | add y y' hy hy' => simp only [smul_add, map_add, AddMonoidHom.add_apply, hy, hy']
  | of a y =>
    rw [show r • DirectSum.of (fun m ↦ H N F m) a y = DirectSum.of (fun m ↦ H N F m) a (r • y)
      from (map_smul (DirectSum.lof R ℕ (fun m ↦ H N F m) a) r y).symm, of_comp_homClass]
    rfl

lemma comp_smul {R : Type*} [Ring R] [CoeffAction R F] (x : TotalH M N) (r : R)
    (y : TotalH N F) : comp x (r • y) = r • comp x y := by
  rw [smul_eq_comp r y, smul_eq_comp r (comp x y), comp_assoc]

lemma comp_assoc_of_eq {z : TotalH M F} (h : comp x y = z) (u : TotalH F G) :
    comp x (comp y u) = comp z u := by
  rw [← h, comp_assoc]

lemma pullbackAlong_pullbackAlong (f : N ⟶ F) (g : F ⟶ G) (u : TotalH G G') :
    pullbackAlong f (pullbackAlong g u) = pullbackAlong (f ≫ g) u :=
  comp_assoc_of_eq (homClass_comp f g).symm u

lemma comp_assoc_of_sq {z : TotalH M N'} {w : TotalH N' F} (h : comp x y = comp z w)
    (u : TotalH F G) :
    comp x (comp y u) = comp z (comp w u) := by
  rw [← comp_assoc, h, comp_assoc]

/-! ### The exact triangle and representable rules -/

/-- Exactness of total groups can be tested on the homogeneous parts. -/
lemma exact_precomp {ξ : H M N e} {ζ : H G M b}
    (h_ker : ∀ {n : ℕ} {y : H M F n}, (∀ (m : ℕ) (hm : b + n = m), H.yoneda ζ y hm = 0) →
      y = 0 ∨ ∃ (a : ℕ) (ha : e + a = n) (x : H N F a), H.yoneda ξ x ha = y)
    (h_comp : H.yoneda ζ ξ rfl = 0) :
    Exact (comp (F := F) ξ.toTotalH) (comp ζ.toTotalH) := by
  classical
  have h_zero (x : TotalH N F) : comp ζ.toTotalH (comp ξ.toTotalH x) = 0 := by
    have h : comp ζ.toTotalH ξ.toTotalH = 0 := by
      rw [comp_of ζ ξ rfl, h_comp]
      exact _root_.map_zero _
    rw [← comp_assoc, h, _root_.map_zero, AddMonoidHom.zero_apply]
  -- the component of `ζ · z` in degree `b + n` is `ζ · zₙ`
  have h_part (n : ℕ) (z : TotalH M F) : (comp ζ.toTotalH z) (b + n) = H.yoneda ζ (z n) rfl := by
    induction z using DirectSum.induction_on with
    | zero =>
      rw [_root_.map_zero]
      exact (_root_.map_zero (H.yonedaHom (rfl : b + n = b + n) ζ)).symm
    | add z w hz hw =>
      rw [_root_.map_add, DirectSum.add_apply, DirectSum.add_apply, hz, hw, H.yoneda_add]
    | of i w =>
      rw [comp_of ζ w rfl]
      by_cases hi : i = n
      · subst hi
        simp only [H.toTotalH, DirectSum.of_eq_same]
      · rw [H.toTotalH, DirectSum.of_eq_of_ne _ _ _ (by omega : b + n ≠ b + i),
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hi)]
        exact (_root_.map_zero (H.yonedaHom (rfl : b + n = b + n) ζ)).symm
  refine fun y ↦ ⟨fun hy ↦ ?_, by rintro ⟨x, rfl⟩; exact h_zero x⟩
  have hmem (n : ℕ) : (DirectSum.of (fun m ↦ H M F m) n (y n)) ∈ (comp (F := F) ξ.toTotalH).range := by
    have hn : ∀ (m : ℕ) (hm : b + n = m), H.yoneda ζ (y n) hm = 0 := by
      rintro _ rfl
      rw [← h_part, hy, DirectSum.zero_apply]
    rcases h_ker hn with h0 | ⟨a, ha, x, hx⟩
    · rw [h0, _root_.map_zero]
      exact zero_mem _
    · exact ⟨x.toTotalH, by rw [comp_of ξ x ha, hx]⟩
  have : y ∈ (comp (F := F) ξ.toTotalH).range := by
    rw [← DirectSum.sum_support_of y]
    exact sum_mem fun n _ ↦ hmem n
  exact this

/-- The long exact sequence in the source, as an exact triangle of total groups. -/
lemma exact_triangle {X₁ X₂ X₃ : AbFunctor C} {α : X₁ ⟶ X₂} {β : X₂ ⟶ X₃}
    (h : IsShortExact α β) (F : AbFunctor C) :
    Exact (pullbackAlong (G := F) β) (pullbackAlong α) ∧
    Exact (pullbackAlong (G := F) α) (comp h.extClass.toTotalH) ∧
    Exact (comp (F := F) h.extClass.toTotalH) (pullbackAlong β) := by
  let L := LongExactSeq.contravariant h F
  have h₁ : H.yoneda (H.mk₀ α) (H.mk₀ β) rfl = 0 := by
    refine (H.mk₀_yoneda α (H.mk₀ β)).trans ?_
    rw [H.map_mk₀, h.comp_eq_zero, _root_.map_zero]
  have h₂ : H.yoneda h.extClass (H.mk₀ α) rfl = 0 := by
    refine (H.yoneda_mk₀ h.extClass α).trans ?_
    exact ((H.coeffSeq h X₃).exact_delta_f 0).apply_apply_eq_zero _
  have h₃ : H.yoneda (H.mk₀ β) h.extClass rfl = 0 := by
    have e : H.map X₁ β 1 h.extClass = 0 := by
      have hz : H.map X₃ β 0 (H.mk₀ (𝟙 X₃)) = H.push X₂ β 0 (H.mk₀ (𝟙 X₂)) := by
        rw [H.map_mk₀, H.push_mk₀, Category.comp_id, Category.id_comp]
      rw [IsShortExact.extClass, H.map_delta, hz]
      exact ((H.coeffSeq h X₂).exact_g_delta 0).apply_apply_eq_zero _
    exact (H.mk₀_yoneda β h.extClass).trans e
  refine ⟨exact_precomp (ξ := H.mk₀ β) (ζ := H.mk₀ α) (fun {n y} hy ↦ ?_) h₁,
    exact_precomp (ξ := H.mk₀ α) (ζ := h.extClass) (fun {n y} hy ↦ ?_) h₂,
    exact_precomp (ξ := h.extClass) (ζ := H.mk₀ β) (fun {n y} hy ↦ ?_) h₃⟩
  · have hα : H.map F α n y = 0 := (H.mk₀_yoneda α y).symm.trans (hy n (Nat.zero_add n))
    obtain ⟨x, hx⟩ := (L.exact_f_g n y).1 hα
    exact Or.inr ⟨n, Nat.zero_add n, x, (H.mk₀_yoneda β x).trans hx⟩
  · have hδ : H.deltaSource h F n y = 0 := by
      rw [H.deltaSource_eq, hy (n + 1) (Nat.add_comm 1 n), smul_zero]
    obtain ⟨x, hx⟩ := (L.exact_g_delta n y).1 hδ
    exact Or.inr ⟨n, Nat.zero_add n, x, (H.mk₀_yoneda α x).trans hx⟩
  · have hβ : H.map F β n y = 0 := (H.mk₀_yoneda β y).symm.trans (hy n (Nat.zero_add n))
    cases n with
    | zero => exact Or.inl (L.injective_f (hβ.trans (_root_.map_zero (L.f 0)).symm))
    | succ n =>
      obtain ⟨x, hx⟩ := (L.exact_delta_f n y).1 hβ
      refine Or.inr ⟨n, Nat.add_comm 1 n, (-1 : ℤ) ^ (n + 1) • x, ?_⟩
      rw [H.yoneda_zsmul, ← H.deltaSource_eq]
      exact hx

/-- `ℤ[h_c]` has cohomology in degree zero only. -/
lemma bijective_directSum_of_zero_reprBy (G : AbFunctor C) (c : C) :
    Bijective (DirectSum.of (fun n ↦ H (freeAb.obj (reprBy c)) G n) 0) := by
  refine ⟨DirectSum.of_injective (β := fun n ↦ H (freeAb.obj (reprBy c)) G n) 0, fun x ↦
    ⟨x 0, DirectSum.ext fun n ↦ ?_⟩⟩
  cases n with
  | zero => exact DirectSum.of_eq_same _ _
  | succ n => exact (H.subsingleton_repr c G n).elim _ _

/-- `G(c) ≃` total cohomology of `ℤ[h_c]` with values in `G`. -/
def sectionEquiv (G : AbFunctor C) (c : C) : G.obj c ≃+ TotalH (freeAb.obj (reprBy c)) G :=
  (homReprEquiv c G).symm.trans
    (H.homEquiv₀.symm.trans
      (AddEquiv.ofBijective _ (bijective_directSum_of_zero_reprBy G c)))

end TotalH

lemma IsCohomEquiv.bijective_pullbackAlong {f : N ⟶ F} (h : IsCohomEquiv G f) :
    Bijective (TotalH.pullbackAlong (G := G) f) := by
  rw [TotalH.pullbackAlong_eq_map]
  exact ⟨(DirectSum.map_injective _).2 fun n ↦ (h n).injective,
    (DirectSum.map_surjective _).2 fun n ↦ (h n).surjective⟩

/-! ### External products -/

open TotalH

/-- `(M ⊗ y) · (x ⊗ G)`. -/
def TotalH.cup [HasFlatValues M] [HasFlatValues G] (x : TotalH M F) (y : TotalH N G) :
    TotalH ((abTensor.obj M).obj N) ((abTensor.obj F).obj G) :=
  TotalH.comp (F := (abTensor.obj F).obj G) (TotalH.map (abTensor.obj M) y)
    (TotalH.map (abTensor.flip.obj G) x)

lemma TotalH.cup_comp_homClass_left [HasFlatValues M] [HasFlatValues G] (x : TotalH M F)
    (y : TotalH N G) (β : F ⟶ F') :
    TotalH.cup (TotalH.comp x (homClass β)) y =
      TotalH.comp (TotalH.cup x y) (homClass ((abTensor.map β).app G)) := by
  unfold TotalH.cup
  rw [TotalH.map_comp, map_homClass, ← TotalH.comp_assoc]
  rfl

lemma TotalH.cup_comp_homClass_right [HasFlatValues M] [HasFlatValues G] [HasFlatValues G']
    (x : TotalH M F) (y : TotalH N G) (γ : G ⟶ G') :
    TotalH.cup x (TotalH.comp y (homClass γ)) =
      TotalH.comp (TotalH.cup x y) (homClass ((abTensor.obj F).map γ)) := by
  have hn := naturality (abTensor.flip.map γ) x
  unfold TotalH.cup
  rw [map_comp_assoc, map_homClass, TotalH.comp_assoc]
  exact congrArg (TotalH.comp (TotalH.map (abTensor.obj M) y)) hn.symm

/-- The external product followed by a pairing `μ : F ⊗ G ⟶ K`. -/
def cup [HasFlatValues M] [HasFlatValues G] (μ : (abTensor.obj F).obj G ⟶ K) (x : H M F a)
    (y : H N G b) (h : b + a = n) : H ((abTensor.obj M).obj N) K n :=
  H.push ((abTensor.obj M).obj N) μ n
    (H.yoneda (G := (abTensor.obj F).obj G) (y.mapExactFunctor (abTensor.obj M))
      (x.mapExactFunctor (abTensor.flip.obj G)) h)

lemma TotalH.cup_of [HasFlatValues M] [HasFlatValues G] (μ : (abTensor.obj F).obj G ⟶ K)
    (x : H M F a) (y : H N G b) (h : b + a = n) :
    TotalH.comp (TotalH.cup x.toTotalH y.toTotalH) (homClass μ) =
      (Variety.cup μ x y h).toTotalH := by
  unfold TotalH.cup
  rw [map_of, map_of, comp_of _ _ h, of_comp_homClass]
  rfl

/-- Pushing the arguments of a product forward. -/
lemma push_cup {F₂ G₂ K₂ : AbFunctor C} [HasFlatValues M] [HasFlatValues G] [HasFlatValues G₂]
    (μ : (abTensor.obj F).obj G ⟶ K) (μ₂ : (abTensor.obj F₂).obj G₂ ⟶ K₂) (β : F ⟶ F₂)
    (γ : G ⟶ G₂) (ρ : K ⟶ K₂)
    (hμ : (abTensor.map β).app G ≫ (abTensor.obj F₂).map γ ≫ μ₂ = μ ≫ ρ)
    (x : H M F a) (y : H N G b) (h : b + a = n) :
    H.push _ ρ n (cup μ x y h) = cup μ₂ (H.push M β a x) (H.push N γ b y) h := by
  unfold cup
  rw [← H.push_comp, ← hμ, H.push_comp, H.push_comp]
  congr 1
  rw [H.mapExactFunctor_push (abTensor.obj M) γ y, H.push_yoneda]
  -- `γ` passes the class of `x` by naturality
  have hn : H.push _ ((abTensor.obj F₂).map γ) a
        ((H.push M β a x).mapExactFunctor (abTensor.flip.obj G)) =
      H.map _ ((abTensor.obj M).map γ) a
        ((H.push M β a x).mapExactFunctor (abTensor.flip.obj G₂)) :=
    H.mapExactFunctor_naturality (abTensor.flip.obj G) (abTensor.flip.map γ) (H.push M β a x)
  rw [← hn, H.mapExactFunctor_push (abTensor.flip.obj G) β x, ← H.yoneda_push, ← H.yoneda_push]
  rfl

/-- The product is natural in both arguments. -/
lemma cup_map {a b n : ℕ} [HasFlatValues M] [HasFlatValues G] (μ : (abTensor.obj F).obj G ⟶ K)
    (x : H M F a) (y : H N G b) {M' : AbFunctor C} [HasFlatValues M'] (hn : b + a = n)
    (α : M' ⟶ M) (β : N' ⟶ N) {L : AbFunctor C} {γ : L ⟶ (abTensor.obj M).obj N}
    {γ' : L ⟶ (abTensor.obj M').obj N'}
    (h : γ' ≫ (abTensor.map α).app N' ≫ (abTensor.obj M).map β = γ) :
    H.map K γ n (cup μ x y hn) =
      H.map K γ' n (cup μ (H.map F α a x) (H.map G β b y) hn) := by
  subst h
  rw [H.map_comp, H.map_comp]
  congr 1
  unfold cup
  rw [H.map_push, H.map_push]
  congr 1
  have h_nat : H.push _ ((abTensor.map α).app G) b
        ((H.map G β b y).mapExactFunctor (abTensor.obj M')) =
      H.map _ ((abTensor.map α).app N') b
        ((H.map G β b y).mapExactFunctor (abTensor.obj M)) :=
    H.mapExactFunctor_naturality (abTensor.obj M') (abTensor.map α) (H.map G β b y)
  rw [H.map_yoneda, H.map_yoneda, H.mapExactFunctor_map (abTensor.flip.obj G) α x]
  refine Eq.trans ?_ (H.push_yoneda ((abTensor.map α).app G)
    ((H.map G β b y).mapExactFunctor (abTensor.obj M'))
    (x.mapExactFunctor (abTensor.flip.obj G)) hn)
  rw [h_nat, H.mapExactFunctor_map (abTensor.obj M) β y]

/-! ### Comparisons -/

variable {F' : AbFunctor C'} {c : Comparison F F'}

/-- If `y = c^* x` and `σ` is a natural change of tests under `φ` compatible with `s`, then
`φ^* y` pulled back along `α` is `s_* y`. -/
lemma TotalH.pull_twist {N : AbFunctor C} {N' : AbFunctor C'} {φ : C' ⥤ C'} {x : H N F n}
    {y : H N' F' n} {A : N' ⟶ c.functor ⋙ N} {s : F' ⟶ φ ⋙ F'} (h : y = c.pull A n x)
    (σ : c.functor ⟶ φ ⋙ c.functor) (α : N' ⟶ φ ⋙ N')
    (h_coeff : Functor.whiskerRight σ F ≫ φ.whiskerLeft c.coeffHom = c.coeffHom ≫ s)
    (h_space : α ≫ φ.whiskerLeft A = A ≫ Functor.whiskerRight σ N) :
    pullbackAlong α (map (restrictAlong φ) y.toTotalH) = TotalH.comp y.toTotalH (homClass s) := by
  rw [map_of, of_comp_homClass]
  refine (pullbackAlong_of α _).trans (congrArg H.toTotalH ?_)
  rw [H.mapExactFunctor_restrictAlong]
  -- `σ` moves from the coefficients to the space
  have h_move : H.push _ (Functor.whiskerRight σ F) n (H.restrict c.functor n x) =
      H.map _ (Functor.whiskerRight σ N) n (H.restrict (φ ⋙ c.functor) n x) := by
    have hn := H.mapExactFunctor_naturality (restrictAlong c.functor)
      (Ψ := restrictAlong (φ ⋙ c.functor))
      ((Functor.whiskeringLeft C' C AddCommGrpCat.{1}).map σ) x
    simp only [H.mapExactFunctor_restrictAlong] at hn
    exact hn
  change y = c.pull A n x at h
  have hy : y = H.map F' A n (H.push _ c.coeffHom n (H.restrict c.functor n x)) := h
  have hφ : H.restrict φ n y = H.map _ (φ.whiskerLeft A) n
      (H.push _ (φ.whiskerLeft c.coeffHom) n (H.restrict (φ ⋙ c.functor) n x)) := by
    rw [hy, ← H.restrict_map, ← H.restrict_push, H.restrict_restrict]
    rfl
  rw [hφ, ← H.map_comp, h_space, H.map_comp, H.map_push, ← h_move, ← H.push_comp, h_coeff,
    H.push_comp, H.map_push, ← hy]

/-- Comparisons commute with composition by a class on the source category. -/
lemma Comparison.pull_comp_restrictAlong {F : AbFunctor C} {a b n : ℕ} {A : Type 1}
    [Category.{0, 1} A] {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A} {F' : AbFunctor C'}
    {c : Comparison F F'} {η : Θ' ⟶ c.functor ⋙ Θ} (ξ : H N' N a)
    (x : H ((restrictAlong Θ).obj N) F b) (h : a + b = n) :
    TotalH.comp (ξ.mapExactFunctor (restrictAlong Θ')).toTotalH
        (c.pull (Functor.whiskerRight η N) b x).toTotalH =
      (c.pull (Functor.whiskerRight η N') n
        (H.yoneda (ξ.mapExactFunctor (restrictAlong Θ)) x h)).toTotalH := by
  refine (comp_of _ _ h).trans (congrArg H.toTotalH ?_)
  rw [Comparison.pull_apply, Comparison.pull_apply, H.mapExactFunctor_comp, H.yoneda_push,
    H.map_yoneda]
  have hn : H.push _ (Functor.whiskerRight η N) a (ξ.mapExactFunctor (restrictAlong Θ')) =
      H.map _ (Functor.whiskerRight η N') a
        ((ξ.mapExactFunctor (restrictAlong Θ)).mapExactFunctor (restrictAlong c.functor)) := by
    rw [H.mapExactFunctor_mapExactFunctor]
    exact H.mapExactFunctor_naturality (restrictAlong Θ')
      (Ψ := restrictAlong (c.functor ⋙ Θ))
      ((Functor.whiskeringLeft C' A AddCommGrpCat.{1}).map η) ξ
  rw [← hn]
  exact (H.push_yoneda _ _ _ h).symm

/-- Pull-back along a comparison respects products. -/
lemma Comparison.pull_cup {F : AbFunctor C} {a b n : ℕ} {A : Type 1} [Category.{0, 1} A]
    {N N' : AbFunctor A} {Θ : C ⥤ A} {Θ' : C' ⥤ A} {F' : AbFunctor C'} {c : Comparison F F'}
    {η : Θ' ⟶ c.functor ⋙ Θ} [HasFlatValues F] [HasFlatValues F'] [HasFlatValues N]
    {μ : (abTensor.obj F).obj F ⟶ F} {μ' : (abTensor.obj F').obj F' ⟶ F'}
    (hμ : (abTensor.map c.coeffHom).app (c.functor ⋙ F) ≫ (abTensor.obj F').map c.coeffHom ≫ μ' =
        c.functor.whiskerLeft μ ≫ c.coeffHom)
    (x : H (Θ ⋙ N) F a) (y : H (Θ ⋙ N') F b) (h : b + a = n) :
    c.pull (Functor.whiskerRight η ((abTensor.obj N).obj N')) n (cup μ x y h) =
      cup μ' (c.pull (Functor.whiskerRight η N) a x) (c.pull (Functor.whiskerRight η N') b y) h := by
  simp only [Comparison.pull_apply]
  -- restriction commutes with the product
  have h_res : (cup μ x y h).mapExactFunctor (restrictAlong c.functor) =
      cup (M := c.functor ⋙ Θ ⋙ N) (N := c.functor ⋙ Θ ⋙ N') (c.functor.whiskerLeft μ)
        (x.mapExactFunctor (restrictAlong c.functor))
        (y.mapExactFunctor (restrictAlong c.functor)) h := by
    unfold cup
    rw [H.mapExactFunctor_push, H.mapExactFunctor_comp, H.mapExactFunctor_mapExactFunctor,
      H.mapExactFunctor_mapExactFunctor, H.mapExactFunctor_mapExactFunctor,
      H.mapExactFunctor_mapExactFunctor]
    rfl
  have h_push : H.push _ c.coeffHom n ((cup μ x y h).mapExactFunctor (restrictAlong c.functor)) =
      cup μ' (H.push _ c.coeffHom a (x.mapExactFunctor (restrictAlong c.functor)))
        (H.push _ c.coeffHom b (y.mapExactFunctor (restrictAlong c.functor))) h := by
    rw [h_res]
    exact push_cup (c.functor.whiskerLeft μ) μ' c.coeffHom c.coeffHom c.coeffHom hμ _ _ h
  have h_eta : 𝟙 _ ≫ (abTensor.map (Functor.whiskerRight η N)).app (Θ' ⋙ N') ≫
      (abTensor.obj (c.functor ⋙ Θ ⋙ N)).map (Functor.whiskerRight η N') =
        Functor.whiskerRight η ((abTensor.obj N).obj N') :=
    abTensor_hom_ext fun _ _ _ ↦ rfl
  refine (congrArg (H.map F' _ n) h_push).trans ?_
  refine (cup_map μ' _ _ h (Functor.whiskerRight η N) (Functor.whiskerRight η N') h_eta).trans ?_
  exact H.map_id n _

end New.Variety

end
