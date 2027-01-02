import Mathlib
import Lib.Base
import Lib.General.Algebra.AbsIntegrallyClosed
import Lib.General.Algebra.LongExactSequences
import Lib.General.Geometry.GaloisCovers

/-!
# Cohomology of rules of points by explicit cochains

A space is a rule `Y` of points `Y(A)` over test objects `A`; coefficients are a rule `F` of abelian
groups. An `n`-cochain is a function of a string `A₀ → ⋯ → Aₙ` and an element of `N(A₀)`, with value
in `F(Aₙ)`; `d` is the alternating sum of the face operators. For a general coefficient source `N`
one takes the total complex of the two-step free presentation `0 → K_N → ℤ̄[N] → N → 0`.
`Hⁿ(N, F)` is cocycles modulo coboundaries. Locally constant functions `Spec A → Λ` are the
group-like elements of the group ring `A[Λ]`.
-/

noncomputable section

/-! ## Cochain complexes of abelian groups, long exact sequences and cones -/

namespace New.Variety

open Function

/-- A cochain complex `X⁰ → X¹ → ⋯`. -/
structure CochainCx.{t} where
  X : ℕ → Type t
  [grp : ∀ n, AddCommGroup (X n)]
  d (n : ℕ) : X n →+ X (n + 1)
  d_d (n : ℕ) (x : X n) : d (n + 1) (d n x) = 0

attribute [instance] CochainCx.grp

namespace CochainCx

universe t
variable (K L M : CochainCx.{t})

/-- Cocycles. -/
def Z (n : ℕ) : AddSubgroup (K.X n) := (K.d n).ker

/-- Coboundaries. -/
def B : (n : ℕ) → AddSubgroup (K.X n)
  | 0 => ⊥
  | n + 1 => (K.d n).range

/-- Cocycles modulo coboundaries. -/
def H (n : ℕ) : Type t := K.Z n ⧸ (K.B n).addSubgroupOf (K.Z n)

instance (n : ℕ) : AddCommGroup (K.H n) :=
  inferInstanceAs (AddCommGroup (K.Z n ⧸ (K.B n).addSubgroupOf (K.Z n)))

/-- The class of a cocycle. -/
def cls (n : ℕ) : K.Z n →+ K.H n := QuotientAddGroup.mk' ((K.B n).addSubgroupOf (K.Z n))

lemma cls_surjective (n : ℕ) : Surjective (K.cls n) := QuotientAddGroup.mk_surjective

lemma cls_eq_zero {n : ℕ} (z : K.Z n) : K.cls n z = 0 ↔ (z : K.X n) ∈ K.B n :=
  QuotientAddGroup.eq_zero_iff z

lemma cls_eq_cls {n : ℕ} (z w : K.Z n) : K.cls n z = K.cls n w ↔ (z : K.X n) - w ∈ K.B n := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]
  rfl

/-- A map of complexes. -/
structure Hom (K L : CochainCx.{t}) where
  f (n : ℕ) : K.X n →+ L.X n
  comm (n : ℕ) (x : K.X n) : f (n + 1) (K.d n x) = L.d n (f n x)

variable {K L M}

lemma Hom.ext' {φ ψ : Hom K L} (h : ∀ n x, φ.f n x = ψ.f n x) : φ = ψ := by
  obtain ⟨f, _⟩ := φ
  obtain ⟨g, _⟩ := ψ
  have : f = g := funext fun n ↦ DFunLike.ext _ _ (h n)
  subst this
  rfl

variable (K) in
def Hom.id : Hom K K := ⟨fun _ ↦ AddMonoidHom.id _, fun _ _ ↦ rfl⟩

def Hom.comp (ψ : Hom L M) (φ : Hom K L) : Hom K M :=
  ⟨fun n ↦ (ψ.f n).comp (φ.f n), fun n x ↦ by simp [φ.comm, ψ.comm]⟩

def Hom.mapZ (φ : Hom K L) (n : ℕ) : K.Z n →+ L.Z n :=
  ((φ.f n).comp (K.Z n).subtype).codRestrict (L.Z n) fun z ↦ by
    have hz : K.d n z = 0 := z.2
    change L.d n (φ.f n z) = 0
    rw [← φ.comm, hz, map_zero]

/-- The map on cohomology. -/
def Hom.mapH (φ : Hom K L) (n : ℕ) : K.H n →+ L.H n :=
  QuotientAddGroup.map ((K.B n).addSubgroupOf (K.Z n)) ((L.B n).addSubgroupOf (L.Z n)) (φ.mapZ n)
    fun z hz ↦ by
      change φ.f n z ∈ L.B n
      change (z : K.X n) ∈ K.B n at hz
      cases n with
      | zero =>
        have h0 : (z : K.X 0) = 0 := hz
        rw [h0, map_zero]
        exact zero_mem _
      | succ m =>
        obtain ⟨y, hy⟩ := hz
        exact ⟨φ.f m y, by rw [← φ.comm, hy]⟩

@[simp]
lemma Hom.mapH_cls (φ : Hom K L) (n : ℕ) (z : K.Z n) :
    φ.mapH n (K.cls n z) = L.cls n (φ.mapZ n z) := rfl

lemma Hom.mapH_id (n : ℕ) (x : K.H n) : (Hom.id K).mapH n x = x := by
  obtain ⟨z, rfl⟩ := K.cls_surjective n x
  rfl

lemma Hom.mapH_comp (ψ : Hom L M) (φ : Hom K L) (n : ℕ) (x : K.H n) :
    (ψ.comp φ).mapH n x = ψ.mapH n (φ.mapH n x) := by
  obtain ⟨z, rfl⟩ := K.cls_surjective n x
  rfl

/-- `0 → K → L → M → 0`, exact in every degree. -/
structure IsShortExact (i : Hom K L) (p : Hom L M) : Prop where
  inj (n : ℕ) : Injective (i.f n)
  exact (n : ℕ) : Function.Exact (i.f n) (p.f n)
  surj (n : ℕ) : Surjective (p.f n)

namespace IsShortExact

variable {i : Hom K L} {p : Hom L M} (h : IsShortExact i p)
include h

private lemma exists_lift {n : ℕ} (z : M.Z n) :
    ∃ (b : L.X n) (a : K.Z (n + 1)), p.f n b = z ∧ i.f (n + 1) a = L.d n b := by
  obtain ⟨b, hb⟩ := h.surj n z
  have hz : M.d n z = 0 := z.2
  obtain ⟨a, ha⟩ := (h.exact (n + 1) (L.d n b)).1 (by rw [p.comm, hb, hz])
  have hc : K.d (n + 1) a = 0 := h.inj (n + 2) (by rw [i.comm, ha, L.d_d, map_zero])
  exact ⟨b, ⟨a, hc⟩, hb, ha⟩

private def liftClass {n : ℕ} (z : M.Z n) : K.H (n + 1) :=
  K.cls (n + 1) (h.exists_lift z).choose_spec.choose

private lemma liftClass_eq {n : ℕ} (z : M.Z n) (b : L.X n) (a : K.Z (n + 1))
    (hb : p.f n b = z) (ha : i.f (n + 1) a = L.d n b) : h.liftClass z = K.cls (n + 1) a := by
  obtain ⟨hb₀, ha₀⟩ := (h.exists_lift z).choose_spec.choose_spec
  set b₀ := (h.exists_lift z).choose
  set a₀ := (h.exists_lift z).choose_spec.choose
  obtain ⟨k, hk⟩ := (h.exact n (b₀ - b)).1 (by rw [map_sub, hb, hb₀, sub_self])
  refine (K.cls_eq_cls a₀ a).2 ⟨k, h.inj (n + 1) ?_⟩
  rw [i.comm, hk, map_sub, map_sub, ha, ha₀]

/-- The connecting map: lift the cocycle, apply `d`, pull back. -/
def δ (n : ℕ) : M.H n →+ K.H (n + 1) :=
  QuotientAddGroup.lift ((M.B n).addSubgroupOf (M.Z n))
    (AddMonoidHom.mk' (h.liftClass (n := n)) fun z w ↦ by
      obtain ⟨b, a, hb, ha⟩ := h.exists_lift z
      obtain ⟨b', a', hb', ha'⟩ := h.exists_lift w
      rw [h.liftClass_eq z b a hb ha, h.liftClass_eq w b' a' hb' ha', ← map_add]
      exact h.liftClass_eq _ (b + b') (a + a') (by simp [hb, hb']) (by simp [ha, ha']))
    fun z hz ↦ by
      change (z : M.X n) ∈ M.B n at hz
      change h.liftClass z = 0
      obtain ⟨b, hb, hdb⟩ : ∃ b : L.X n, p.f n b = z ∧ L.d n b = 0 := by
        cases n with
        | zero =>
          have h0 : (z : M.X 0) = 0 := hz
          exact ⟨0, by simp [h0], map_zero _⟩
        | succ m =>
          obtain ⟨y, hy⟩ := hz
          obtain ⟨b, hb⟩ := h.surj m y
          exact ⟨L.d m b, by rw [p.comm, hb, hy], L.d_d m b⟩
      rw [h.liftClass_eq z b 0 hb (by simp [hdb]), map_zero]

lemma δ_eq {n : ℕ} (z : M.Z n) (b : L.X n) (a : K.Z (n + 1))
    (hb : p.f n b = z) (ha : i.f (n + 1) a = L.d n b) :
    h.δ n (M.cls n z) = K.cls (n + 1) a :=
  h.liftClass_eq z b a hb ha

lemma injective_zero : Injective (i.mapH 0) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨z, rfl⟩ := K.cls_surjective 0 x
  rw [i.mapH_cls, L.cls_eq_zero] at hx
  have h0 : i.f 0 z = 0 := hx
  rw [K.cls_eq_zero]
  exact h.inj 0 (by rw [h0, map_zero])

lemma exact_i_p (n : ℕ) : Function.Exact (i.mapH n) (p.mapH n) := by
  sorry -- chase: subtract `d` of a lift of the bounding cochain, then use exactness in degree `n`

lemma exact_p_δ (n : ℕ) : Function.Exact (p.mapH n) (h.δ n) := by
  sorry -- chase: if `a = d k` then `b - i k` is a cocycle over `z`

lemma exact_δ_i (n : ℕ) : Function.Exact (h.δ n) (i.mapH (n + 1)) := by
  sorry -- chase: `i a = d b` means `p b` is a cocycle whose image under `δ` is `a`

/-- The long exact sequence of a short exact sequence of complexes. -/
def longExactSeq : LongExactSeq.{t} where
  A := K.H
  B := L.H
  C := M.H
  f := i.mapH
  g := p.mapH
  δ := h.δ
  injective_f := h.injective_zero
  exact_f_g := h.exact_i_p
  exact_g_delta := h.exact_p_δ
  exact_delta_f := h.exact_δ_i

/-- Connecting maps are natural in maps of short exact sequences. -/
lemma δ_natural {K' L' M' : CochainCx.{t}} {i' : Hom K' L'} {p' : Hom L' M'}
    (h' : IsShortExact i' p') (a : Hom K K') (b : Hom L L') (c : Hom M M')
    (hi : ∀ n x, b.f n (i.f n x) = i'.f n (a.f n x))
    (hp : ∀ n x, c.f n (p.f n x) = p'.f n (b.f n x)) (n : ℕ) (x : M.H n) :
    a.mapH (n + 1) (h.δ n x) = h'.δ n (c.mapH n x) := by
  obtain ⟨z, rfl⟩ := M.cls_surjective n x
  obtain ⟨y, w, hy, hw⟩ := h.exists_lift z
  rw [h.δ_eq z y w hy hw, c.mapH_cls, a.mapH_cls]
  refine (h'.δ_eq _ (b.f n y) _ ?_ ?_).symm
  · rw [← hp, hy]; rfl
  · change i'.f (n + 1) (a.f (n + 1) w) = _
    rw [← hi, hw, b.comm]

end IsShortExact

/-! ### Mapping cones -/

section Cone

variable {P Q P' Q' : CochainCx.{t}}

def ConeX (P Q : CochainCx.{t}) : ℕ → Type t
  | 0 => P.X 0
  | n + 1 => P.X (n + 1) × Q.X n

instance (P Q : CochainCx.{t}) : ∀ n, AddCommGroup (ConeX P Q n)
  | 0 => inferInstanceAs (AddCommGroup (P.X 0))
  | n + 1 => inferInstanceAs (AddCommGroup (P.X (n + 1) × Q.X n))

def coneD (q : Hom P Q) : (n : ℕ) → ConeX P Q n →+ ConeX P Q (n + 1)
  | 0 => (P.d 0).prod (q.f 0)
  | n + 1 => AddMonoidHom.prod ((P.d (n + 1)).comp (AddMonoidHom.fst _ _))
      ((q.f (n + 1)).comp (AddMonoidHom.fst _ _) - (Q.d n).comp (AddMonoidHom.snd _ _))

/-- The total complex of `q : P → Q`: `d (c, e) = (d c, q c - d e)`. -/
def cone (q : Hom P Q) : CochainCx.{t} where
  X := ConeX P Q
  d := coneD q
  d_d n x := by
    cases n with
    | zero =>
      refine Prod.ext (P.d_d 0 x) ?_
      change q.f 1 (P.d 0 x) - Q.d 0 (q.f 0 x) = 0
      exact sub_eq_zero.2 (q.comm 0 x)
    | succ n =>
      refine Prod.ext (P.d_d (n + 1) x.1) ?_
      change q.f (n + 2) (P.d (n + 1) x.1) - Q.d (n + 1) (q.f (n + 1) x.1 - Q.d n x.2) = 0
      rw [q.comm, map_sub, Q.d_d, sub_zero, sub_self]

def coneMapX (a : Hom P P') (b : Hom Q Q') : (n : ℕ) → ConeX P Q n →+ ConeX P' Q' n
  | 0 => a.f 0
  | n + 1 => (a.f (n + 1)).prodMap (b.f n)

def coneMap {q : Hom P Q} {q' : Hom P' Q'} (a : Hom P P') (b : Hom Q Q')
    (hq : ∀ n x, b.f n (q.f n x) = q'.f n (a.f n x)) : Hom (cone q) (cone q') where
  f := coneMapX a b
  comm n x := by
    cases n with
    | zero => exact Prod.ext (a.comm 0 x) (hq 0 x)
    | succ n =>
      refine Prod.ext (a.comm (n + 1) x.1) ?_
      change b.f (n + 1) (q.f (n + 1) x.1 - Q.d n x.2) =
        q'.f (n + 1) (a.f (n + 1) x.1) - Q'.d n (b.f n x.2)
      rw [map_sub, hq, b.comm]

lemma cone_shortExact {P₁ Q₁ P₂ Q₂ P₃ Q₃ : CochainCx.{t}} {q₁ : Hom P₁ Q₁} {q₂ : Hom P₂ Q₂}
    {q₃ : Hom P₃ Q₃} {a : Hom P₁ P₂} {b : Hom Q₁ Q₂} {a' : Hom P₂ P₃} {b' : Hom Q₂ Q₃}
    {h : ∀ n x, b.f n (q₁.f n x) = q₂.f n (a.f n x)}
    {h' : ∀ n x, b'.f n (q₂.f n x) = q₃.f n (a'.f n x)}
    (hP : IsShortExact a a') (hQ : IsShortExact b b') :
    IsShortExact (coneMap a b h) (coneMap a' b' h') where
  inj
    | 0 => hP.inj 0
    | n + 1 => (hP.inj (n + 1)).prodMap (hQ.inj n)
  exact
    | 0 => hP.exact 0
    | n + 1 => by
      rintro ⟨x, y⟩
      constructor
      · intro hxy
        obtain ⟨u, hu⟩ := (hP.exact (n + 1) x).1 (congrArg Prod.fst hxy)
        obtain ⟨v, hv⟩ := (hQ.exact n y).1 (congrArg Prod.snd hxy)
        exact ⟨(u, v), Prod.ext hu hv⟩
      · rintro ⟨⟨u, v⟩, huv⟩
        rw [← huv]
        exact Prod.ext ((hP.exact (n + 1)).apply_apply_eq_zero u)
          ((hQ.exact n).apply_apply_eq_zero v)
  surj
    | 0 => hP.surj 0
    | n + 1 => (hP.surj (n + 1)).prodMap (hQ.surj n)

end Cone

/-- The subcomplex `ker p`. -/
def ker {L M : CochainCx.{t}} (p : Hom L M) : CochainCx.{t} where
  X n := (p.f n).ker
  d n := ((L.d n).comp (p.f n).ker.subtype).codRestrict (p.f (n + 1)).ker fun x ↦ by
    have hx : p.f n x = 0 := x.2
    change p.f (n + 1) (L.d n x) = 0
    rw [p.comm, hx, map_zero]
  d_d n x := Subtype.ext (L.d_d n x)

def kerIncl {L M : CochainCx.{t}} (p : Hom L M) : Hom (ker p) L :=
  ⟨fun n ↦ (p.f n).ker.subtype, fun _ _ ↦ rfl⟩

lemma ker_shortExact {L M : CochainCx.{t}} (p : Hom L M) (hp : ∀ n, Surjective (p.f n)) :
    IsShortExact (kerIncl p) p where
  inj _ := Subtype.val_injective
  exact _ x := ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.2⟩
  surj := hp

end CochainCx

/-! ## Cochains on strings of test maps -/

section Cochains

open CategoryTheory

universe u v w

variable {C : Type u} [Category.{v} C] (N F : C ⥤ AddCommGrpCat.{w})

/-- An `n`-cochain: for each string `A₀ → ⋯ → Aₙ`, an additive map `N(A₀) → F(Aₙ)`. -/
abbrev Coch (n : ℕ) : Type (max u v w) :=
  ∀ s : ComposableArrows C n, (s.obj 0 |> N.obj) →+ F.obj (s.obj (Fin.last n))

/-- Read a cochain on the substring picked out by `θ`, moving the point to its start and the value
to the end. Faces are the case `θ = Fin.succAbove i`. -/
def reindex {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) : Coch N F m →+ Coch N F n where
  toFun c s :=
    (F.map (s.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom.comp
      ((c (θ.monotone.functor ⋙ s)).comp (N.map (s.map (homOfLE (Fin.zero_le (θ 0))))).hom)
  map_zero' := by funext s; ext x; simp
  map_add' c c' := by funext s; ext x; simp

lemma reindex_id {n : ℕ} (c : Coch N F n) : reindex N F OrderHom.id c = c := by
  funext s
  ext x
  change F.map (s.map (𝟙 _)) (c s (N.map (s.map (𝟙 _)) x)) = c s x
  simp

lemma reindex_comp {l m n : ℕ} (θ : Fin (l + 1) →o Fin (m + 1)) (θ' : Fin (m + 1) →o Fin (n + 1))
    (c : Coch N F l) : reindex N F (θ'.comp θ) c = reindex N F θ' (reindex N F θ c) := by
  funext s
  ext x
  simp [reindex, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The face operators of cochains satisfy the cosimplicial identities. -/
def cochCosimplicial : CosimplicialObject AddCommGrpCat.{max u v w} where
  obj Δ := AddCommGrpCat.of (Coch N F Δ.len)
  map f := AddCommGrpCat.ofHom (reindex N F f.toOrderHom)
  map_id _ := AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun c ↦ reindex_id N F c)
  map_comp f g := AddCommGrpCat.hom_ext
    (DFunLike.ext _ _ fun c ↦ reindex_comp N F f.toOrderHom g.toOrderHom c)

/-- The `i`-th face: delete the `i`-th object of the string. -/
def face (n : ℕ) (i : Fin (n + 2)) : Coch N F n →+ Coch N F (n + 1) :=
  reindex N F (Fin.succAboveOrderEmb i).toOrderHom

/-- `d c = ∑ (-1)ⁱ faceᵢ c`: move the point, compose neighbours, or push the value. -/
def cochD (n : ℕ) : Coch N F n →+ Coch N F (n + 1) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • face N F n i

lemma cochD_cochD (n : ℕ) (c : Coch N F n) : cochD N F (n + 1) (cochD N F n c) = 0 := by
  have h := AlgebraicTopology.AlternatingCofaceMapComplex.d_squared (cochCosimplicial N F) n
  have := congrArg (fun φ ↦ φ.hom c) h
  simp only [AlgebraicTopology.AlternatingCofaceMapComplex.objD, cochCosimplicial,
    CosimplicialObject.δ, SimplexCategory.δ] at this
  have hsum : ∀ {ι : Type} {M M' : AddCommGrpCat.{max u v w}} (a : ι → ℤ) (f : ι → (M ⟶ M'))
      (s : Finset ι) (x : M), (∑ i ∈ s, a i • f i).hom x = ∑ i ∈ s, a i • (f i).hom x := by
    intro ι M M' a f s x
    have := map_sum ((AddMonoidHom.eval x).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom)
      (fun i ↦ a i • f i) s
    exact this
  rw [AddCommGrpCat.hom_comp] at this
  erw [AddMonoidHom.comp_apply] at this
  have hin := hsum (fun i : Fin (n + 2) ↦ (-1 : ℤ) ^ (i : ℕ))
    (fun i ↦ AddCommGrpCat.ofHom (reindex N F
      (SimplexCategory.Hom.toOrderHom (SimplexCategory.mkHom i.succAboveOrderEmb.toOrderHom))))
    Finset.univ c
  erw [hin] at this
  erw [hsum] at this
  simp [map_sum, map_zsmul, Finset.smul_sum, smul_smul] at this
  simp [cochD, face, map_sum, map_zsmul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm]).trans this

/-- The complex of cochains additive in the point. It computes `Ext` when every `N(A)` is free. -/
def cochCx : CochainCx.{max u v w} where
  X := Coch N F
  d := cochD N F
  d_d := cochD_cochD N F

variable {N F} {N' N'' F' F'' : C ⥤ AddCommGrpCat.{w}}

/-- Degreewise maps that commute with every `reindex` commute with `d`. -/
lemma cochD_comm {C' : Type*} [Category C'] {N' F' : C' ⥤ AddCommGrpCat.{w}}
    (f : ∀ n, Coch N F n →+ Coch N' F' n)
    (h : ∀ (m n : ℕ) (θ : Fin (m + 1) →o Fin (n + 1)) (c : Coch N F m),
      f n (reindex N F θ c) = reindex N' F' θ (f m c)) (n : ℕ) (c : Coch N F n) :
    f (n + 1) (cochD N F n c) = cochD N' F' n (f n c) := by
  simp [cochD, face, map_sum, map_zsmul, h]

/-- Compose cochains with a map of sources. -/
def cochPre (α : N' ⟶ N) : CochainCx.Hom (cochCx N F) (cochCx N' F) where
  f n := AddMonoidHom.mk' (fun c s ↦ (c s).comp (α.app (s.obj 0)).hom) fun _ _ ↦ rfl
  comm n c := cochD_comm (N' := N') (F' := F)
    (fun n ↦ AddMonoidHom.mk' (fun c s ↦ (c s).comp (α.app (s.obj 0)).hom) fun _ _ ↦ rfl)
    (fun m n θ c ↦ by
      funext s
      ext x
      exact congrArg (fun y ↦ F.map (s.map (homOfLE (Fin.le_last (θ (Fin.last m)))))
          (c (θ.monotone.functor ⋙ s) y))
        (NatTrans.naturality_apply α (s.map (homOfLE (Fin.zero_le (θ 0)))) x).symm) n c

/-- Apply a map of coefficients to cochain values. -/
def cochPost (β : F ⟶ F') : CochainCx.Hom (cochCx N F) (cochCx N F') where
  f n := AddMonoidHom.mk' (fun c s ↦ (β.app (s.obj (Fin.last n))).hom.comp (c s))
    fun _ _ ↦ by funext s; ext x; exact map_add (β.app (s.obj (Fin.last n))).hom _ _
  comm n c := cochD_comm (N' := N) (F' := F')
    (fun n ↦ AddMonoidHom.mk' (fun c s ↦ (β.app (s.obj (Fin.last n))).hom.comp (c s))
      fun _ _ ↦ by funext s; ext x; simp)
    (fun m n θ c ↦ by
      funext s
      ext x
      exact NatTrans.naturality_apply β (s.map (homOfLE (Fin.le_last (θ (Fin.last m))))) _) n c

/-- Read cochains on strings pushed forward along `φ`. -/
def cochRestrict {C' : Type u} [Category.{v} C'] (φ : C' ⥤ C) :
    CochainCx.Hom (cochCx N F) (cochCx (φ ⋙ N) (φ ⋙ F)) where
  f n := AddMonoidHom.mk' (fun c s ↦ c (s ⋙ φ)) fun _ _ ↦ rfl
  comm n c := cochD_comm (N' := φ ⋙ N) (F' := φ ⋙ F)
    (fun n ↦ AddMonoidHom.mk' (fun c s ↦ c (s ⋙ φ)) fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) n c

/-! ### The free presentation of a source and `Hⁿ(N, F)` -/

/-- `ℤ̄[M]`: the free abelian group on `M` with `[0] = 0`. -/
abbrev RedFree (M : Type w) [AddCommGroup M] : Type w :=
  FreeAbelianGroup M ⧸ AddSubgroup.zmultiples (FreeAbelianGroup.of (0 : M))

def RedFree.of {M : Type w} [AddCommGroup M] (x : M) : RedFree M :=
  QuotientAddGroup.mk (FreeAbelianGroup.of x)

def RedFree.map {M M' : Type w} [AddCommGroup M] [AddCommGroup M'] (g : M →+ M') :
    RedFree M →+ RedFree M' :=
  QuotientAddGroup.map _ _ (FreeAbelianGroup.map g) (by
    rw [AddSubgroup.zmultiples_le, AddSubgroup.mem_comap, FreeAbelianGroup.map_of_apply, map_zero]
    exact AddSubgroup.mem_zmultiples _)

/-- `[x] ↦ x`. -/
def RedFree.eval (M : Type w) [AddCommGroup M] : RedFree M →+ M :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift id) (by
    rw [AddSubgroup.zmultiples_le]
    simp [AddMonoidHom.mem_ker])

@[simp]
lemma RedFree.map_of {M M' : Type w} [AddCommGroup M] [AddCommGroup M'] (g : M →+ M') (x : M) :
    RedFree.map g (RedFree.of x) = RedFree.of (g x) := rfl

@[simp]
lemma RedFree.eval_of {M : Type w} [AddCommGroup M] (x : M) : RedFree.eval M (RedFree.of x) = x := by
  change FreeAbelianGroup.lift id (FreeAbelianGroup.of x) = x
  simp

lemma RedFree.hom_ext {M A : Type w} [AddCommGroup M] [AddCommGroup A] {f g : RedFree M →+ A}
    (h : ∀ x, f (RedFree.of x) = g (RedFree.of x)) : f = g :=
  QuotientAddGroup.addMonoidHom_ext _ (FreeAbelianGroup.lift_ext _ _ h)

lemma RedFree.eval_map {M M' : Type w} [AddCommGroup M] [AddCommGroup M'] (g : M →+ M')
    (t : RedFree M) : RedFree.eval M' (RedFree.map g t) = g (RedFree.eval M t) := by
  have : (RedFree.eval M').comp (RedFree.map g) = g.comp (RedFree.eval M) :=
    RedFree.hom_ext fun x ↦ by simp
  exact DFunLike.congr_fun this t

lemma RedFree.map_comp {M M' M'' : Type w} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
    (g : M →+ M') (g' : M' →+ M'') : RedFree.map (g'.comp g) = (RedFree.map g').comp (RedFree.map g) :=
  RedFree.hom_ext fun _ ↦ rfl

lemma RedFree.map_id (M : Type w) [AddCommGroup M] :
    RedFree.map (AddMonoidHom.id M) = AddMonoidHom.id _ :=
  RedFree.hom_ext fun _ ↦ rfl

variable (N) in
/-- The rule `A ↦ ℤ̄[N(A)]`. -/
def redFree : C ⥤ AddCommGrpCat.{w} where
  obj A := AddCommGrpCat.of (RedFree (N.obj A))
  map f := AddCommGrpCat.ofHom (RedFree.map (N.map f).hom)
  map_id A := by
    rw [N.map_id]
    exact AddCommGrpCat.hom_ext (RedFree.map_id _)
  map_comp f g := by
    rw [N.map_comp]
    exact AddCommGrpCat.hom_ext (RedFree.map_comp _ _)

variable (N) in
/-- The relations: the kernel of `ℤ̄[N(A)] → N(A)`. -/
def relAb : C ⥤ AddCommGrpCat.{w} where
  obj A := AddCommGrpCat.of (RedFree.eval (N.obj A)).ker
  map {A B} f := AddCommGrpCat.ofHom
    (((RedFree.map (N.map f).hom).comp (RedFree.eval (N.obj A)).ker.subtype).codRestrict
      (RedFree.eval (N.obj B)).ker fun t ↦ by
        have ht : RedFree.eval (N.obj A) t = 0 := t.2
        change RedFree.eval (N.obj B) (RedFree.map (N.map f).hom t) = 0
        rw [RedFree.eval_map, ht, map_zero])
  map_id A := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun t ↦ Subtype.ext ?_)
    change RedFree.map (N.map (𝟙 A)).hom t.1 = t.1
    rw [N.map_id]
    exact DFunLike.congr_fun (RedFree.map_id _) t.1
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun t ↦ Subtype.ext ?_)
    change RedFree.map (N.map (f ≫ g)).hom t.1 =
      RedFree.map (N.map g).hom (RedFree.map (N.map f).hom t.1)
    rw [N.map_comp]
    exact DFunLike.congr_fun (RedFree.map_comp _ _) t.1

variable (N) in
def relIncl : relAb N ⟶ redFree N where
  app A := AddCommGrpCat.ofHom (RedFree.eval (N.obj A)).ker.subtype

variable (N) in
def evalFree : redFree N ⟶ N where
  app A := AddCommGrpCat.ofHom (RedFree.eval (N.obj A))
  naturality _ _ f := AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun t ↦
    RedFree.eval_map (N.map f).hom t)

def redFreeMap (α : N' ⟶ N) : redFree N' ⟶ redFree N where
  app A := AddCommGrpCat.ofHom (RedFree.map (α.app A).hom)
  naturality _ _ f := by
    refine AddCommGrpCat.hom_ext (RedFree.hom_ext fun x ↦ ?_)
    exact congrArg RedFree.of (ConcreteCategory.congr_hom (α.naturality f) x)

def relMap (α : N' ⟶ N) : relAb N' ⟶ relAb N where
  app A := AddCommGrpCat.ofHom
    (((RedFree.map (α.app A).hom).comp (RedFree.eval (N'.obj A)).ker.subtype).codRestrict
      (RedFree.eval (N.obj A)).ker fun t ↦ by
        have ht : RedFree.eval (N'.obj A) t = 0 := t.2
        change RedFree.eval (N.obj A) (RedFree.map (α.app A).hom t) = 0
        rw [RedFree.eval_map, ht, map_zero])
  naturality _ _ f := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun t ↦ Subtype.ext ?_)
    exact ConcreteCategory.congr_hom ((redFreeMap α).naturality f) t.1

variable (N F) in
/-- The total complex of the presentation `K_N → ℤ̄[N]`. -/
def resCx : CochainCx.{max u v w} :=
  CochainCx.cone (cochPre (F := F) (relIncl N))

variable (F) in
def resPre (α : N' ⟶ N) : CochainCx.Hom (resCx N F) (resCx N' F) :=
  CochainCx.coneMap (cochPre (redFreeMap α)) (cochPre (relMap α)) fun _ _ ↦ rfl

variable (N) in
def resPost (β : F ⟶ F') : CochainCx.Hom (resCx N F) (resCx N F') :=
  CochainCx.coneMap (cochPost β) (cochPost β) fun _ _ ↦ rfl

variable (N F) in
/-- `Hⁿ(N, F)`: cocycles of the total complex modulo coboundaries. For `N = ℤ[Y]` it is the
cohomology `Hⁿ(Y, F)`; see `H.pointClass`. -/
def H (n : ℕ) : Type (max u v w) := (resCx N F).H n

instance (n : ℕ) : AddCommGroup (H N F n) := inferInstanceAs (AddCommGroup ((resCx N F).H n))

/-- Pull-back along `α : N' ⟶ N`. -/
def H.map (F : C ⥤ AddCommGrpCat.{w}) (α : N' ⟶ N) (n : ℕ) : H N F n →+ H N' F n :=
  (resPre F α).mapH n

/-- Push-forward along `β : F ⟶ F'`. -/
def H.push (N : C ⥤ AddCommGrpCat.{w}) (β : F ⟶ F') (n : ℕ) : H N F n →+ H N F' n :=
  (resPost N β).mapH n

@[simp]
lemma H.map_id (n : ℕ) (x : H N F n) : H.map F (𝟙 N) n x = x := by
  have h₁ : redFreeMap (𝟙 N) = 𝟙 (redFree N) := by
    ext A : 2
    exact AddCommGrpCat.hom_ext (RedFree.map_id _)
  have h₂ : relMap (𝟙 N) = 𝟙 (relAb N) := by
    ext A : 2
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun t ↦ Subtype.ext ?_)
    exact DFunLike.congr_fun (RedFree.map_id _) t.1
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx N F).cls n) (Subtype.ext ?_)
  cases n with
  | zero =>
    change (cochPre (redFreeMap (𝟙 N))).f 0 z.1 = z.1
    rw [h₁]
    rfl
  | succ n =>
    change Prod.map ((cochPre (redFreeMap (𝟙 N))).f (n + 1)) ((cochPre (relMap (𝟙 N))).f n) z.1 =
      z.1
    rw [h₁, h₂]
    rfl

lemma H.map_comp (α' : N'' ⟶ N') (α : N' ⟶ N) (n : ℕ) (x : H N F n) :
    H.map F (α' ≫ α) n x = H.map F α' n (H.map F α n x) := by
  have h₁ : redFreeMap (α' ≫ α) = redFreeMap α' ≫ redFreeMap α := by
    ext A : 2
    exact AddCommGrpCat.hom_ext (RedFree.map_comp (α'.app A).hom (α.app A).hom)
  have h₂ : relMap (α' ≫ α) = relMap α' ≫ relMap α := by
    ext A : 2
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun t ↦ Subtype.ext ?_)
    exact DFunLike.congr_fun (RedFree.map_comp (α'.app A).hom (α.app A).hom) t.1
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx N'' F).cls n) (Subtype.ext ?_)
  cases n with
  | zero =>
    change (cochPre (redFreeMap (α' ≫ α))).f 0 z.1 =
      (cochPre (redFreeMap α')).f 0 ((cochPre (redFreeMap α)).f 0 z.1)
    rw [h₁]
    rfl
  | succ n =>
    change Prod.map ((cochPre (redFreeMap (α' ≫ α))).f (n + 1))
        ((cochPre (relMap (α' ≫ α))).f n) z.1 =
      Prod.map ((cochPre (redFreeMap α')).f (n + 1)) ((cochPre (relMap α')).f n)
        (Prod.map ((cochPre (redFreeMap α)).f (n + 1)) ((cochPre (relMap α)).f n) z.1)
    rw [h₁, h₂]
    rfl

@[simp]
lemma H.push_id (n : ℕ) (x : H N F n) : H.push N (𝟙 F) n x = x := by
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx N F).cls n) (Subtype.ext ?_)
  cases n <;> rfl

lemma H.push_comp (β : F ⟶ F') (β' : F' ⟶ F'') (n : ℕ) (x : H N F n) :
    H.push N (β ≫ β') n x = H.push N β' n (H.push N β n x) := by
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx N F'').cls n) (Subtype.ext ?_)
  cases n <;> rfl

lemma H.map_push (α : N' ⟶ N) (β : F ⟶ F') (n : ℕ) (x : H N F n) :
    H.map F' α n (H.push N β n x) = H.push N' β n (H.map F α n x) := by
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx N' F').cls n) (Subtype.ext ?_)
  cases n <;> rfl

variable (N) in
/-- `β ↦ push β` is additive. -/
def H.pushHom (G : C ⥤ AddCommGrpCat.{w}) (n : ℕ) : (F ⟶ G) →+ H N F n →+ H N G n :=
  AddMonoidHom.mk' (fun β ↦ H.push N β n) fun β β' ↦ by
    ext x
    obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
    change (resCx N G).cls n _ = (resCx N G).cls n _ + (resCx N G).cls n _
    rw [← map_add]
    refine congrArg ((resCx N G).cls n) (Subtype.ext ?_)
    cases n <;> rfl

/-- `α ↦ pull α` is additive (on cohomology, not on the chosen presentation). -/
def H.mapHom (F M N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) : (M ⟶ N) →+ H N F n →+ H M F n :=
  AddMonoidHom.mk' (fun α ↦ H.map F α n) fun α β ↦ by
    sorry -- `[x + y] - [x] - [y]` is a relation, so the second cochain entry gives a homotopy

/-! ### Cochains of `N` itself, and degree zero -/

variable (N F) in
/-- `c ↦ (c ∘ eval, 0)`. -/
def cochToRes : CochainCx.Hom (cochCx N F) (resCx N F) where
  f
    | 0 => (cochPre (evalFree N)).f 0
    | n + 1 => ((cochPre (evalFree N)).f (n + 1)).prod 0
  comm n c := by
    sorry -- `eval` is natural and vanishes on the relations

/-- If every `N(A)` is free (projective), additive cochains already compute `Hⁿ(N, F)`. -/
lemma H.bijective_cochToRes (h : ∀ A, Module.Projective ℤ (N.obj A)) (n : ℕ) :
    Function.Bijective ((cochToRes N F).mapH n) := by
  sorry -- `ℤ̄[N(A)] ≅ K(A) ⊕ N(A)`, so cochains on `ℤ̄[N]` restrict onto cochains on `K`

/-- A map `N ⟶ F` as a degree zero class. -/
def H.mk₀ : (N ⟶ F) →+ H N F 0 :=
  AddMonoidHom.mk'
    (fun f ↦ (resCx N F).cls 0
      ⟨((cochPre (F := F) (evalFree N)).f 0 fun s ↦ (f.app (s.obj 0)).hom), by
        sorry⟩) -- cocycle: naturality of `f`; vanishes on relations
    fun f g ↦ by sorry -- additivity of cochain values

lemma H.mk₀_bijective : Function.Bijective (H.mk₀ : (N ⟶ F) → H N F 0) := by
  sorry -- a 0-cocycle is `c_A(x) = c(A)[x]`: additive by the relations, natural by `d c = 0`

/-- `H⁰(N, F) = Hom(N, F)`. -/
def H.homEquiv₀ : H N F 0 ≃+ (N ⟶ F) :=
  (AddEquiv.ofBijective H.mk₀ H.mk₀_bijective).symm

lemma H.push_mk₀ (f : N ⟶ F) (β : F ⟶ F') : H.push N β 0 (H.mk₀ f) = H.mk₀ (f ≫ β) :=
  congrArg ((resCx N F').cls 0) (Subtype.ext rfl)

lemma H.map_mk₀ (f : N ⟶ F) (α : N' ⟶ N) : H.map F α 0 (H.mk₀ f) = H.mk₀ (α ≫ f) :=
  congrArg ((resCx N' F).cls 0) (Subtype.ext (funext fun s ↦ DFunLike.ext _ _ fun t ↦
    congrArg (f.app (s.obj (Fin.last 0))) (RedFree.eval_map (α.app (s.obj 0)).hom t)))

/-! ### Short exact sequences of rules of groups -/

/-- `0 → F₁ → F₂ → F₃ → 0` is exact at every test object. -/
structure IsShortExact {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) :
    Prop where
  inj (A : C) : Function.Injective (α.app A)
  exact (A : C) : Function.Exact (α.app A) (β.app A)
  surj (A : C) : Function.Surjective (β.app A)

lemma IsShortExact.comp_eq_zero {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) : α ≫ β = 0 := by
  ext A x
  exact (h.exact A).apply_apply_eq_zero x

/-- Cochains from a rule with free values are exact in the coefficients. -/
lemma cochCx_shortExact_of_projective {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂}
    {β : F₂ ⟶ F₃} (h : IsShortExact α β) (P : C ⥤ AddCommGrpCat.{w})
    (hP : ∀ A, Module.Projective ℤ (P.obj A)) :
    CochainCx.IsShortExact (cochPost (N := P) α) (cochPost (N := P) β) := by
  sorry -- injectivity and exactness are pointwise; lift values through `β` since `P(A₀)` is free

variable (N) in
lemma projective_redFree (A : C) : Module.Projective ℤ ((redFree N).obj A) := by
  sorry -- free on the nonzero elements of `N(A)`

variable (N) in
lemma projective_relAb (A : C) : Module.Projective ℤ ((relAb N).obj A) := by
  sorry -- a subgroup of a free abelian group is free (Dedekind–Kaplansky)

lemma resCx_shortExact {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) (N : C ⥤ AddCommGrpCat.{w}) :
    CochainCx.IsShortExact (resPost N α) (resPost N β) :=
  CochainCx.cone_shortExact
    (cochCx_shortExact_of_projective h _ (projective_redFree N))
    (cochCx_shortExact_of_projective h _ (projective_relAb N))

/-- The long exact sequence in the coefficients. -/
def H.coeffSeq {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) (N : C ⥤ AddCommGrpCat.{w}) : LongExactSeq.{max u v w} :=
  (resCx_shortExact h N).longExactSeq

/-- The connecting map in the coefficients: lift the cocycle, apply `d`. -/
def H.delta {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) : H N F₃ n →+ H N F₁ (n + 1) :=
  (resCx_shortExact h N).δ n

lemma H.map_delta {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) (a : N' ⟶ N) (n : ℕ) (x : H N F₃ n) :
    H.map F₁ a (n + 1) (H.delta h N n x) = H.delta h N' n (H.map F₃ a n x) :=
  (resCx_shortExact h N).δ_natural (resCx_shortExact h N') (resPre F₁ a) (resPre F₂ a)
    (resPre F₃ a) (fun n x ↦ by cases n <;> rfl) (fun n x ↦ by cases n <;> rfl) n x

lemma resPost_comp {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃)
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : (resCx N F₁).X n) :
    (resPost N (α ≫ β)).f n x = (resPost N β).f n ((resPost N α).f n x) := by
  cases n <;> rfl

/-- The connecting map in the coefficients is natural in the short exact sequence. -/
lemma H.push_delta {F₁ F₂ F₃ G₁ G₂ G₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    {α' : G₁ ⟶ G₂} {β' : G₂ ⟶ G₃} (h : IsShortExact α β) (h' : IsShortExact α' β')
    (a : F₁ ⟶ G₁) (b : F₂ ⟶ G₂) (c : F₃ ⟶ G₃) (h₁ : α ≫ b = a ≫ α') (h₂ : β ≫ c = b ≫ β')
    (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ) (x : H N F₃ n) :
    H.push N a (n + 1) (H.delta h N n x) = H.delta h' N n (H.push N c n x) :=
  (resCx_shortExact h N).δ_natural (resCx_shortExact h' N) (resPost N a) (resPost N b)
    (resPost N c) (fun n x ↦ by rw [← resPost_comp, ← resPost_comp, h₁])
    (fun n x ↦ by rw [← resPost_comp, ← resPost_comp, h₂]) n x

/-! ### The long exact sequence in the source -/

/-- Restriction of total cochains along an objectwise injection is onto. -/
lemma resPre_surjective {M₁ M₂ : C ⥤ AddCommGrpCat.{w}} (α : M₁ ⟶ M₂)
    (hα : ∀ A, Function.Injective (α.app A)) (n : ℕ) : Function.Surjective ((resPre F α).f n) := by
  sorry -- `ℤ̄[M₁] → ℤ̄[M₂]` and the relation groups are split injections

variable (F) in
/-- The total cochains of `M₃`, inside the kernel of restriction to `M₁`. -/
def resToKer {M₁ M₂ M₃ : C ⥤ AddCommGrpCat.{w}} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (h : IsShortExact α β) : CochainCx.Hom (resCx M₃ F) (CochainCx.ker (resPre F α)) where
  f n := ((resPre F β).f n).codRestrict ((resPre F α).f n).ker fun c ↦ by
    sorry -- `α ≫ β = 0` and `[0] = 0` in `ℤ̄`
  comm n c := Subtype.ext ((resPre F β).comm n c)

lemma bijective_resToKer {M₁ M₂ M₃ : C ⥤ AddCommGrpCat.{w}} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (h : IsShortExact α β) (n : ℕ) : Function.Bijective ((resToKer F h).mapH n) := by
  sorry -- both complexes resolve `M₃`: compare presentations (`ℤ̄[M₂]/ℤ̄[M₁] → ℤ̄[M₃]`)

variable (F) in
/-- The long exact sequence `0 → H⁰(M₃) → H⁰(M₂) → H⁰(M₁) → H¹(M₃) → ⋯`. -/
def H.sourceSeq {M₁ M₂ M₃ : C ⥤ AddCommGrpCat.{w}} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (h : IsShortExact α β) : LongExactSeq.{max u v w} :=
  let hK := CochainCx.ker_shortExact (resPre F α) (resPre_surjective α h.inj)
  let e (n : ℕ) := AddEquiv.ofBijective _ (bijective_resToKer (F := F) h n)
  { A := H M₃ F
    B := H M₂ F
    C := H M₁ F
    f := H.map F β
    g := H.map F α
    δ := fun n ↦ (e (n + 1)).symm.toAddMonoidHom.comp (hK.δ n)
    injective_f := by sorry -- transport `hK.injective_zero` along `e 0`
    exact_f_g := fun n ↦ by sorry -- transport `hK.exact_i_p`
    exact_g_delta := fun n ↦ by sorry -- transport `hK.exact_p_δ`
    exact_delta_f := fun n ↦ by sorry } -- transport `hK.exact_δ_i`

/-- The connecting map in the source. -/
def H.deltaSource {M₁ M₂ M₃ : C ⥤ AddCommGrpCat.{w}} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (h : IsShortExact α β) (F : C ⥤ AddCommGrpCat.{w}) (n : ℕ) : H M₁ F n →+ H M₃ F (n + 1) :=
  (H.sourceSeq F h).δ n

/-! ### Change of test category -/

/-- Pull a class back along a change of tests `φ : C' ⥤ C`. -/
def H.restrict {C' : Type u} [Category.{v} C'] (φ : C' ⥤ C) (n : ℕ) :
    H N F n →+ H (φ ⋙ N) (φ ⋙ F) n :=
  (CochainCx.coneMap (q := cochPre (F := F) (relIncl N))
    (q' := cochPre (F := φ ⋙ F) (relIncl (φ ⋙ N)))
    (cochRestrict (N := redFree N) φ) (cochRestrict (N := relAb N) φ) fun _ _ ↦ rfl).mapH n

/-- Restriction commutes with the connecting map in the coefficients: lifting a cocycle and
applying `d` commutes with reading it on strings pushed along `φ`. -/
lemma H.restrict_delta {C' : Type u} [Category.{v} C'] (φ : C' ⥤ C)
    {F₁ F₂ F₃ : C ⥤ AddCommGrpCat.{w}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} (h : IsShortExact α β)
    (h' : IsShortExact (φ.whiskerLeft α) (φ.whiskerLeft β)) (N : C ⥤ AddCommGrpCat.{w}) (n : ℕ)
    (x : H N F₃ n) :
    H.restrict φ (n + 1) (H.delta h N n x) = H.delta h' (φ ⋙ N) n (H.restrict φ n x) :=
  let R (G : C ⥤ AddCommGrpCat.{w}) : CochainCx.Hom (resCx N G) (resCx (φ ⋙ N) (φ ⋙ G)) :=
    CochainCx.coneMap (cochRestrict (N := redFree N) φ) (cochRestrict (N := relAb N) φ)
      fun _ _ ↦ rfl
  (resCx_shortExact h N).δ_natural (resCx_shortExact h' (φ ⋙ N)) (R F₁) (R F₂) (R F₃)
    (fun n x ↦ by cases n <;> rfl) (fun n x ↦ by cases n <;> rfl) n x

lemma H.restrict_mk₀ {C' : Type u} [Category.{v} C'] (φ : C' ⥤ C) (f : N ⟶ F) :
    H.restrict φ 0 (H.mk₀ f) = H.mk₀ (φ.whiskerLeft f) :=
  congrArg ((resCx (φ ⋙ N) (φ ⋙ F)).cls 0) (Subtype.ext rfl)

end Cochains

/-! ## Rules of points -/

section Spaces

open CategoryTheory

universe u v

/-- A functor is applied to an object. -/
scoped instance {D T : Type*} [Category* D] [Category* T] : CoeFun (D ⥤ T) fun _ ↦ D → T :=
  ⟨Functor.obj⟩

/-- A map of functors is applied to an object. -/
scoped instance {D T : Type*} [Category* D] [Category* T] {F G : D ⥤ T} :
    CoeFun (F ⟶ G) fun _ ↦ ∀ A : D, F.obj A ⟶ G.obj A := ⟨NatTrans.app⟩

/-- A subfunctor is applied to an object. -/
scoped instance {D : Type*} [Category* D] {F : D ⥤ Type _} :
    CoeFun (Subfunctor F) fun _ ↦ ∀ A : D, Set (F.obj A) := ⟨Subfunctor.obj⟩

/-- Rules of abelian groups on `C`. -/
abbrev AbFunctor (C : Type 1) [Category.{0, 1} C] : Type 2 := C ⥤ AddCommGrpCat.{1}

section Free

variable {D : Type u} [Category.{v} D]

/-- `A ↦ ℤ[Y(A)]`. -/
def freeAbObj (Y : D ⥤ Type 1) : D ⥤ AddCommGrpCat.{1} where
  obj A := AddCommGrpCat.of (FreeAbelianGroup (Y.obj A))
  map f := AddCommGrpCat.ofHom (FreeAbelianGroup.map fun y ↦ Y.map f y)
  map_id A := by
    refine AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun y ↦ ?_)
    simp
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun y ↦ ?_)
    simp

/-- The free abelian rule on a rule of points, functorial in the rule. -/
def freeAb : (D ⥤ Type 1) ⥤ D ⥤ AddCommGrpCat.{1} where
  obj := freeAbObj
  map u :=
    { app := fun A ↦ AddCommGrpCat.ofHom (FreeAbelianGroup.map fun y ↦ u.app A y)
      naturality := fun A B f ↦ by
        refine AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun y ↦ ?_)
        exact congrArg FreeAbelianGroup.of (NatTrans.naturality_apply u f y) }
  map_id Y := by
    ext A : 2
    exact AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun _ ↦ rfl)
  map_comp u v := by
    ext A : 2
    exact AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun _ ↦ rfl)

variable {F M N : D ⥤ AddCommGrpCat.{1}} {Y E : D ⥤ Type 1}

/-- `freeAb` is left adjoint to the forgetful functor: maps `ℤ[X] ⟶ F` are natural families of
values on points. -/
def freeAb.homEquiv (X : D ⥤ Type 1) (F : D ⥤ AddCommGrpCat.{1}) :
    (freeAb.obj X ⟶ F) ≃ (X ⟶ F ⋙ forget AddCommGrpCat.{1}) where
  toFun z :=
    { app := fun A ↦ ↾fun x ↦ z.app A (FreeAbelianGroup.of x)
      naturality := fun _ _ f ↦ by
        ext x
        exact NatTrans.naturality_apply z f (FreeAbelianGroup.of x) }
  invFun g :=
    { app := fun A ↦ AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun x ↦ g.app A x)
      naturality := fun A B f ↦ by
        refine AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun y ↦ ?_)
        change FreeAbelianGroup.lift (fun x ↦ g.app B x) (FreeAbelianGroup.of (X.map f y)) =
          F.map f (FreeAbelianGroup.lift (fun x ↦ g.app A x) (FreeAbelianGroup.of y))
        rw [FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of]
        exact NatTrans.naturality_apply g f y }
  left_inv z := by
    ext A : 2
    exact AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun x ↦
      FreeAbelianGroup.lift_apply_of _ _)
  right_inv g := by
    ext A x
    exact FreeAbelianGroup.lift_apply_of _ _

/-- A natural family of values on points extends to `ℤ[Y]`. -/
def freeAb.desc (s : (A : D) → Y.obj A → F.obj A)
    (h : ∀ (A B : D) (f : A ⟶ B) (y : Y.obj A), s B (Y.map f y) = F.map f (s A y)) :
    freeAb.obj Y ⟶ F where
  app A := AddCommGrpCat.ofHom (FreeAbelianGroup.lift (s A))
  naturality A B f := by
    refine AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ fun y ↦ ?_)
    change FreeAbelianGroup.lift (s B) (FreeAbelianGroup.map _ (.of y)) =
      F.map f (FreeAbelianGroup.lift (s A) (.of y))
    simp [h]

@[simp]
lemma freeAb.desc_of (s : (A : D) → Y.obj A → F.obj A)
    (h : ∀ (A B : D) (f : A ⟶ B) (y : Y.obj A), s B (Y.map f y) = F.map f (s A y))
    (A : D) (y : Y.obj A) :
    (freeAb.desc s h).app A (FreeAbelianGroup.of y) = s A y :=
  FreeAbelianGroup.lift_apply_of (s A) y

/-- Maps out of `ℤ[Y]` are determined on points. -/
lemma freeAb.hom_ext {z z' : freeAb.obj Y ⟶ F}
    (h : ∀ (A : D) (y : Y.obj A), z.app A (.of y) = z'.app A (.of y) := by tauto) : z = z' := by
  ext A : 2
  exact AddCommGrpCat.hom_ext (FreeAbelianGroup.lift_ext _ _ (h A))

@[simp]
lemma freeAb.map_of (u : E ⟶ Y) (A : D) (y : E.obj A) :
    (freeAb.map u).app A (FreeAbelianGroup.of y) = FreeAbelianGroup.of (u.app A y) := rfl

/-- The value of a finite sum of maps is the sum of the values. -/
lemma sum_app_apply {ι : Type*} {A : D} {x : N.obj A} [Fintype ι] {g : ι → (N ⟶ F)} :
    (∑ i : ι, g i).app A x = ∑ i : ι, (g i).app A x := by
  have key : ∀ s : Finset ι, (∑ i ∈ s, g i).app A x = ∑ i ∈ s, (g i).app A x := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      rfl
  exact key _

/-! ### Cochains on points -/

/-- Functions of a string and a point: the concrete cochains of the space `Y`. -/
abbrev PointCoch (Y : D ⥤ Type 1) (F : D ⥤ AddCommGrpCat.{1}) (n : ℕ) :=
  ∀ s : ComposableArrows D n, Y.obj (s.obj 0) → F.obj (s.obj (Fin.last n))

/-- Functions of points are the same as additive cochains on `ℤ[Y]`. -/
def pointCochEquiv (Y : D ⥤ Type 1) (F : D ⥤ AddCommGrpCat.{1}) (n : ℕ) :
    PointCoch Y F n ≃+ Coch (freeAb.obj Y) F n where
  toFun c s := FreeAbelianGroup.lift (c s)
  invFun c s y := c s (FreeAbelianGroup.of y)
  left_inv c := by
    funext s y
    exact FreeAbelianGroup.lift_apply_of _ _
  right_inv c := by
    funext s
    exact FreeAbelianGroup.lift_ext _ _ fun y ↦ by simp <;> rfl
  map_add' c c' := by
    funext s
    refine FreeAbelianGroup.lift_ext _ _ fun y ↦ ?_
    change FreeAbelianGroup.lift ((c + c') s) (.of y) =
      FreeAbelianGroup.lift (c s) (.of y) + FreeAbelianGroup.lift (c' s) (.of y)
    simp

/-- The class of a cocycle of functions of points. -/
def H.pointClass (Y : D ⥤ Type 1) (F : D ⥤ AddCommGrpCat.{1}) (n : ℕ) :
    (cochCx (freeAb.obj Y) F).H n →+ H (freeAb.obj Y) F n :=
  (cochToRes _ F).mapH n

/-- Every class of `Hⁿ(Y, F)` is given by a cocycle of functions of points, well defined modulo
coboundaries. -/
lemma H.bijective_pointClass (Y : D ⥤ Type 1) (F : D ⥤ AddCommGrpCat.{1}) (n : ℕ) :
    Function.Bijective (H.pointClass Y F n) :=
  H.bijective_cochToRes (fun A ↦ inferInstanceAs
    (Module.Projective ℤ (FreeAbelianGroup (Y.obj A)))) n

end Free

/-! ### Representable rules -/

section Repr

variable {C : Type u} [Category.{0} C]

/-- `A ↦ h_A = Hom(A, −)`, lifted one universe. -/
def reprFunctor : Cᵒᵖ ⥤ C ⥤ Type 1 := uliftCoyoneda.{1}

/-- The rule of points of `A`: `B ↦ Hom(A, B)`. -/
abbrev reprBy (A : C) : C ⥤ Type 1 := reprFunctor.obj (Opposite.op A)

/-- Precomposition with `f`. -/
abbrev reprMap {A B : C} (f : A ⟶ B) : reprBy B ⟶ reprBy A := reprFunctor.map f.op

/-- Yoneda: the point `y ∈ Y(A)` as the map `h_A → Y`, `f ↦ Y(f) y`. -/
def pointMap {Y : C ⥤ Type 1} {A : C} (y : Y.obj A) : reprBy A ⟶ Y := uliftCoyonedaEquiv.symm y

/-- Additive Yoneda: a map `ℤ[h_A] → F` is its value at the identity. -/
def homReprEquiv (A : C) (F : C ⥤ AddCommGrpCat.{1}) : (freeAb.obj (reprBy A) ⟶ F) ≃+ F.obj A where
  toFun z := z.app A (FreeAbelianGroup.of (ULift.up (𝟙 A)))
  invFun x := freeAb.desc (fun B f ↦ F.map f.down x) fun B B' g f ↦ by
    change F.map (f.down ≫ g) x = F.map g (F.map f.down x)
    rw [F.map_comp]
    rfl
  left_inv z := by
    refine freeAb.hom_ext fun B f ↦ ?_
    refine (freeAb.desc_of _ _ _ _).trans ?_
    have h := ConcreteCategory.congr_hom (z.naturality f.down)
      (FreeAbelianGroup.of (ULift.up (𝟙 A)))
    refine h.symm.trans (congrArg (z.app B) ?_)
    exact congrArg (fun g ↦ FreeAbelianGroup.of (ULift.up g)) (Category.id_comp f.down)
  right_inv x := by
    refine (freeAb.desc_of _ _ _ _).trans ?_
    change F.map (𝟙 A) x = x
    simp
  map_add' _ _ := rfl

end Repr

/-! ### Fibre powers, fibre products, disjoint unions -/

section Constructions

variable {D : Type u} [Category.{v} D] {Y E W : D ⥤ Type 1} (p : E ⟶ Y)

/-- An arrow `p` between functors read as a functor to arrows, `d ↦ p_d`. -/
def toArrowFunctor {T : Type*} [Category* T] : Arrow (D ⥤ T) ⥤ D ⥤ Arrow T where
  obj p :=
    { obj := fun d ↦ Arrow.mk (p.hom.app d)
      map := fun f ↦ Arrow.homMk (p.left.map f) (p.right.map f) (p.hom.naturality f)
      map_id := fun d ↦ Arrow.hom_ext _ _ (p.left.map_id d) (p.right.map_id d)
      map_comp := fun f g ↦ Arrow.hom_ext _ _ (p.left.map_comp f g) (p.right.map_comp f g) }
  map s :=
    { app := fun d ↦ Arrow.homMk (s.left.app d) (s.right.app d) (NatTrans.congr_app s.w d)
      naturality := fun _ _ f ↦
        Arrow.hom_ext _ _ (s.left.naturality f) (s.right.naturality f) }

/-- Pairs, object by object. -/
def prodAb (M N : D ⥤ AddCommGrpCat.{1}) : D ⥤ AddCommGrpCat.{1} where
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

/-- `(m+1)`-tuples of points of `E` in one fibre of `p`. -/
def cech (m : ℕ) : D ⥤ Type 1 where
  obj A := {t : Fin (m + 1) → E.obj A // ∀ a b : Fin (m + 1), p.app A (t a) = p.app A (t b)}
  map f := ↾fun t ↦ ⟨fun a ↦ E.map f (t.1 a), fun a b ↦ by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, t.2 a b]⟩

def cech.proj (m : ℕ) (j : Fin (m + 1)) : cech p m ⟶ E where
  app _ := ↾fun t ↦ t.1 j

/-- The fibre product `W ×_Y E`. -/
def fibreProd (u : W ⟶ Y) (p : E ⟶ Y) : D ⥤ Type 1 where
  obj A := {z : W.obj A × E.obj A // u.app A z.1 = p.app A z.2}
  map f := ↾fun z ↦ ⟨(W.map f z.1.1, E.map f z.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, z.2]⟩

def fibreProd.fst (u : W ⟶ Y) (p : E ⟶ Y) : fibreProd u p ⟶ W where
  app _ := ↾fun z ↦ z.1.1

def fibreProd.snd (u : W ⟶ Y) (p : E ⟶ Y) : fibreProd u p ⟶ E where
  app _ := ↾fun z ↦ z.1.2

/-- Disjoint union of rules of points. -/
def sigma {J : Type 1} (X : J → D ⥤ Type 1) : D ⥤ Type 1 where
  obj A := (j : J) × (X j).obj A
  map f := ↾fun z ↦ ⟨z.1, (X z.1).map f z.2⟩

def sigma.ι {J : Type 1} (X : J → D ⥤ Type 1) (j : J) : X j ⟶ sigma X where
  app _ := ↾fun z ↦ ⟨j, z⟩

def sigma.desc {J : Type 1} {X : J → D ⥤ Type 1} (f : ∀ j, X j ⟶ Y) : sigma X ⟶ Y where
  app A := ↾fun z ↦ (f z.1).app A z.2
  naturality A B g := by
    ext z
    exact NatTrans.naturality_apply (f z.1) g z.2

/-- Surjective on points over every test object. -/
def IsPointwiseSurjective : Prop := ∀ A : D, Function.Surjective fun x ↦ p.app A x

/-- Product of a family of rules of groups. -/
def piAbFunctor {ι : Type} (F : ι → D ⥤ AddCommGrpCat.{1}) : D ⥤ AddCommGrpCat.{1} where
  obj A := AddCommGrpCat.of (∀ i, (F i).obj A)
  map f := AddCommGrpCat.ofHom (Pi.addMonoidHom fun i ↦
    ((F i).map f).hom.comp (Pi.evalAddMonoidHom _ i))
  map_id A := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ funext fun i ↦ ?_)
    change (F i).map (𝟙 A) (x i) = x i
    simp
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ funext fun i ↦ ?_)
    change (F i).map (f ≫ g) (x i) = (F i).map g ((F i).map f (x i))
    simp

def piAbFunctor.π {ι : Type} (F : ι → D ⥤ AddCommGrpCat.{1}) (i : ι) : piAbFunctor F ⟶ F i where
  app _ := AddCommGrpCat.ofHom (Pi.evalAddMonoidHom _ i)

/-- A natural map that is bijective at every object is an isomorphism. -/
def isoOfAppBijective {C : Type*} [Category C] {E : Type*} [Category E] {FE : E → E → Type*}
    {T : E → Type*} [∀ X Y, FunLike (FE X Y) (T X) (T Y)] [ConcreteCategory E FE]
    [(forget E).ReflectsIsomorphisms] {F G : C ⥤ E} (γ : F ⟶ G)
    (h : AllBijective fun A : C ↦ fun x ↦ γ.app A x) : F ≅ G :=
  have : ∀ A, IsIso (γ.app A) := fun A ↦ (ConcreteCategory.isIso_iff_bijective _).2 (h A)
  have : IsIso γ := NatIso.isIso_of_isIso_app γ
  asIso γ

end Constructions

/-! ### Formal sums of points -/

section Cancels

variable {I V V' : Type*} [Fintype I]

/-- `∑ mᵢ [vᵢ] = 0`. -/
def Cancels (m : I → ℤ) (v : I → V) : Prop := ∑ i, m i • FreeAbelianGroup.of (v i) = 0

/-- Equivalently: the coefficients add to zero over every value. -/
lemma cancels_iff_fibres [DecidableEq V] (m : I → ℤ) (v : I → V) :
    Cancels m v ↔ ∀ a : V, ∑ i ∈ Finset.univ.filter (fun i ↦ v i = a), m i = 0 := by
  sorry -- read off the coefficient of `[a]` in `FreeAbelianGroup.toFinsupp`

lemma Cancels.mono {m : I → ℤ} {v : I → V} {v' : I → V'} (h : Cancels m v)
    (hv : Function.FactorsThrough v' v) : Cancels m v' := by
  rcases isEmpty_or_nonempty V' with hV | ⟨⟨a₀⟩⟩
  · have : IsEmpty I := ⟨fun i ↦ hV.false (v' i)⟩
    simp [Cancels]
  -- push the formal sum forward along the function `g` with `v' = g ∘ v`
  let g : V → V' := Function.extend v v' fun _ ↦ a₀
  have hg : ∀ i, g (v i) = v' i := hv.extend_apply _
  have := congrArg (FreeAbelianGroup.map g) h
  simpa [Cancels, map_sum, map_zsmul, hg] using this

end Cancels

end Spaces

/-! ## Coefficient actions, equivalences, comparisons, dense subfunctors -/

section Vocabulary

open CategoryTheory

variable {C C' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C'] {Y : C ⥤ Type 1}

/-- A ring acting on a rule of groups. -/
class CoeffAction (R : Type*) [Ring R] (F : AbFunctor C) where
  act : R →+* End F

/-- The action on cohomology, through push-forward. -/
instance (R : Type*) [Ring R] (N F : AbFunctor C) [CoeffAction R F] (n : ℕ) : Module R (H N F n) :=
  Module.compHom (H N F n)
    ({ toFun := fun r ↦ H.push N (CoeffAction.act (F := F) r).asHom n
       map_one' := AddMonoidHom.ext fun x ↦ by
         change H.push N (CoeffAction.act (F := F) (1 : R)).asHom n x = x
         rw [map_one]
         exact H.push_id n x
       map_mul' := fun a b ↦ AddMonoidHom.ext fun x ↦ by
         change H.push N (CoeffAction.act (F := F) (a * b)).asHom n x =
           H.push N (CoeffAction.act (F := F) a).asHom n
             (H.push N (CoeffAction.act (F := F) b).asHom n x)
         rw [map_mul]
         exact H.push_comp (CoeffAction.act (F := F) b).asHom (CoeffAction.act (F := F) a).asHom n x
       map_zero' := AddMonoidHom.ext fun x ↦ by
         change H.push N (CoeffAction.act (F := F) (0 : R)).asHom n x = 0
         rw [map_zero]
         exact DFunLike.congr_fun (map_zero (H.pushHom N F n)) x
       map_add' := fun a b ↦ AddMonoidHom.ext fun x ↦ by
         change H.push N (CoeffAction.act (F := F) (a + b)).asHom n x =
           H.push N (CoeffAction.act (F := F) a).asHom n x +
             H.push N (CoeffAction.act (F := F) b).asHom n x
         rw [map_add]
         exact DFunLike.congr_fun (map_add (H.pushHom N F n) _ _) x } :
      R →+* AddMonoid.End (H N F n))

lemma H.smul_eq_push {R : Type*} [Ring R] {N F : AbFunctor C} [CoeffAction R F] {n : ℕ} (r : R)
    (x : H N F n) : r • x = H.push N (CoeffAction.act (F := F) r).asHom n x := rfl

/-- Pull-back as a linear map. -/
def H.mapₗ {R : Type*} [Ring R] {M N : AbFunctor C} (F : AbFunctor C) [CoeffAction R F]
    (α : M ⟶ N) (n : ℕ) : H N F n →ₗ[R] H M F n :=
  { H.map F α n with map_smul' := fun _ x ↦ H.map_push α _ n x }

/-- `α : N' → N` induces bijections in all degrees. -/
def IsCohomEquiv (F : AbFunctor C) {N N' : AbFunctor C} (α : N' ⟶ N) : Prop :=
  ∀ n : ℕ, Function.Bijective (H.map F α n)

/-- A comparison: a change of tests `functor` and a map of coefficients. -/
structure Comparison (F : AbFunctor C) (F' : AbFunctor C') where of ::
  functor : C' ⥤ C
  coeffHom : functor ⋙ F ⟶ F'

abbrev Comparison.id (F : AbFunctor C) : Comparison F F := Comparison.of (𝟭 C) (𝟙 F)

/-- Restrict cochains along the tests, push values, pull points back along `α`. -/
def Comparison.pull {F : AbFunctor C} {F' : AbFunctor C'} (c : Comparison F F') {N : AbFunctor C}
    {N' : AbFunctor C'} (α : N' ⟶ c.functor ⋙ N) (n : ℕ) : H N F n →+ H N' F' n :=
  (H.map F' α n).comp ((H.push (c.functor ⋙ N) c.coeffHom n).comp (H.restrict c.functor n))

/-- The map of free rules induced by `u : Y' ⟶ Y ∘ φ`. -/
abbrev freeAbMap {φ : C' ⥤ C} {Y' : C' ⥤ Type 1} (u : Y' ⟶ φ ⋙ Y) :
    freeAb.obj Y' ⟶ φ ⋙ freeAb.obj Y :=
  freeAb.map u

/-- The subfunctor `U ∘ φ` of `Y ∘ φ`. -/
def _root_.CategoryTheory.Subfunctor.whisker {C C' : Type*} [Category C] [Category C']
    {Y : C ⥤ Type 1} (U : Subfunctor Y) (φ : C' ⥤ C) : Subfunctor (φ ⋙ Y) where
  obj A := U.obj (φ.obj A)
  map f := U.map (φ.map f)

/-- Over every point `h_A → Y` the inclusion of the preimage of `U` is an equivalence for `F`. -/
def IsCohomDense (F : AbFunctor C) (U : Subfunctor Y) : Prop :=
  ∀ (A : C) (y : Y.obj A), IsCohomEquiv F (freeAb.map (U.preimage (pointMap y)).ι)

/-! ### Cutting along idempotents, Zariski descent -/

variable (ι : C ⥤ CommRingCat.{0})

/-- `π : A ⟶ B` is the quotient by `e`: it kills `e`, is universal for that, is onto on rings, and
its kernel lies in `(e)`. -/
def IsQuotientByElem {A B : C} (e : ι.obj A) (π : A ⟶ B) : Prop :=
  ι.map π e = 0 ∧
  (∀ (B' : C) (f : A ⟶ B'), ι.map f e = 0 → ∃! g : B ⟶ B', π ≫ g = f) ∧
  Function.Surjective (ι.map π) ∧
  RingHom.ker (ι.map π).hom ≤ Ideal.span {e}

/-- The tests can be cut along idempotents, and `F` turns products of two rings into products. -/
structure HasPartitions (F : AbFunctor C) : Prop where
  exists_quotient (A : C) (e : ι.obj A) :
      IsIdempotentElem e → e ≠ 1 → ∃ B π, IsQuotientByElem ι (B := B) e π
  bijective_prod {A B₁ B₂ : C} (π₁ : A ⟶ B₁) (π₂ : A ⟶ B₂) :
      Function.Bijective (fun x : ι.obj A ↦ (ι.map π₁ x, ι.map π₂ x)) →
      Function.Bijective fun x : F.obj A ↦ (F.map π₁ x, F.map π₂ x)

/-- Near every maximal ideal of the ring of `A`, a point of `Y(A)` lies in `U`. -/
abbrev IsZariskiLocallyTop (U : Subfunctor Y) : Prop :=
  ∀ (A : C) (y : Y.obj A) (m : Ideal (ι.obj A)), m.IsMaximal →
    ∃ a ∉ m, ∀ (B : C) (f : A ⟶ B), IsUnit (ι.map f a) → Y.map f y ∈ U.obj B

/-- Subfunctors that are Zariski locally everything are dense. -/
def HasZariskiDescent (F : AbFunctor C) : Prop :=
  ∀ ⦃Y : C ⥤ Type 1⦄ ⦃U : Subfunctor Y⦄, IsZariskiLocallyTop ι U → IsCohomDense F U

lemma IsZariskiLocallyTop.whisker {ι : C ⥤ CommRingCat.{0}} {U : Subfunctor Y}
    (h : IsZariskiLocallyTop ι U) (φ : C' ⥤ C) :
    IsZariskiLocallyTop (φ ⋙ ι) (U.whisker φ) := fun A y m hm ↦
  let ⟨a, ha, H⟩ := h (φ.obj A) y m hm
  ⟨a, ha, fun B f ↦ H (φ.obj B) (φ.map f)⟩

end Vocabulary

/-! ## Test rings and locally constant coefficients -/

section Tests

open CategoryTheory

variable (A : Type*) [CommRing A]

/-- A local domain in which every monic polynomial of positive degree has a root. -/
class IsAbsIntegrallyClosedLocal extends IsDomain A, IsLocalRing A, IsAbsIntegrallyClosed A

/-- For `f : A → R`: any `a, b : R` are comparable for divisibility after splitting by an
idempotent of `A`. -/
def IsComparableRing {A R : Type*} [Mul A] [CommRing R] (f : A → R) : Prop :=
  ∀ a b : R, ∃ e : A, IsIdempotentElem e ∧ a ∣ f e * b ∧ b ∣ (1 - f e) * a

/-- Test rings: reduced, absolutely integrally closed, divisibility total up to an idempotent. -/
structure IsTest : Prop extends IsAbsIntegrallyClosed A where
  isComparableRing : IsComparableRing (fun a : A ↦ a)
  isReduced : IsReduced A

/-- The category of test rings. (Not `New.TestRing k`, the local `k`-algebras.) -/
abbrev TestRing : Type 1 := ObjectProperty.FullSubcategory (C := CommRingCat.{0}) (IsTest ·)

abbrev testIncl : TestRing ⥤ CommRingCat.{0} := ObjectProperty.ι _

/-- Rules of points on commutative rings. -/
abbrev PointFunctor : Type 2 := CommRingCat.{0} ⥤ Type 1

/-! ### Locally constant functions as orthogonal idempotents -/

section Step

variable (R : Type) [CommRing R] (Λ : Type) [AddCommGroup Λ]

open AddMonoidAlgebra in
/-- Elements `u = ∑ e_λ [λ]` of the group ring with `Δu = u ⊗ u` and `ε u = 1`: exactly the
families of orthogonal idempotents `e_λ` with sum `1`, i.e. locally constant `Spec R → Λ`. -/
def stepGroup : Subgroup (AddMonoidAlgebra R Λ)ˣ :=
  MonoidHom.eqLocus
      (Units.map (mapDomainRingHom R ((AddMonoidHom.id Λ).prod (AddMonoidHom.id Λ))).toMonoidHom)
      (Units.map (mapDomainRingHom R (AddMonoidHom.inl Λ Λ)).toMonoidHom *
        Units.map (mapDomainRingHom R (AddMonoidHom.inr Λ Λ)).toMonoidHom) ⊓
    (Units.map (mapDomainRingHom R (0 : Λ →+ PUnit.{1})).toMonoidHom).ker

/-- Locally constant `Λ`-valued functions on `Spec R`; sum of functions is product in `R[Λ]`. -/
abbrev StepFn : Type := Additive (stepGroup R Λ)

variable {R Λ} {S : Type} [CommRing S]

/-- Change of rings: apply `f` to the idempotents. -/
def StepFn.map (f : R →+* S) : StepFn R Λ →+ StepFn S Λ :=
  MonoidHom.toAdditive
    (((Units.map (AddMonoidAlgebra.mapRingHom Λ f).toMonoidHom).comp (stepGroup R Λ).subtype
      ).codRestrict (stepGroup S Λ) fun u ↦ by
        sorry) -- `mapRingHom f` commutes with `mapDomain`

/-- The idempotents `e_λ`. -/
def StepFn.idem (u : StepFn R Λ) (a : Λ) : R :=
  ((Additive.toMul u).1 : AddMonoidAlgebra R Λ).coeff a

lemma StepFn.idem_mul_idem [DecidableEq Λ] (u : StepFn R Λ) (a b : Λ) :
    u.idem a * u.idem b = if a = b then u.idem a else 0 := by
  sorry -- coefficient at `(a, b)` of `Δu = u ⊗ u`

lemma StepFn.sum_idem (u : StepFn R Λ) :
    (((Additive.toMul u).1 : AddMonoidAlgebra R Λ).coeff.sum fun _ e ↦ e) = 1 := by
  sorry -- `ε u = 1`

/-- The function equal to `a` on `D(e)` and `0` elsewhere: `e [a] + (1 - e) [0]`. -/
def StepFn.indicator (a : Λ) (e : R) (he : IsIdempotentElem e) : StepFn R Λ :=
  Additive.ofMul ⟨⟨AddMonoidAlgebra.single a e + AddMonoidAlgebra.single 0 (1 - e),
      AddMonoidAlgebra.single (-a) e + AddMonoidAlgebra.single 0 (1 - e),
      by sorry, by sorry⟩, -- `e² = e`, `e (1 - e) = 0`
    by sorry⟩ -- group-like and augmentation one

/-- Every step function is a finite sum of indicators. -/
lemma StepFn.mem_of_indicator {T : AddSubgroup (StepFn R Λ)}
    (h : ∀ (a : Λ) (e : R) (he : IsIdempotentElem e), StepFn.indicator a e he ∈ T)
    (y : StepFn R Λ) : y ∈ T := by
  sorry -- `y = ∑ over the finite support of indicator a (idem a)`

/-- Step functions are the locally constant functions on the spectrum, naturally in the ring. -/
lemma StepFn.exists_equiv_locallyConstant :
    ∃ e : ∀ (R : Type) [CommRing R], StepFn R Λ ≃+ LocallyConstant (PrimeSpectrum R) Λ,
      ∀ (R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (u : StepFn R Λ)
        (x : PrimeSpectrum S), e S (StepFn.map f u) x = e R u (PrimeSpectrum.comap f x) := by
  sorry -- the value at a prime `p` is the unique `a` with `e_a ∉ p`

end Step

/-- Locally constant functions on `Spec A` are generated by `a` on `D(e)`, `0` elsewhere. (The
`StepFn` form is `StepFn.mem_of_indicator`.) Induction on the number of nonzero values: cut off one
value at a time. -/
lemma locallyConstant_mem_of_indicator {A : Type*} [CommRing A] {Λ : Type*} [AddCommGroup Λ]
    {S : AddSubgroup (LocallyConstant (PrimeSpectrum A) Λ)}
    (h : ∀ (a : Λ) (e : A) (he : IsIdempotentElem e),
      LocallyConstant.indicator (LocallyConstant.const (PrimeSpectrum A) a)
        (PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩) ∈ S)
    (y : LocallyConstant (PrimeSpectrum A) Λ) : y ∈ S := by
  classical
  have key : ∀ (s : Finset Λ) (y : LocallyConstant (PrimeSpectrum A) Λ),
      (∀ p, y p ≠ 0 → y p ∈ s) → y ∈ S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro y hy
      have h0 : y = 0 := LocallyConstant.ext fun p ↦ by_contra fun hp ↦ by simpa using hy p hp
      exact h0 ▸ S.zero_mem
    | insert a s _ ih =>
      intro y hy
      obtain ⟨e, he, hfib⟩ :=
        PrimeSpectrum.isClopen_iff.mp (y.isLocallyConstant.isClopen_fiber a)
      have hU : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
        PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
      set z := LocallyConstant.indicator (LocallyConstant.const (PrimeSpectrum A) a) hU
      have hrest : y - z ∈ S := by
        refine ih _ fun p hp ↦ ?_
        by_cases hpa : y p = a
        · have hmem : p ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) := hfib ▸ hpa
          have hz : z p = a := LocallyConstant.indicator_of_mem _ hU hmem
          exact absurd (show y p - z p = 0 by rw [hz, hpa, sub_self]) hp
        · have hmem : p ∉ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) := hfib ▸ hpa
          have hz : z p = 0 := LocallyConstant.indicator_of_notMem _ hU hmem
          have hyz : (y - z) p = y p := by
            change y p - z p = y p
            rw [hz, sub_zero]
          rw [hyz] at hp ⊢
          exact (Finset.mem_insert.1 (hy p hp)).resolve_left hpa
      have := add_mem hrest (h a e he : z ∈ S)
      rwa [sub_add_cancel] at this
  exact key y.range_finite.toFinset y fun p _ ↦ by simp

/-- `A ↦` locally constant functions `Spec A → Λ`. -/
def locConstSpec (Λ : AddCommGrpCat.{0}) : CommRingCat.{0} ⥤ AddCommGrpCat.{0} where
  obj A := AddCommGrpCat.of (StepFn A Λ)
  map f := AddCommGrpCat.ofHom (StepFn.map f.hom)
  map_id A := by sorry -- `mapRingHom id = id`
  map_comp f g := by sorry -- `mapRingHom (g ∘ f) = mapRingHom g ∘ mapRingHom f`

/-- A rule of small groups, one universe up. -/
def liftCoeff {C : Type 1} [Category.{0, 1} C] (F : C ⥤ AddCommGrpCat.{0}) : AbFunctor C :=
  F ⋙ AddCommGrpCat.uliftFunctor

/-- The constant sheaf `Λ` on test rings. -/
def locConstCoeff (Λ : AddCommGrpCat.{0}) : AbFunctor TestRing :=
  liftCoeff (testIncl ⋙ locConstSpec Λ)

variable {X Y : PointFunctor} (u : X ⟶ Y) (Λ : AddCommGrpCat.{0})

abbrev mapOnTests : testIncl ⋙ X ⟶ testIncl ⋙ Y := testIncl.whiskerLeft u

/-- `u^* : Hⁿ(Y, Λ) → Hⁿ(X, Λ)`. -/
abbrev TestCohomology.map (n : ℕ) :
    H (freeAb.obj (testIncl ⋙ Y)) (locConstCoeff Λ) n →+
      H (freeAb.obj (testIncl ⋙ X)) (locConstCoeff Λ) n :=
  H.map (locConstCoeff Λ) (freeAb.map (mapOnTests u)) n

abbrev IsTestCohomEquiv : Prop := IsCohomEquiv (locConstCoeff Λ) (freeAb.map (mapOnTests u))

abbrev HasCohomDenseImage : Prop :=
  IsCohomDense (locConstCoeff Λ) (Subfunctor.range (mapOnTests u))

/-! ### Rules of points over a ring -/

variable {R B : CommRingCat.{0}} (s : X ⟶ reprBy R) (I : Set R) (φ : R ⟶ B)

/-- Rules of points over `Spec R`; this replaces schemes over `R`. -/
abbrev SpaceOver (R : CommRingCat.{0}) := Over (reprBy R : PointFunctor)

/-- The structure map of a point. -/
def baseRingMap (x : X.obj B) : R ⟶ B := (s.app B x).down

@[simp]
lemma baseRingMap_map {B' : CommRingCat} (f : B ⟶ B') (x : X.obj B) :
    baseRingMap s (X.map f x) = baseRingMap s x ≫ f :=
  congrArg ULift.down (NatTrans.naturality_apply s f x)

/-- Points whose structure map kills `I`. -/
def zeroPoints : Subfunctor X where
  obj _ := {x | ∀ a ∈ I, baseRingMap s x a = 0}
  map f x hx a ha := by
    rw [baseRingMap_map, CommRingCat.comp_apply, hx a ha, map_zero]

/-- Points whose structure map makes `I` invertible. -/
def unitPoints : Subfunctor X where
  obj _ := {x | ∀ a ∈ I, IsUnit (baseRingMap s x a)}
  map f x hx a ha := by
    rw [baseRingMap_map, CommRingCat.comp_apply]
    exact (hx a ha).map f.hom

/-- Base change `X ×_{Spec R} Spec B`. -/
abbrev baseChangeOf : PointFunctor := fibreProd s (reprMap φ)

end Tests

/-! ## Stability of test rings -/

section TestRings

open IsLocalRing

universe u

variable {A : Type u} {B : Type*} [CommRing A] [CommRing B] {M : Submonoid A} {f : A →+* B}
  (K : Type*) [Field K] [IsAlgClosed K]

instance : IsAbsIntegrallyClosedLocal K := {}

instance (V : ValuationSubring K) : IsAbsIntegrallyClosedLocal V :=
  { IsAbsIntegrallyClosed.of_isIntegrallyClosedIn K (B := V) with }

/-- With total divisibility, finitely many members of an ideal have a common divisor in it, so an
element of the extended ideal is divisible by the image of a single member. -/
lemma exists_map_dvd_of_mem_map [PreValuationRing A] {J : Ideal A} {x : B}
    (hx : x ∈ Ideal.map f J) : ∃ i ∈ J, f i ∣ x := by
  sorry -- induction over the span: of two generators one divides the other

lemma isTest_of_preValuationRing [IsDomain A] [PreValuationRing A] [IsAbsIntegrallyClosed A] :
    IsTest A := by
  refine { ‹IsAbsIntegrallyClosed A› with isComparableRing := fun a b ↦ ?_, isReduced := inferInstance }
  rcases ValuationRing.dvd_total a b with h | h
  exacts [⟨1, IsIdempotentElem.one, (one_mul b).symm ▸ h, by simp⟩,
    ⟨0, IsIdempotentElem.zero, by simp, by simpa using h⟩]

lemma IsTest.pi {ι : Type*} {R : ι → Type*} [∀ i, CommRing (R i)] (h : ∀ i, IsTest (R i)) :
    IsTest (∀ i, R i) := by
  have : ∀ i, IsReduced (R i) := fun i ↦ (h i).isReduced
  refine { exists_root := fun P hP hd ↦ ?_, isComparableRing := fun a b ↦ ?_,
           isReduced := inferInstance }
  · have (i : ι) : ∃ x : R i, (P.map (Pi.evalRingHom R i)).IsRoot x := by
      obtain ⟨x, hx⟩ := (h i).toIsAbsIntegrallyClosed.exists_eval₂_eq_zero (Pi.evalRingHom R i) hP hd
      exact ⟨x, by rwa [Polynomial.IsRoot, Polynomial.eval_map]⟩
    choose x hx using this
    refine ⟨x, funext fun i ↦ ?_⟩
    have := Polynomial.eval_map_apply (p := P) (Pi.evalRingHom R i) x
    exact this.symm.trans (hx i)
  · choose e he h₁ h₂ using fun i ↦ (h i).isComparableRing (a i) (b i)
    exact ⟨e, funext he, pi_dvd_iff.2 h₁, pi_dvd_iff.2 h₂⟩

/-- Comparability passes along a map that is onto up to units. -/
lemma IsTest.isComparableRing_of_associated (h : IsTest A)
    (hf : ∀ y : B, ∃ x : A, Associated (f x) y) : IsComparableRing f := by
  intro y z
  obtain ⟨a, ha⟩ := hf y
  obtain ⟨b, hb⟩ := hf z
  obtain ⟨e, he, hab, hba⟩ := h.isComparableRing a b
  refine ⟨e, he, ?_, ?_⟩
  · refine ha.symm.dvd.trans (Dvd.dvd.trans ?_ (mul_dvd_mul_left (f e) hb.dvd))
    rw [← map_mul]; exact map_dvd f hab
  · refine hb.symm.dvd.trans (Dvd.dvd.trans ?_ (mul_dvd_mul_left (1 - f e) ha.dvd))
    rw [← map_one f, ← map_sub, ← map_mul]; exact map_dvd f hba

lemma IsComparableRing.id (h : IsComparableRing f) : IsComparableRing (fun b : B ↦ b) := by
  intro a b
  obtain ⟨e, he, h'⟩ := h a b
  exact ⟨f e, he.map f, h'⟩

/-- Numerators: `x/s` differs from `x` by the unit `s`. -/
lemma exists_associated_localization (y : Localization M) :
    ∃ x : A, Associated (algebraMap A (Localization M) x) y := by
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M y
  refine ⟨x, Associated.symm ⟨(IsLocalization.map_units (Localization M) s).unit, ?_⟩⟩
  exact IsLocalization.mk'_spec _ x s

lemma IsTest.localization (h : IsTest A) : IsTest (Localization M) := by
  have := h.isReduced
  have := h.toIsAbsIntegrallyClosed
  exact { IsAbsIntegrallyClosed.of_isLocalization (B := Localization M) M with
    isComparableRing := (h.isComparableRing_of_associated exists_associated_localization).id
    isReduced := inferInstance }

lemma IsTest.quotient (h : IsTest A) {J : Ideal A} (hJ : J.IsRadical) : IsTest (A ⧸ J) := by
  have := h.toIsAbsIntegrallyClosed
  have hs : Function.Surjective (Ideal.Quotient.mk J) := Ideal.Quotient.mk_surjective
  exact { IsAbsIntegrallyClosed.of_surjective hs with
    isComparableRing := (h.isComparableRing_of_associated fun y ↦
      let ⟨x, hx⟩ := hs y; ⟨x, by rw [← hx]⟩).id
    isReduced := (Ideal.isRadical_iff_quotient_reduced J).1 hJ }

/-- Local rings of test rings are valuation rings of algebraically closed fields. -/
lemma IsTest.exists_valuationSubring_atPrime (h : IsTest A) (p : Ideal A) [p.IsPrime] :
    let L := Localization.AtPrime p
    IsAbsIntegrallyClosedLocal L ∧ PreValuationRing L ∧
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (O : ValuationSubring K) (_ : Algebra A O),
      IsLocalization.AtPrime O p := by
  sorry -- in a local ring an idempotent is `0` or `1`: divisibility total, hence a domain

instance [IsAbsIntegrallyClosedLocal A] : IsAlgClosed (ResidueField A) :=
  IsAbsIntegrallyClosed.isAlgClosed
    (IsAbsIntegrallyClosed.of_surjective (A := A) (residue_surjective (R := A)))

end TestRings

/-! ## Module coefficients and points of spaces over `R` in `k`-algebras -/

section AlgebraPoints

open CategoryTheory

variable {k : Type} [CommRing k] {C : Type 1} [Category.{0, 1} C] (F : C ⥤ ModuleCat.{0} k)

def moduleCoeff : AbFunctor C := liftCoeff (F ⋙ forget₂ (ModuleCat.{0} k) AddCommGrpCat)

instance : CoeffAction k (moduleCoeff F) where
  act :=
    { toFun := fun r ↦ End.of
        { app := fun A ↦ AddCommGrpCat.ofHom
            { toFun := fun x ↦ ⟨(r • (show F.obj A from x.down) : F.obj A)⟩
              map_zero' := by sorry -- `r • 0 = 0` under `ULift`
              map_add' := fun x y ↦ by sorry } -- `smul_add`
          naturality := fun A B f ↦ by sorry } -- `F.map f` is `k`-linear
      map_one' := by sorry
      map_mul' := fun a b ↦ by sorry
      map_zero' := by sorry
      map_add' := fun a b ↦ by sorry }

/-- Small commutative `k`-algebras. -/
abbrev CommAlg (k : Type) [CommRing k] : Type 1 := CommAlgCat.{0, 0} k

abbrev CommAlg.homOfRingHom {A T : CommAlg k} (f : A →+* T)
    (e : ∀ r : k, f (algebraMap k A r) = algebraMap k T r) : A ⟶ T :=
  CommAlgCat.ofHom ⟨f, e⟩

variable (k) (k' : Type) [CommRing k'] [Algebra k k'] (R : CommRingCat.{0}) [Algebra R k]

/-- A `k'`-algebra regarded as a `k`-algebra. -/
def restrictAlg : CommAlg k' ⥤ CommAlg k where
  obj A :=
    letI : Algebra k A := ((algebraMap k' A).comp (algebraMap k k')).toAlgebra
    CommAlgCat.of k A
  map {A B} f :=
    letI : Algebra k A := ((algebraMap k' A).comp (algebraMap k k')).toAlgebra
    letI : Algebra k B := ((algebraMap k' B).comp (algebraMap k k')).toAlgebra
    CommAlgCat.ofHom
      { f.hom.toRingHom with
        commutes' := fun r ↦ f.hom.commutes (algebraMap k k' r) }

/-- The structure map `R → k → A`. -/
def structureHom (A : CommAlg k) : R ⟶ CommRingCat.of A :=
  CommRingCat.ofHom ((algebraMap k A).comp (algebraMap R k))

/-- `A ↦ X(A)`: the points of `X` over `Spec R` with values in the `k`-algebra `A`. -/
def algPoints : SpaceOver R ⥤ CommAlg k ⥤ Type 1 where
  obj Z :=
    { obj := fun A ↦ {z : Z.left.obj (CommRingCat.of A) //
        Z.hom.app _ z = ULift.up (structureHom k R A)}
      map := fun {A B} f ↦ ↾fun z ↦ ⟨Z.left.map (CommRingCat.ofHom f.hom.toRingHom) z.1, by
        sorry⟩ -- naturality of the structure map, `f` is a `k`-algebra map
      map_id := fun A ↦ by sorry -- `Z.left.map_id`
      map_comp := fun f g ↦ by sorry } -- `Z.left.map_comp`
  map u :=
    { app := fun A ↦ ↾fun z ↦ ⟨u.left.app _ z.1, by sorry⟩ -- `Over.w u`
      naturality := fun A B f ↦ by sorry } -- naturality of `u`
  map_id Z := by sorry
  map_comp u v := by sorry

abbrev algPointsOf : SpaceOver R → CommAlg k ⥤ Type 1 := (algPoints k R).obj

/-- For a space over `R`, the map to `h_R`: a point goes to its structure map `R → B`. -/
abbrev pointsToBase (Z : SpaceOver R) : Z.left ⟶ reprBy R := Z.hom

/-- `Spec A` over `Spec R`, contravariantly in the `k`-algebra `A`. -/
def specAlg : CommAlg k ⥤ (SpaceOver R)ᵒᵖ where
  obj A := Opposite.op (Over.mk (reprMap (structureHom k R A)))
  map {A B} f := (Over.homMk (reprMap (CommRingCat.ofHom f.hom.toRingHom)) (by
    have e : structureHom k R A ≫ CommRingCat.ofHom f.hom.toRingHom = structureHom k R B :=
      CommRingCat.hom_ext (RingHom.ext fun r ↦ f.hom.commutes (algebraMap R k r))
    rw [← e]
    exact (reprFunctor.map_comp _ _).symm)).op
  map_id A := by
    apply Quiver.Hom.unop_inj
    exact Over.OverMorphism.ext (reprFunctor.map_id (Opposite.op (CommRingCat.of A)))
  map_comp f g := by
    apply Quiver.Hom.unop_inj
    exact Over.OverMorphism.ext (reprFunctor.map_comp (CommRingCat.ofHom g.hom.toRingHom).op
      (CommRingCat.ofHom f.hom.toRingHom).op)

/-- Yoneda: an `A`-point of `Z` over `R` is a map `Spec A → Z` over `Spec R`. -/
def algPointsEquiv (Z : SpaceOver R) (A : CommAlg k) :
    (((specAlg k R).obj A).unop ⟶ Z) ≃ (algPointsOf k R Z).obj A where
  toFun g := ⟨uliftCoyonedaEquiv g.left, by
    change uliftCoyonedaEquiv (g.left ≫ Z.hom) = _
    erw [Over.w g]
    change ULift.up (structureHom k R A ≫ 𝟙 _) = _
    rw [Category.comp_id]⟩
  invFun z := Over.homMk (pointMap z.1) (by
    ext T g
    change Z.hom.app T (Z.left.map g.down z.1) = ULift.up (structureHom k R A ≫ g.down)
    rw [NatTrans.naturality_apply, z.2]
    rfl)
  left_inv g := Over.OverMorphism.ext (uliftCoyonedaEquiv.symm_apply_apply g.left)
  right_inv z := Subtype.ext (uliftCoyonedaEquiv.apply_symm_apply z.1)

end AlgebraPoints

/-! ## Tangent polynomials, congruence relations, Galois coverings -/

section LocalTerms

open CategoryTheory TrivSqZeroExt Matrix

variable {k : Type} [CommRing k] {R : CommRingCat.{0}} [Algebra R k] {Z W : SpaceOver R}
  {A B : CommAlg k} (c : W ⟶ Z)

/-- `k ⊕ M`, the dual numbers with `M² = 0`, as a `k`-algebra. -/
abbrev SqZeroExt.alg (M : Type) [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
    [IsCentralScalar k M] : CommAlg k := CommAlgCat.of k (TrivSqZeroExt k M)

/-- `(a, m) ↦ a`. -/
def SqZeroExt.fst {M : Type} [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    SqZeroExt.alg (k := k) M ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (fstHom k k M)

abbrev PointsIn (X : SpaceOver R) (A : CommAlg k) : Type 1 := (algPointsOf k R X).obj A

abbrev PointsIn.map (φ : A ⟶ B) : PointsIn W A → PointsIn W B :=
  fun x ↦ (algPointsOf k R W).map φ x

/-- The projection `k ⊕ M → k` is onto and its kernel ideal has square zero. -/
lemma fst_surjective_and_kerIdeal_sq_eq_bot {k M : Type*} [CommRing k] [AddCommGroup M]
    [Module k M] [Module kᵐᵒᵖ M] [IsCentralScalar k M] :
    Function.Surjective (TrivSqZeroExt.fst : TrivSqZeroExt k M → k) ∧
      TrivSqZeroExt.kerIdeal k M ^ 2 = ⊥ :=
  ⟨fun a ↦ ⟨TrivSqZeroExt.inl a, TrivSqZeroExt.fst_inl M a⟩, TrivSqZeroExt.kerIdeal_sq k M⟩

/-- `φ ↦ ∑ φᵢ xᵢ`. -/
def pairWith {d : ℕ} (x : Fin d → k) : (Fin d → k) →ₗ[k] k := ∑ i, x i • LinearMap.proj i

/-- `P(t) = P(0) det(1 - t M)`, where `M = (dc)⁻¹du` at the coincidence over `y`. In coordinates:
the tangent space is `kᵈ`, the point `v` with values in `k ⊕ (kᵈ)^*` gives a tangent vector
`f x` for each `x ∈ kᵈ`; `c` is injective on these and `u(f x) = c(f (M x))`. -/
def IsTangentPoly {W Z : CommAlg k ⥤ Type 1} (d : ℕ) (c u : W ⟶ Z)
    (y : W.obj (CommAlgCat.of k k)) (P : Polynomial k) : Prop :=
  ∃ (v : W.obj (SqZeroExt.alg (k := k) (Fin d → k))) (M : Matrix (Fin d) (Fin d) k),
    let f : (Fin d → k) → W.obj (SqZeroExt.alg (k := k) k) := fun x ↦
      W.map (CommAlgCat.ofHom (TrivSqZeroExt.map (pairWith x))) v
    W.map SqZeroExt.fst v = y ∧
    Function.Injective (fun x ↦ c.app _ (f x)) ∧
    (∀ x, u.app _ (f x) = c.app _ (f (M *ᵥ x))) ∧
    ∀ t : k, P.eval t = P.eval 0 * (1 - t • M).det

/-- The local terms of `∑ aᵢ [uᵢ]` add to zero in weight `h`. -/
def IsNullFamily {k I : Type} [Field k] [Algebra R k] (u : I → (W ⟶ Z)) (a : I →₀ k) (d h : ℕ) :
    Prop :=
  ∀ c : W ⟶ Z,
    let S : Set ((_ : a.support) × PointsIn W (CommAlgCat.of k k)) :=
      {y | ((algPoints k R).map c).app _ y.2 = ((algPoints k R).map (u y.1)).app _ y.2}
    ∀ P : (_ : a.support) × PointsIn W (CommAlgCat.of k k) → Polynomial k,
      (∀ y ∈ S,
        IsTangentPoly d ((algPoints k R).map c) ((algPoints k R).map (u y.1)) y.2 (P y) ∧
        (P y).eval 1 ≠ 0) →
      S.Finite ∧ ∑ᶠ y ∈ S, a y.1 * (P y).coeff h / (P y).eval 1 = 0

/-- `∑ mᵢ [uᵢ(Fr^{aᵢ} x)] = 0` for every point `x` of `W` in characteristic `p` over `𝔭`. -/
def CongruenceRelation {I : Type*} [Fintype I] (m : I → ℤ) (𝔭 : Set R) (p : ℕ)
    [Fact (Nat.Prime p)] (a : I → ℕ) (u : I → (W ⟶ Z)) : Prop :=
  ∀ (K : Type) [Field K] [CharP K p] (x : W.left.obj (CommRingCat.of K)),
    (∀ r ∈ 𝔭, (baseRingMap W.hom x).hom r = 0) →
    Cancels m fun i ↦ (u i).left.app _
      (W.left.map (CommRingCat.ofHom (iterateFrobenius K p (a i))) x)

/-- `c : W → Z` is a Galois covering with group `Δ`: `Δ` acts over `Z`, every point of `Z` in a
field lifts after a field extension, and in characteristic `0` fibres are `Δ`-torsors. -/
structure IsGaloisCovering {Δ : FiniteGrp.{0}} (a : Δ →* CategoryTheory.End W) : Prop where
  comp_eq (δ : Δ) : (a δ).asHom ≫ c = c
  surjective (K : Type) [Field K] (z : Z.left.obj (CommRingCat.of K)) :
    ∃ (L : Type) (_ : Field L) (φ : K →+* L) (w : W.left.obj (CommRingCat.of L)),
      c.left.app _ w = Z.left.map (CommRingCat.ofHom φ) z
  torsor (K : Type) [Field K] [CharZero K] (x y : W.left.obj (CommRingCat.of K)) :
    c.left.app _ x = c.left.app _ y → ∃! g : Δ, (a g).asHom.left.app _ x = y

/-- The affine model of a Galois covering: with Galois coordinates on the functions `B`, two field
points that agree on invariants differ by exactly one element of the group. -/
lemma existsUnique_of_isGaloisCoordinates {G B I L : Type*} [Group G] [Fintype G] [DecidableEq G]
    [CommRing B] [MulSemiringAction G B] [Fintype I] {x y : I → B}
    (h : IsGaloisCoordinates (G := G) x y) [Field L] (φ ψ : B →+* L)
    (hinv : ∀ b : B, φ (orbitSum (G := G) b) = ψ (orbitSum (G := G) b)) :
    ∃! g : G, ∀ b : B, ψ b = φ (g • b) := by
  obtain ⟨g, hg⟩ := h.exists_apply_eq_of_apply_eq φ ψ hinv
  exact ⟨g, hg, fun g' hg' ↦ h.eq_of_apply_smul_eq φ fun b ↦ (hg' b).symm.trans (hg b)⟩

end LocalTerms

/-! ## Cokernels, relative chains, representable sources -/

section Representable

open CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] {F M N : C ⥤ AddCommGrpCat.{1}} {Y : C ⥤ Type 1}
  {α : M ⟶ N} {g : N ⟶ F}

lemma exact_of_app (h : ∀ A : C, Function.Exact (α.app A) (g.app A)) : α ≫ g = 0 := by
  ext A x
  exact (h A).apply_apply_eq_zero x

lemma shortExact_of_app (h_inj : ∀ A : C, Function.Injective (α.app A))
    (h_exact : ∀ A : C, Function.Exact (α.app A) (g.app A))
    (h_surj : ∀ A : C, Function.Surjective (g.app A)) : IsShortExact α g :=
  ⟨h_inj, h_exact, h_surj⟩

/-- The cokernel, object by object. -/
def abCoker (α : M ⟶ N) : C ⥤ AddCommGrpCat.{1} where
  obj A := AddCommGrpCat.of (N.obj A ⧸ (α.app A).hom.range)
  map {A B} f := AddCommGrpCat.ofHom (QuotientAddGroup.map _ _ (N.map f).hom (by
    rintro _ ⟨x, rfl⟩
    exact ⟨M.map f x, NatTrans.naturality_apply α f x⟩))
  map_id A := by
    refine AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ (DFunLike.ext _ _ fun x ↦ ?_))
    change QuotientAddGroup.mk (N.map (𝟙 A) x) = QuotientAddGroup.mk x
    simp
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ (DFunLike.ext _ _ fun x ↦ ?_))
    change QuotientAddGroup.mk (N.map (f ≫ g) x) = QuotientAddGroup.mk (N.map g (N.map f x))
    simp

def abCoker.π (α : M ⟶ N) : N ⟶ abCoker α where
  app A := AddCommGrpCat.ofHom (QuotientAddGroup.mk' (α.app A).hom.range)

lemma abCoker.π_surjective (α : M ⟶ N) (A : C) : Function.Surjective ((abCoker.π α).app A) :=
  QuotientAddGroup.mk_surjective

instance (α : M ⟶ N) : Epi (abCoker.π α) := by
  have (A : C) : Epi ((abCoker.π α).app A) :=
    (AddCommGrpCat.epi_iff_surjective _).2 (abCoker.π_surjective α A)
  exact NatTrans.epi_of_epi_app _

lemma abCoker.shortExact (α : M ⟶ N) (h : ∀ A, Function.Injective (α.app A)) :
    IsShortExact α (abCoker.π α) :=
  ⟨h, fun _ _ ↦ QuotientAddGroup.eq_zero_iff _, abCoker.π_surjective α⟩

def abCoker.desc (f : N ⟶ F) (h : α ≫ f = 0) : abCoker α ⟶ F where
  app A := AddCommGrpCat.ofHom (QuotientAddGroup.lift (α.app A).hom.range (f.app A).hom (by
    rintro _ ⟨x, rfl⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h A) x))
  naturality A B u := by
    refine AddCommGrpCat.hom_ext (QuotientAddGroup.addMonoidHom_ext _ (DFunLike.ext _ _ fun x ↦ ?_))
    exact NatTrans.naturality_apply f u x

/-- `ℤ[Y]/ℤ[U]`, free on the points outside `U`. -/
def relFreeAb (U : Subfunctor Y) : C ⥤ AddCommGrpCat.{1} := abCoker (freeAb.map U.ι)

def relFreeAb.π (U : Subfunctor Y) : freeAb.obj Y ⟶ relFreeAb U := abCoker.π (freeAb.map U.ι)

abbrev relFreeAb.mk (U : Subfunctor Y) {A : C} (x : Y.obj A) : (relFreeAb U).obj A :=
  (relFreeAb.π U).app A (FreeAbelianGroup.of x)

lemma relFreeAb.hom_ext {U : Subfunctor Y} {f g : relFreeAb U ⟶ F}
    (h : ∀ (A : C) (x : Y.obj A), f.app A (relFreeAb.mk U x) = g.app A (relFreeAb.mk U x) :=
      by tauto) : f = g := by
  have : relFreeAb.π U ≫ f = relFreeAb.π U ≫ g := freeAb.hom_ext h
  exact (cancel_epi (abCoker.π (freeAb.map U.ι))).1 this

end Representable

/-! ## Projectivity, dimension shifting and Yoneda composition -/

section Shifting

open CategoryTheory

variable {C : Type 1} [Category.{0, 1} C] {N F G : AbFunctor C}

/-- Contracting homotopy: `(k c)(y; s) = c(id_A; A →y s)`. So `ℤ[h_A]` has no higher cohomology. -/
lemma H.subsingleton_repr (A : C) (F : AbFunctor C) (n : ℕ) :
    Subsingleton (H (freeAb.obj (reprBy A)) F (n + 1)) := by
  sorry -- for a cocycle of functions `c`, `d (k c) = c`, with `k` prepending the point to the string

/-- A product of copies of `ℚ/ℤ`, one for each character of `M`: an injective abelian group
containing `M`. -/
abbrev Cogen (M : Type 1) [AddCommGroup M] : Type 1 := CharacterModule M → AddCircle (1 : ℚ)

/-- Coinduced coefficients `A ↦ ∏_{f : A → B} I(F(B))`. -/
def coind (F : AbFunctor C) : AbFunctor C where
  obj A := AddCommGrpCat.of (∀ (B : C), (A ⟶ B) → Cogen (F.obj B))
  map f := AddCommGrpCat.ofHom (AddMonoidHom.mk' (fun x B g ↦ x B (f ≫ g)) fun _ _ ↦ rfl)
  map_id A := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ funext fun B ↦ funext fun g ↦ ?_)
    change x B (𝟙 A ≫ g) = x B g
    rw [Category.id_comp]
  map_comp f g := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ funext fun B ↦ funext fun h ↦ ?_)
    change x B ((f ≫ g) ≫ h) = x B (f ≫ g ≫ h)
    rw [Category.assoc]

/-- `x ↦ (f ↦ evaluation at F(f) x)`. -/
def coindUnit (F : AbFunctor C) : F ⟶ coind F where
  app A := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun x B f (χ : CharacterModule (F.obj B)) ↦ χ (F.map f x))
    fun x y ↦ by
      funext B f χ
      change χ (F.map f (x + y)) = χ (F.map f x) + χ (F.map f y)
      rw [map_add, map_add])
  naturality A B f := by
    refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ funext fun B' ↦ funext fun g ↦
      funext fun χ ↦ ?_)
    change χ (F.map g (F.map f x)) = χ (F.map (f ≫ g) x)
    rw [F.map_comp]
    rfl

lemma coindUnit_injective (F : AbFunctor C) (A : C) :
    Function.Injective ((coindUnit F).app A) := by
  intro x y h
  rw [← sub_eq_zero]
  refine CharacterModule.eq_zero_of_character_apply fun χ ↦ ?_
  have h' : χ (F.map (𝟙 A) x) = χ (F.map (𝟙 A) y) :=
    congrFun (congrFun (congrFun h A) (𝟙 A)) χ
  rw [F.map_id] at h'
  change χ x = χ y at h'
  rw [map_sub, h', sub_self]

/-- Coinduced coefficients with injective values have no higher cohomology. -/
lemma H.subsingleton_coind (N F : AbFunctor C) (n : ℕ) :
    Subsingleton (H N (coind F) (n + 1)) := by
  sorry -- the same prepending homotopy, with values extended using injectivity

lemma coind_shortExact (F : AbFunctor C) :
    IsShortExact (coindUnit F) (abCoker.π (coindUnit F)) :=
  abCoker.shortExact _ (coindUnit_injective F)

lemma H.delta_coind_surjective (N F : AbFunctor C) (n : ℕ) :
    Function.Surjective (H.delta (coind_shortExact F) N n) := by
  intro x
  have := H.subsingleton_coind N F n
  exact ((H.coeffSeq (coind_shortExact F) N).exact_delta_f n x).1 (@Subsingleton.elim _ this _ _)

/-- Induction on classes: degree zero, then connecting maps. -/
lemma H.dimension_shift_induction {P : ∀ {F : AbFunctor C} {n : ℕ}, H N F n → Prop}
    (h₀ : ∀ (F : AbFunctor C) (f : N ⟶ F), P (F := F) (n := 0) (H.mk₀ f))
    (h : ∀ (F₁ F₂ F₃ : AbFunctor C) (α : F₁ ⟶ F₂) (β : F₂ ⟶ F₃) (hS : IsShortExact α β) (n : ℕ)
      (y : H N F₃ n), P y → P (H.delta hS N n y))
    {F : AbFunctor C} {n : ℕ} (x : H N F n) : P x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨f, rfl⟩ := (H.mk₀_bijective (N := N) (F := F)).surjective x
    exact h₀ F f
  | succ n ih =>
    obtain ⟨y, rfl⟩ := H.delta_coind_surjective N F n x
    exact h _ _ _ _ _ (coind_shortExact F) n y (ih y)

/-- Yoneda product `Ext^p(N, F) × Ext^q(F, G) → Ext^{p+q}(N, G)`: push forward in degree `q = 0`,
otherwise write `y = δ z` and compose with `z` first. -/
def H.comp {p : ℕ} (x : H N F p) : (q : ℕ) → (G : AbFunctor C) → H F G q → H N G (p + q)
  | 0, G, y => H.push N (H.homEquiv₀ y) p x
  | q + 1, G, y =>
    H.delta (coind_shortExact G) N (p + q)
      (H.comp x q _ (Function.surjInv (H.delta_coind_surjective F G q) y))

/-- The product is compatible with every connecting map (independent of the chosen lift). -/
lemma H.comp_delta {F₁ F₂ F₃ : AbFunctor C} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} (hS : IsShortExact α β)
    {N G : AbFunctor C} {p q : ℕ} (x : H N G p) (z : H G F₃ q) :
    H.comp x (q + 1) F₁ (H.delta hS G q z) = H.delta hS N (p + q) (H.comp x q F₃ z) := by
  sorry -- map `0 → F₁ → F₂ → F₃ → 0` into the coinduced sequence of `F₁`

end Shifting

/-! ## Laws of the Yoneda product -/

section YonedaLaws

open CategoryTheory

variable {C : Type 1} [Category.{0, 1} C] {M N N' F F' G G' : AbFunctor C}

lemma H.homEquiv₀_mk₀ (f : N ⟶ F) : H.homEquiv₀ (H.mk₀ f) = f :=
  (AddEquiv.ofBijective H.mk₀ H.mk₀_bijective).symm_apply_apply f

lemma H.mk₀_homEquiv₀ (x : H N F 0) : H.mk₀ (H.homEquiv₀ x) = x :=
  (AddEquiv.ofBijective H.mk₀ H.mk₀_bijective).apply_symm_apply x

/-- `x · y` placed in a given degree `n = p + q`; this is the old `x.comp y h`. -/
def H.yoneda {p q n : ℕ} (x : H N F p) (y : H F G q) (h : p + q = n) : H N G n :=
  _root_.cast (congrArg (H N G) h) (H.comp x q G y)

lemma H.yoneda_rfl {p q : ℕ} (x : H N F p) (y : H F G q) : H.yoneda x y rfl = H.comp x q G y := rfl

lemma H.comp_mk₀ {p : ℕ} (x : H N F p) (g : F ⟶ G) :
    H.comp x 0 G (H.mk₀ g) = H.push N g p x := by
  change H.push N (H.homEquiv₀ (H.mk₀ g)) p x = _
  rw [H.homEquiv₀_mk₀]

/-- Right unit and, more generally, composition with a map on the right. -/
lemma H.yoneda_mk₀ {p : ℕ} (x : H N F p) (g : F ⟶ G) :
    H.yoneda x (H.mk₀ g) (Nat.add_zero p) = H.push N g p x :=
  H.comp_mk₀ x g

/-- No sign: `x · δy = δ(x · y)`. -/
lemma H.yoneda_delta {F₁ F₂ F₃ : AbFunctor C} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (hS : IsShortExact α β) {p q n : ℕ} (x : H N G p) (z : H G F₃ q) (h : p + q = n) :
    H.yoneda x (H.delta hS G q z) (show p + (q + 1) = n + 1 by omega) =
      H.delta hS N n (H.yoneda x z h) := by
  subst h
  exact H.comp_delta hS x z

/-- Left unit and, more generally, composition with a map on the left. -/
lemma H.mk₀_yoneda {q : ℕ} (f : N ⟶ F) (y : H F G q) :
    H.yoneda (H.mk₀ f) y (Nat.zero_add q) = H.map G f q y := by
  induction q generalizing G with
  | zero =>
    obtain ⟨g, rfl⟩ := (H.mk₀_bijective (N := F) (F := G)).surjective y
    change H.comp (H.mk₀ f) 0 G (H.mk₀ g) = _
    rw [H.comp_mk₀, H.push_mk₀, H.map_mk₀]
  | succ q ih =>
    obtain ⟨a, rfl⟩ := H.delta_coind_surjective F G q y
    rw [H.yoneda_delta (coind_shortExact G) (H.mk₀ f) a (Nat.zero_add q), ih, H.map_delta]

private lemma H.comp_add_left {p : ℕ} (x x' : H N F p) :
    ∀ (q : ℕ) (G : AbFunctor C) (y : H F G q),
      H.comp (x + x') q G y = H.comp x q G y + H.comp x' q G y := by
  intro q
  induction q with
  | zero => exact fun G y ↦ map_add (H.push N (H.homEquiv₀ y) p) x x'
  | succ q ih =>
    intro G y
    change H.delta (coind_shortExact G) N (p + q) (H.comp (x + x') q _ _) =
      H.delta (coind_shortExact G) N (p + q) (H.comp x q _ _) +
        H.delta (coind_shortExact G) N (p + q) (H.comp x' q _ _)
    rw [ih, map_add]

private lemma H.comp_add_right {p : ℕ} (x : H N F p) :
    ∀ (q : ℕ) (G : AbFunctor C) (y y' : H F G q),
      H.comp x q G (y + y') = H.comp x q G y + H.comp x q G y' := by
  intro q
  induction q with
  | zero =>
    intro G y y'
    change H.push N (H.homEquiv₀ (y + y')) p x =
      H.push N (H.homEquiv₀ y) p x + H.push N (H.homEquiv₀ y') p x
    rw [map_add]
    exact DFunLike.congr_fun (map_add (H.pushHom N G p) _ _) x
  | succ q ih =>
    intro G y y'
    obtain ⟨a, rfl⟩ := H.delta_coind_surjective F G q y
    obtain ⟨b, rfl⟩ := H.delta_coind_surjective F G q y'
    rw [← map_add, H.comp_delta, H.comp_delta, H.comp_delta, ih, map_add]

lemma H.add_yoneda {p q n : ℕ} (x x' : H N F p) (y : H F G q) (h : p + q = n) :
    H.yoneda (x + x') y h = H.yoneda x y h + H.yoneda x' y h := by
  subst h
  exact H.comp_add_left x x' q G y

lemma H.yoneda_add {p q n : ℕ} (x : H N F p) (y y' : H F G q) (h : p + q = n) :
    H.yoneda x (y + y') h = H.yoneda x y h + H.yoneda x y' h := by
  subst h
  exact H.comp_add_right x q G y y'

/-- The Yoneda product as a biadditive map; use it for zero, negatives, sums and `zsmul`. -/
def H.yonedaHom {p q n : ℕ} (h : p + q = n) : H N F p →+ H F G q →+ H N G n :=
  AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ H.yoneda x y h)
    fun y y' ↦ H.yoneda_add x y y' h) fun x x' ↦
      AddMonoidHom.ext fun y ↦ H.add_yoneda x x' y h

lemma H.zsmul_yoneda {p q n : ℕ} (k : ℤ) (x : H N F p) (y : H F G q) (h : p + q = n) :
    H.yoneda (k • x) y h = k • H.yoneda x y h :=
  DFunLike.congr_fun (map_zsmul (H.yonedaHom h) k x) y

lemma H.yoneda_zsmul {p q n : ℕ} (k : ℤ) (x : H N F p) (y : H F G q) (h : p + q = n) :
    H.yoneda x (k • y) h = k • H.yoneda x y h :=
  map_zsmul (H.yonedaHom h x) k y

/-- Pull-back acts on the first factor. -/
lemma H.map_yoneda {p q n : ℕ} (a : N' ⟶ N) (x : H N F p) (y : H F G q) (h : p + q = n) :
    H.map G a n (H.yoneda x y h) = H.yoneda (H.map F a p x) y h := by
  subst h
  change H.map G a (p + q) (H.comp x q G y) = H.comp (H.map F a p x) q G y
  induction q generalizing G with
  | zero => exact H.map_push a (H.homEquiv₀ y) p x
  | succ q ih =>
    change H.map G a (p + q + 1) (H.delta (coind_shortExact G) N (p + q) (H.comp x q _ _)) =
      H.delta (coind_shortExact G) N' (p + q) (H.comp (H.map F a p x) q _ _)
    rw [H.map_delta]
    exact congrArg _ (ih _)

/-- A map may be moved from the first factor to the second. -/
lemma H.push_yoneda {p q n : ℕ} (γ : F ⟶ F') (x : H N F p) (y : H F' G q) (h : p + q = n) :
    H.yoneda (H.push N γ p x) y h = H.yoneda x (H.map G γ q y) h := by
  subst h
  change H.comp (H.push N γ p x) q G y = H.comp x q G (H.map G γ q y)
  induction q generalizing G with
  | zero =>
    obtain ⟨g, rfl⟩ := (H.mk₀_bijective (N := F') (F := G)).surjective y
    rw [H.comp_mk₀, H.map_mk₀, H.comp_mk₀, H.push_comp]
  | succ q ih =>
    obtain ⟨a, rfl⟩ := H.delta_coind_surjective F' G q y
    rw [H.comp_delta, H.map_delta, H.comp_delta]
    exact congrArg _ (ih _)

/-- The coinduced rules are functorial. -/
def coindMap (β : F ⟶ G) : coind F ⟶ coind G where
  app A := AddCommGrpCat.ofHom (AddMonoidHom.mk'
    (fun (x : ∀ B, (A ⟶ B) → Cogen (F.obj B)) B f (χ : CharacterModule (G.obj B)) ↦
      x B f (CharacterModule.dual (β.app B).hom.toIntLinearMap χ))
    fun _ _ ↦ rfl)
  naturality _ _ _ := rfl

lemma coindUnit_coindMap (β : F ⟶ G) : coindUnit F ≫ coindMap β = β ≫ coindUnit G := by
  ext A x
  refine funext fun B ↦ funext fun f ↦ funext fun χ ↦ ?_
  exact congrArg (fun t ↦ (χ : CharacterModule (G.obj B)) t)
    (NatTrans.naturality_apply β f x)

/-- A map of rules induces a map of the cokernels of their coinduced embeddings. -/
def coindQuot (β : F ⟶ G) : abCoker (coindUnit F) ⟶ abCoker (coindUnit G) :=
  abCoker.desc (coindMap β ≫ abCoker.π (coindUnit G)) (by
    rw [← Category.assoc, coindUnit_coindMap, Category.assoc,
      (coind_shortExact G).comp_eq_zero, Limits.comp_zero])

lemma H.push_delta_coind (β : F ⟶ G) {n : ℕ} (a : H N (abCoker (coindUnit F)) n) :
    H.push N β (n + 1) (H.delta (coind_shortExact F) N n a) =
      H.delta (coind_shortExact G) N n (H.push N (coindQuot β) n a) :=
  H.push_delta (coind_shortExact F) (coind_shortExact G) β (coindMap β) (coindQuot β)
    (coindUnit_coindMap β) rfl N n a

/-- Push-forward acts on the second factor. -/
lemma H.yoneda_push {p q n : ℕ} (x : H N F p) (y : H F G q) (β : G ⟶ G') (h : p + q = n) :
    H.push N β n (H.yoneda x y h) = H.yoneda x (H.push F β q y) h := by
  subst h
  change H.push N β (p + q) (H.comp x q G y) = H.comp x q G' (H.push F β q y)
  induction q generalizing G G' with
  | zero =>
    obtain ⟨g, rfl⟩ := (H.mk₀_bijective (N := F) (F := G)).surjective y
    rw [H.comp_mk₀, H.push_mk₀, H.comp_mk₀, H.push_comp]
    rfl
  | succ q ih =>
    obtain ⟨a, rfl⟩ := H.delta_coind_surjective F G q y
    rw [H.push_delta_coind, H.comp_delta, H.comp_delta]
    erw [H.push_delta_coind]
    exact congrArg _ (ih _ _)

private lemma H.comp_comp {p q : ℕ} (x : H N F p) (y : H F G q) :
    ∀ (r : ℕ) (K : AbFunctor C) (z : H G K r),
      H.comp (H.comp x q G y) r K z =
        H.yoneda x (H.comp y r K z) (Nat.add_assoc p q r).symm := by
  intro r
  induction r with
  | zero =>
    intro K z
    obtain ⟨g, rfl⟩ := (H.mk₀_bijective (N := G) (F := K)).surjective z
    rw [H.comp_mk₀]
    change _ = H.comp x q K (H.comp y 0 K (H.mk₀ g))
    rw [H.comp_mk₀]
    exact H.yoneda_push x y g rfl
  | succ r ih =>
    intro K z
    obtain ⟨a, rfl⟩ := H.delta_coind_surjective G K r z
    rw [H.comp_delta (coind_shortExact K) (H.comp x q G y) a,
      H.comp_delta (coind_shortExact K) y a, ih]
    exact (H.yoneda_delta (coind_shortExact K) x (H.comp y r _ a)
      (Nat.add_assoc p q r).symm).symm

/-- Associativity. -/
lemma H.yoneda_assoc {K : AbFunctor C} {p q r pq qr n : ℕ} (x : H N F p) (y : H F G q)
    (z : H G K r) (h₁₂ : p + q = pq) (h₂₃ : q + r = qr) (h : pq + r = n) :
    H.yoneda (H.yoneda x y h₁₂) z h =
      H.yoneda x (H.yoneda y z h₂₃) (show p + qr = n by omega) := by
  subst h₁₂ h₂₃ h
  exact H.comp_comp x y r K z

/-! ### Extension classes and the two connecting maps -/

/-- The class in `Ext¹(F₃, F₁)` of a short exact sequence. -/
def IsShortExact.extClass {F₁ F₂ F₃ : AbFunctor C} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) : H F₃ F₁ 1 :=
  H.delta h F₃ 0 (H.mk₀ (𝟙 F₃))

/-- The connecting map in the coefficients is the product with the class on the right. -/
lemma H.delta_eq_yoneda {F₁ F₂ F₃ : AbFunctor C} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) {n : ℕ} (x : H N F₃ n) :
    H.delta h N n x = H.yoneda x h.extClass rfl :=
  ((H.comp_delta h x (H.mk₀ (𝟙 F₃))).trans (by rw [H.comp_mk₀, H.push_id]; rfl)).symm

/-- Extension classes are natural in maps of short exact sequences. -/
lemma H.extClass_natural {S₁ S₂ S₃ T₁ T₂ T₃ : AbFunctor C} {α : S₁ ⟶ S₂} {β : S₂ ⟶ S₃}
    {α' : T₁ ⟶ T₂} {β' : T₂ ⟶ T₃} (h : IsShortExact α β) (h' : IsShortExact α' β')
    (a : S₁ ⟶ T₁) (b : S₂ ⟶ T₂) (c : S₃ ⟶ T₃) (h₁ : α ≫ b = a ≫ α') (h₂ : β ≫ c = b ≫ β') :
    H.push S₃ a 1 h.extClass = H.map T₁ c 1 h'.extClass := by
  rw [IsShortExact.extClass, IsShortExact.extClass, H.push_delta h h' a b c h₁ h₂, H.map_delta,
    H.push_mk₀, H.map_mk₀, Category.id_comp, Category.comp_id]

/-- The sign rule: the connecting map in the source is the product with the class on the left,
times `(-1)^(n+1)`. -/
lemma H.deltaSource_eq {M₁ M₂ M₃ F : AbFunctor C} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (h : IsShortExact α β) {n : ℕ} (x : H M₁ F n) :
    H.deltaSource h F n x = (-1 : ℤ) ^ (n + 1) • H.yoneda h.extClass x (Nat.add_comm 1 n) := by
  sorry -- `n = 0`: retract `M₂ → M₁`; then the two connecting maps anticommute (3×3)

/-- Naturality of the source connecting map in the sequence. -/
lemma H.deltaSource_natural {M₁ M₂ M₃ M₁' M₂' M₃' : AbFunctor C} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    {α' : M₁' ⟶ M₂'} {β' : M₂' ⟶ M₃'} (h : IsShortExact α β) (h' : IsShortExact α' β')
    (a : M₁' ⟶ M₁) (b : M₂' ⟶ M₂) (c : M₃' ⟶ M₃) (h₁ : α' ≫ b = a ≫ α) (h₂ : β' ≫ c = b ≫ β)
    (F : AbFunctor C) (n : ℕ) (x : H M₁ F n) :
    H.map F c (n + 1) (H.deltaSource h F n x) = H.deltaSource h' F n (H.map F a n x) := by
  rw [H.deltaSource_eq, H.deltaSource_eq, map_zsmul]
  congr 1
  rw [H.map_yoneda, ← H.extClass_natural h' h a b c h₁ h₂, H.push_yoneda]

lemma H.push_deltaSource {M₁ M₂ M₃ : AbFunctor C} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (h : IsShortExact α β) (γ : F ⟶ G) (n : ℕ) (x : H M₁ F n) :
    H.push M₃ γ (n + 1) (H.deltaSource h F n x) =
      H.deltaSource h G n (H.push M₁ γ n x) := by
  rw [H.deltaSource_eq, H.deltaSource_eq, map_zsmul, H.yoneda_push]

/-- The source connecting map passes a second factor of degree `q` with sign `(-1)^q`. -/
lemma H.deltaSource_yoneda {M₁ M₂ M₃ : AbFunctor C} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    (h : IsShortExact α β) {p q n : ℕ} (x : H M₁ F p) (y : H F G q) (hn : p + q = n) :
    H.deltaSource h G n (H.yoneda x y hn) =
      (-1 : ℤ) ^ q • H.yoneda (H.deltaSource h F p x) y (show p + 1 + q = n + 1 by omega) := by
  rw [H.deltaSource_eq, H.deltaSource_eq, H.zsmul_yoneda, smul_smul,
    H.yoneda_assoc h.extClass x y (Nat.add_comm 1 p) hn]
  congr 1
  rw [← pow_add, show q + (p + 1) = n + 1 by omega]

/-- `(δx) · y = (-1)^(q+1) x · (∂y)`, with `∂` the source connecting map. -/
lemma H.delta_yoneda {F₁ F₂ F₃ : AbFunctor C} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) {p q n : ℕ} (x : H N F₃ p) (y : H F₁ G q) (hn : p + 1 + q = n + 1) :
    H.yoneda (H.delta h N p x) y hn =
      (-1 : ℤ) ^ (q + 1) • H.yoneda x (H.deltaSource h G q y)
        (show p + (q + 1) = n + 1 by omega) := by
  rw [H.delta_eq_yoneda, H.yoneda_assoc x h.extClass y rfl (Nat.add_comm 1 q) hn,
    H.deltaSource_eq, H.yoneda_zsmul, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
    one_smul]

/-- The connecting maps in the source and in the coefficients anticommute. -/
lemma H.delta_deltaSource {M₁ M₂ M₃ F₁ F₂ F₃ : AbFunctor C} {α : M₁ ⟶ M₂} {β : M₂ ⟶ M₃}
    {γ : F₁ ⟶ F₂} {δ : F₂ ⟶ F₃} (h : IsShortExact α β) (hc : IsShortExact γ δ) (n : ℕ)
    (x : H M₁ F₃ n) :
    H.delta hc M₃ (n + 1) (H.deltaSource h F₃ n x) =
      -H.deltaSource h F₁ (n + 1) (H.delta hc M₁ n x) := by
  rw [H.delta_eq_yoneda hc, H.delta_eq_yoneda hc, H.deltaSource_yoneda h x hc.extClass rfl,
    pow_one, neg_smul, one_smul, neg_neg]

end YonedaLaws

/-! ## Transport of classes along exact functors

An exact functor `Φ` of rules of groups is applied to a class by dimension shifting: in degree `0`
to the map, and in degree `n+1` to the cocycle `y` with `δy = x` for the coinduced sequence. -/

section Transport

open CategoryTheory Function

variable {C C' D E : Type 1} [Category.{0, 1} C] [Category.{0, 1} C'] [Category.{0, 1} D]
  [Category.{0, 1} E]

/-- Exact operations on rules of groups: preserve zero and short exact sequences. -/
class IsExactFunctor (Φ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1})) : Prop where
  zero (N : D ⥤ AddCommGrpCat.{1}) :
    (∀ a, Subsingleton (N.obj a)) → ∀ b, Subsingleton ((Φ.obj N).obj b)
  short {N₁ N₂ N₃ : D ⥤ AddCommGrpCat.{1}} (α : N₁ ⟶ N₂) (β : N₂ ⟶ N₃) :
    IsShortExact α β → IsShortExact (Φ.map α) (Φ.map β)

/-- Restriction along `φ`. -/
abbrev restrictAlong (φ : C' ⥤ C) :
    (C ⥤ AddCommGrpCat.{1}) ⥤ (C' ⥤ AddCommGrpCat.{1}) :=
  (Functor.whiskeringLeft C' C AddCommGrpCat.{1}).obj φ

instance (φ : C' ⥤ C) : IsExactFunctor (restrictAlong φ) where
  zero _ h b := h (φ.obj b)
  short _ _ h := ⟨fun a ↦ h.inj (φ.obj a), fun a ↦ h.exact (φ.obj a), fun a ↦ h.surj (φ.obj a)⟩

instance : IsExactFunctor (𝟭 (D ⥤ AddCommGrpCat.{1})) := ⟨fun _ h ↦ h, fun _ _ h ↦ h⟩

instance (Φ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1}))
    (Θ : (C ⥤ AddCommGrpCat.{1}) ⥤ (E ⥤ AddCommGrpCat.{1}))
    [IsExactFunctor Φ] [IsExactFunctor Θ] : IsExactFunctor (Φ ⋙ Θ) :=
  ⟨fun N h ↦ IsExactFunctor.zero (Φ := Θ) _ (IsExactFunctor.zero (Φ := Φ) N h),
    fun α β h ↦ IsExactFunctor.short (Φ := Θ) _ _ (IsExactFunctor.short (Φ := Φ) α β h)⟩

/-- The image of a short exact sequence. -/
lemma IsShortExact.map_of_exact {N₁ N₂ N₃ : D ⥤ AddCommGrpCat.{1}} {α : N₁ ⟶ N₂} {β : N₂ ⟶ N₃}
    (h : IsShortExact α β) (Φ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1}))
    [IsExactFunctor Φ] : IsShortExact (Φ.map α) (Φ.map β) :=
  IsExactFunctor.short α β h

variable (Φ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1})) [IsExactFunctor Φ]

lemma IsExactFunctor.map_zero (M N : D ⥤ AddCommGrpCat.{1}) : Φ.map (0 : M ⟶ N) = 0 := by
  have hZ : ∀ a, Subsingleton ((abCoker (𝟙 M)).obj a) := fun a ↦ ⟨fun x y ↦ by
    have h0 : ∀ z : (abCoker (𝟙 M)).obj a, z = 0 := fun z ↦ by
      obtain ⟨w, rfl⟩ := abCoker.π_surjective (𝟙 M) a z
      exact (QuotientAddGroup.eq_zero_iff w).2 ⟨w, rfl⟩
    rw [h0 x, h0 y]⟩
  have e : (0 : M ⟶ N) = (0 : M ⟶ abCoker (𝟙 M)) ≫ (0 : abCoker (𝟙 M) ⟶ N) := by
    rw [Limits.zero_comp]
  rw [e, Φ.map_comp]
  ext b x
  have := IsExactFunctor.zero (Φ := Φ) _ hZ b
  change (Φ.map (0 : abCoker (𝟙 M) ⟶ N)).app b ((Φ.map (0 : M ⟶ abCoker (𝟙 M))).app b x) = 0
  rw [Subsingleton.elim ((Φ.map (0 : M ⟶ abCoker (𝟙 M))).app b x) 0]
  exact _root_.map_zero _

/-- An exact functor is additive: it keeps `0 → M → M × M → M → 0` exact. -/
lemma IsExactFunctor.map_add {M N : D ⥤ AddCommGrpCat.{1}} (f g : M ⟶ N) :
    Φ.map (f + g) = Φ.map f + Φ.map g := by
  let i₁ : M ⟶ prodAb M M :=
    { app := fun a ↦ AddCommGrpCat.ofHom (AddMonoidHom.inl _ _)
      naturality := fun a b u ↦ by
        refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
        change (M.map u x, (0 : M.obj b)) = (M.map u x, M.map u 0)
        rw [_root_.map_zero] }
  let i₂ : M ⟶ prodAb M M :=
    { app := fun a ↦ AddCommGrpCat.ofHom (AddMonoidHom.inr _ _)
      naturality := fun a b u ↦ by
        refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
        change ((0 : M.obj b), M.map u x) = (M.map u 0, M.map u x)
        rw [_root_.map_zero] }
  let p₁ : prodAb M M ⟶ M := { app := fun a ↦ AddCommGrpCat.ofHom (AddMonoidHom.fst _ _) }
  let p₂ : prodAb M M ⟶ M := { app := fun a ↦ AddCommGrpCat.ofHom (AddMonoidHom.snd _ _) }
  let d : M ⟶ prodAb M M :=
    { app := fun a ↦ AddCommGrpCat.ofHom ((AddMonoidHom.id _).prod (AddMonoidHom.id _)) }
  let t : prodAb M M ⟶ N :=
    { app := fun a ↦ AddCommGrpCat.ofHom ((f.app a).hom.coprod (g.app a).hom)
      naturality := fun a b u ↦ by
        refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun x ↦ ?_)
        change f.app b (M.map u x.1) + g.app b (M.map u x.2) =
          N.map u (f.app a x.1 + g.app a x.2)
        rw [_root_.map_add, NatTrans.naturality_apply, NatTrans.naturality_apply] }
  have h : IsShortExact i₁ p₂ :=
    { inj := fun a x y e ↦ congrArg Prod.fst e
      exact := fun a z ↦ ⟨fun hz ↦ ⟨z.1, Prod.ext rfl hz.symm⟩, by rintro ⟨w, rfl⟩; rfl⟩
      surj := fun a y ↦ ⟨(0, y), rfl⟩ }
  have hΦ := h.map_of_exact Φ
  have r : ∀ {X Y Z : D ⥤ AddCommGrpCat.{1}} (u : X ⟶ Y) (v : Y ⟶ Z) (b : C)
      (x : (Φ.obj X).obj b), (Φ.map v).app b ((Φ.map u).app b x) = (Φ.map (u ≫ v)).app b x :=
    fun u v b x ↦ by rw [Φ.map_comp]; rfl
  have e₁₁ : i₁ ≫ p₁ = 𝟙 M := by ext a x; rfl
  have e₂₂ : i₂ ≫ p₂ = 𝟙 M := by ext a x; rfl
  have e₂₁ : i₂ ≫ p₁ = 0 := by ext a x; rfl
  have ed : d ≫ p₁ = 𝟙 M := by ext a x; rfl
  have ed' : d ≫ p₂ = 𝟙 M := by ext a x; rfl
  have e₁ : i₁ ≫ t = f := by
    ext a x
    change f.app a x + g.app a 0 = f.app a x
    rw [_root_.map_zero, add_zero]
  have e₂ : i₂ ≫ t = g := by
    ext a x
    change f.app a 0 + g.app a x = g.app a x
    rw [_root_.map_zero, zero_add]
  have key (b : C) (z : (Φ.obj (prodAb M M)).obj b) :
      z = (Φ.map i₁).app b ((Φ.map p₁).app b z) + (Φ.map i₂).app b ((Φ.map p₂).app b z) := by
    have hw : (Φ.map p₂).app b (z - (Φ.map i₂).app b ((Φ.map p₂).app b z)) = 0 := by
      rw [_root_.map_sub, r, e₂₂, Φ.map_id]
      exact sub_self _
    obtain ⟨u, hu⟩ := (hΦ.exact b _).1 hw
    have hu' : u = (Φ.map p₁).app b z := by
      have := congrArg (fun s ↦ (Φ.map p₁).app b s) hu
      simp only [_root_.map_sub, r, e₁₁, e₂₁, IsExactFunctor.map_zero, Φ.map_id, Category.assoc,
        Limits.comp_zero] at this
      simpa using this
    rw [← hu', hu]
    exact (sub_add_cancel _ _).symm
  have es : d ≫ t = f + g := by ext a x; rfl
  ext b x
  rw [← es, ← r]
  conv_lhs => rw [key b ((Φ.map d).app b x)]
  rw [_root_.map_add, r d p₁, r d p₂, ed, ed', Φ.map_id]
  change (Φ.map t).app b ((Φ.map i₁).app b x) + (Φ.map t).app b ((Φ.map i₂).app b x) = _
  rw [r, r, e₁, e₂]
  rfl

lemma IsExactFunctor.additive : Φ.Additive :=
  ⟨fun {_ _ f g} ↦ IsExactFunctor.map_add Φ f g⟩

private def H.mapExactAux (N : D ⥤ AddCommGrpCat.{1}) :
    (n : ℕ) → (F : D ⥤ AddCommGrpCat.{1}) → H N F n → H (Φ.obj N) (Φ.obj F) n
  | 0, _, x => H.mk₀ (Φ.map (H.homEquiv₀ x))
  | n + 1, F, x =>
    H.delta ((coind_shortExact F).map_of_exact Φ) (Φ.obj N) n
      (H.mapExactAux N n _ (surjInv (H.delta_coind_surjective N F n) x))

/-- The image of a class under an exact functor (the old `Ext.mapExactFunctor`). -/
def H.mapExactFunctor {N F : D ⥤ AddCommGrpCat.{1}} {n : ℕ} (x : H N F n)
    (Φ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1})) [IsExactFunctor Φ] :
    H (Φ.obj N) (Φ.obj F) n :=
  H.mapExactAux Φ N n F x

variable {N N' F G : D ⥤ AddCommGrpCat.{1}}

lemma H.mapExactFunctor_mk₀ (f : N ⟶ F) :
    (H.mk₀ f).mapExactFunctor Φ = H.mk₀ (Φ.map f) := by
  change H.mk₀ (Φ.map (H.homEquiv₀ (H.mk₀ f))) = _
  rw [H.homEquiv₀_mk₀]

/-- Additivity and naturality in degree `n` give compatibility with connecting maps out of
degree `n`: compare the sequence with the coinduced one of its first term. -/
private lemma H.mapExact_delta_step (n : ℕ)
    (hadd : ∀ (F : D ⥤ AddCommGrpCat.{1}) (x y : H N F n),
      (x + y).mapExactFunctor Φ = x.mapExactFunctor Φ + y.mapExactFunctor Φ)
    (hpush : ∀ (F G : D ⥤ AddCommGrpCat.{1}) (β : F ⟶ G) (x : H N F n),
      (H.push N β n x).mapExactFunctor Φ = H.push (Φ.obj N) (Φ.map β) n (x.mapExactFunctor Φ))
    {F₁ F₂ F₃ : D ⥤ AddCommGrpCat.{1}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃} (h : IsShortExact α β)
    (x : H N F₃ n) :
    (H.delta h N n x).mapExactFunctor Φ =
      H.delta (h.map_of_exact Φ) (Φ.obj N) n (x.mapExactFunctor Φ) := by
  -- extend each character of `F₁` to `F₂`; this gives a map `F₂ ⟶ coind F₁`
  have hd (B : D) : Surjective (CharacterModule.dual (α.app B).hom.toIntLinearMap) :=
    CharacterModule.dual_surjective_of_injective _ (h.inj B)
  let e : F₂ ⟶ coind F₁ :=
    { app := fun A ↦ AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z B f (χ : CharacterModule (F₁.obj B)) ↦
          (surjInv (hd B) χ : CharacterModule (F₂.obj B)) (F₂.map f z))
        fun z z' ↦ by
          funext B f χ
          change (surjInv (hd B) χ : CharacterModule (F₂.obj B)) (F₂.map f (z + z')) = _
          rw [_root_.map_add, _root_.map_add]
          rfl)
      naturality := fun A A' g ↦ by
        refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun z ↦ funext fun B ↦ funext fun f ↦
          funext fun χ ↦ ?_)
        change (surjInv (hd B) χ : CharacterModule (F₂.obj B)) (F₂.map f (F₂.map g z)) =
          (surjInv (hd B) χ : CharacterModule (F₂.obj B)) (F₂.map (g ≫ f) z)
        rw [F₂.map_comp]
        rfl }
  have h₁ : α ≫ e = coindUnit F₁ := by
    ext A z
    refine funext fun B ↦ funext fun f ↦ funext fun χ ↦ ?_
    change (surjInv (hd B) χ : CharacterModule (F₂.obj B)) (F₂.map f (α.app A z)) =
      (χ : CharacterModule (F₁.obj B)) (F₁.map f z)
    rw [← NatTrans.naturality_apply]
    exact congrArg (fun ψ : CharacterModule (F₁.obj B) ↦ ψ (F₁.map f z)) (surjInv_eq (hd B) χ)
  have hzero : α ≫ e ≫ abCoker.π (coindUnit F₁) = 0 := by
    rw [← Category.assoc, h₁]
    exact (coind_shortExact F₁).comp_eq_zero
  have hker (A : D) (z : F₂.obj A) (hz : β.app A z = 0) :
      (e ≫ abCoker.π (coindUnit F₁)).app A z = 0 := by
    obtain ⟨w, rfl⟩ := (h.exact A z).1 hz
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hzero A) w
  let c : F₃ ⟶ abCoker (coindUnit F₁) :=
    { app := fun A ↦ AddCommGrpCat.ofHom (AddMonoidHom.liftOfRightInverse (β.app A).hom
        (surjInv (h.surj A)) (surjInv_eq (h.surj A))
        ⟨((e ≫ abCoker.π (coindUnit F₁)).app A).hom, fun z hz ↦ hker A z hz⟩)
      naturality := fun A B u ↦ by
        refine AddCommGrpCat.hom_ext (DFunLike.ext _ _ fun w ↦ ?_)
        obtain ⟨z, rfl⟩ := h.surj A w
        have hc (A : D) (z : F₂.obj A) :
            AddMonoidHom.liftOfRightInverse (β.app A).hom (surjInv (h.surj A))
              (surjInv_eq (h.surj A))
              ⟨((e ≫ abCoker.π (coindUnit F₁)).app A).hom, fun z hz ↦ hker A z hz⟩
              (β.app A z) = (e ≫ abCoker.π (coindUnit F₁)).app A z :=
          AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
        change AddMonoidHom.liftOfRightInverse (β.app B).hom (surjInv (h.surj B))
              (surjInv_eq (h.surj B))
              ⟨((e ≫ abCoker.π (coindUnit F₁)).app B).hom, fun z hz ↦ hker B z hz⟩
              (F₃.map u (β.app A z)) =
          (abCoker (coindUnit F₁)).map u (AddMonoidHom.liftOfRightInverse (β.app A).hom
            (surjInv (h.surj A)) (surjInv_eq (h.surj A))
            ⟨((e ≫ abCoker.π (coindUnit F₁)).app A).hom, fun z hz ↦ hker A z hz⟩ (β.app A z))
        rw [← NatTrans.naturality_apply β, hc, hc, NatTrans.naturality_apply] }
  have h₂ : β ≫ c = e ≫ abCoker.π (coindUnit F₁) := by
    ext A z
    exact AddMonoidHom.liftOfRightInverse_comp_apply (β.app A).hom (surjInv (h.surj A))
      (surjInv_eq (h.surj A))
      ⟨((e ≫ abCoker.π (coindUnit F₁)).app A).hom, fun z hz ↦ hker A z hz⟩ z
  -- the chosen lift `y` of `δx` differs from `c x` by a class coming from the coinduced rule
  set w := H.delta h N n x with hw
  set y := surjInv (H.delta_coind_surjective N F₁ n) w with hy
  have hyw : H.delta (coind_shortExact F₁) N n y = w := surjInv_eq _ _
  have hcw : H.delta (coind_shortExact F₁) N n (H.push N c n x) = w := by
    rw [← H.push_delta h (coind_shortExact F₁) (𝟙 F₁) e c
      (h₁.trans (Category.id_comp _).symm) h₂ N n x, H.push_id]
  obtain ⟨u, hu⟩ := ((H.coeffSeq (coind_shortExact F₁) N).exact_g_delta n
    (y - H.push N c n x)).1 (show H.delta (coind_shortExact F₁) N n (y - H.push N c n x) = 0 by
      rw [_root_.map_sub, hyw, hcw, sub_self])
  change H N (coind F₁) n at u
  change H.push N (abCoker.π (coindUnit F₁)) n u = y - H.push N c n x at hu
  have hsplit : y = H.push N c n x + H.push N (abCoker.π (coindUnit F₁)) n u := by
    rw [hu, add_sub_cancel]
  change H.delta ((coind_shortExact F₁).map_of_exact Φ) (Φ.obj N) n (y.mapExactFunctor Φ) = _
  rw [hsplit, hadd]
  erw [hpush, hpush]
  rw [_root_.map_add]
  have z₀ : H.delta ((coind_shortExact F₁).map_of_exact Φ) (Φ.obj N) n
      (H.push (Φ.obj N) (Φ.map (abCoker.π (coindUnit F₁))) n (u.mapExactFunctor Φ)) = 0 :=
    (H.coeffSeq ((coind_shortExact F₁).map_of_exact Φ) (Φ.obj N)).exact_g_delta n
      |>.apply_apply_eq_zero _
  have m₁ : Φ.map α ≫ Φ.map e = Φ.map (𝟙 F₁) ≫ Φ.map (coindUnit F₁) := by
    rw [← Φ.map_comp, ← Φ.map_comp, h₁, Category.id_comp]
  have m₂ : Φ.map β ≫ Φ.map c = Φ.map e ≫ Φ.map (abCoker.π (coindUnit F₁)) := by
    rw [← Φ.map_comp, ← Φ.map_comp, h₂]
  rw [z₀, add_zero, ← H.push_delta (h.map_of_exact Φ) ((coind_shortExact F₁).map_of_exact Φ)
    (Φ.map (𝟙 F₁)) (Φ.map e) (Φ.map c) m₁ m₂ (Φ.obj N) n, Φ.map_id, H.push_id]

private lemma H.mapExact_add_push (n : ℕ) :
    (∀ (F : D ⥤ AddCommGrpCat.{1}) (x y : H N F n),
      (x + y).mapExactFunctor Φ = x.mapExactFunctor Φ + y.mapExactFunctor Φ) ∧
    ∀ (F G : D ⥤ AddCommGrpCat.{1}) (β : F ⟶ G) (x : H N F n),
      (H.push N β n x).mapExactFunctor Φ =
        H.push (Φ.obj N) (Φ.map β) n (x.mapExactFunctor Φ) := by
  induction n with
  | zero =>
    refine ⟨fun F x y ↦ ?_, fun F G β x ↦ ?_⟩
    · change H.mk₀ (Φ.map (H.homEquiv₀ (x + y))) =
        H.mk₀ (Φ.map (H.homEquiv₀ x)) + H.mk₀ (Φ.map (H.homEquiv₀ y))
      rw [_root_.map_add H.homEquiv₀, IsExactFunctor.map_add Φ]
      exact _root_.map_add H.mk₀ _ _
    · obtain ⟨f, rfl⟩ := (H.mk₀_bijective (N := N) (F := F)).surjective x
      rw [H.push_mk₀, H.mapExactFunctor_mk₀, H.mapExactFunctor_mk₀, H.push_mk₀, Φ.map_comp]
  | succ n ih =>
    have hd : ∀ {F₁ F₂ F₃ : D ⥤ AddCommGrpCat.{1}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
        (h : IsShortExact α β) (x : H N F₃ n), (H.delta h N n x).mapExactFunctor Φ =
          H.delta (h.map_of_exact Φ) (Φ.obj N) n (x.mapExactFunctor Φ) :=
      fun h x ↦ H.mapExact_delta_step Φ n ih.1 ih.2 h x
    refine ⟨fun F x y ↦ ?_, fun F G β x ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := H.delta_coind_surjective N F n x
      obtain ⟨b, rfl⟩ := H.delta_coind_surjective N F n y
      rw [← _root_.map_add, hd, hd, hd, ih.1, _root_.map_add]
    · obtain ⟨a, rfl⟩ := H.delta_coind_surjective N F n x
      have m₁ : Φ.map (coindUnit F) ≫ Φ.map (coindMap β) = Φ.map β ≫ Φ.map (coindUnit G) := by
        rw [← Φ.map_comp, ← Φ.map_comp, coindUnit_coindMap]
      have m₂ : Φ.map (abCoker.π (coindUnit F)) ≫ Φ.map (coindQuot β) =
          Φ.map (coindMap β) ≫ Φ.map (abCoker.π (coindUnit G)) := by
        rw [← Φ.map_comp, ← Φ.map_comp]
        rfl
      rw [H.push_delta_coind, hd (coind_shortExact G), ih.2, hd (coind_shortExact F)]
      exact (H.push_delta ((coind_shortExact F).map_of_exact Φ)
        ((coind_shortExact G).map_of_exact Φ) (Φ.map β) (Φ.map (coindMap β))
        (Φ.map (coindQuot β)) m₁ m₂ (Φ.obj N) n _).symm

lemma H.mapExactFunctor_add {n : ℕ} (x y : H N F n) :
    (x + y).mapExactFunctor Φ = x.mapExactFunctor Φ + y.mapExactFunctor Φ :=
  (H.mapExact_add_push Φ n).1 F x y

/-- `x ↦ Φx` as an additive map (the old `Φ.mapExtAddHom`). -/
def H.mapExactFunctorHom (N F : D ⥤ AddCommGrpCat.{1}) (n : ℕ) :
    H N F n →+ H (Φ.obj N) (Φ.obj F) n :=
  AddMonoidHom.mk' (fun x ↦ x.mapExactFunctor Φ) (H.mapExactFunctor_add Φ)

lemma H.mapExactFunctor_zsmul {n : ℕ} (k : ℤ) (x : H N F n) :
    (k • x).mapExactFunctor Φ = k • x.mapExactFunctor Φ :=
  _root_.map_zsmul (H.mapExactFunctorHom Φ N F n) k x

lemma H.mapExactFunctor_push {n : ℕ} (β : F ⟶ G) (x : H N F n) :
    (H.push N β n x).mapExactFunctor Φ = H.push (Φ.obj N) (Φ.map β) n (x.mapExactFunctor Φ) :=
  (H.mapExact_add_push Φ n).2 F G β x

lemma H.mapExactFunctor_delta {F₁ F₂ F₃ : D ⥤ AddCommGrpCat.{1}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) {n : ℕ} (x : H N F₃ n) :
    (H.delta h N n x).mapExactFunctor Φ =
      H.delta (h.map_of_exact Φ) (Φ.obj N) n (x.mapExactFunctor Φ) :=
  H.mapExact_delta_step Φ n (H.mapExact_add_push Φ n).1 (H.mapExact_add_push Φ n).2 h x

lemma H.mapExactFunctor_map {n : ℕ} (f : N' ⟶ N) (x : H N F n) :
    (H.map F f n x).mapExactFunctor Φ =
      H.map (Φ.obj F) (Φ.map f) n (x.mapExactFunctor Φ) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨g, rfl⟩ := (H.mk₀_bijective (N := N) (F := F)).surjective x
    rw [H.map_mk₀, H.mapExactFunctor_mk₀, H.mapExactFunctor_mk₀, H.map_mk₀, Φ.map_comp]
  | succ n ih =>
    obtain ⟨y, rfl⟩ := H.delta_coind_surjective N F n x
    rw [H.map_delta, H.mapExactFunctor_delta, H.mapExactFunctor_delta, H.map_delta, ih]

lemma H.mapExactFunctor_comp {p q : ℕ} (x : H N F p) (y : H F G q) {n : ℕ} (hn : p + q = n) :
    (H.yoneda x y hn).mapExactFunctor Φ =
      H.yoneda (x.mapExactFunctor Φ) (y.mapExactFunctor Φ) hn := by
  subst hn
  change (H.comp x q G y).mapExactFunctor Φ =
    H.comp (x.mapExactFunctor Φ) q (Φ.obj G) (y.mapExactFunctor Φ)
  induction q generalizing G with
  | zero =>
    obtain ⟨g, rfl⟩ := (H.mk₀_bijective (N := F) (F := G)).surjective y
    rw [H.comp_mk₀]
    erw [H.mapExactFunctor_push]
    rw [H.mapExactFunctor_mk₀, H.comp_mk₀]
    rfl
  | succ q ih =>
    obtain ⟨a, rfl⟩ := H.delta_coind_surjective F G q y
    rw [H.comp_delta, H.mapExactFunctor_delta, ih, H.mapExactFunctor_delta, H.comp_delta]

lemma H.mapExactFunctor_extClass {F₁ F₂ F₃ : D ⥤ AddCommGrpCat.{1}} {α : F₁ ⟶ F₂} {β : F₂ ⟶ F₃}
    (h : IsShortExact α β) :
    h.extClass.mapExactFunctor Φ = (h.map_of_exact Φ).extClass := by
  unfold IsShortExact.extClass
  rw [H.mapExactFunctor_delta, H.mapExactFunctor_mk₀, Φ.map_id]

lemma H.mapExactFunctor_deltaSource {M₁ M₂ M₃ : D ⥤ AddCommGrpCat.{1}} {α : M₁ ⟶ M₂}
    {β : M₂ ⟶ M₃} (h : IsShortExact α β) {n : ℕ} (x : H M₁ F n) :
    (H.deltaSource h F n x).mapExactFunctor Φ =
      H.deltaSource (h.map_of_exact Φ) (Φ.obj F) n (x.mapExactFunctor Φ) := by
  rw [H.deltaSource_eq, H.deltaSource_eq, H.mapExactFunctor_zsmul, H.mapExactFunctor_comp,
    H.mapExactFunctor_extClass]

/-- A map of exact functors moves from the coefficients to the source. -/
lemma H.mapExactFunctor_naturality {Ψ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1})}
    [IsExactFunctor Ψ] (η : Φ ⟶ Ψ) {n : ℕ} (x : H N F n) :
    H.push (Φ.obj N) (η.app F) n (x.mapExactFunctor Φ) =
      H.map (Ψ.obj F) (η.app N) n (x.mapExactFunctor Ψ) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨f, rfl⟩ := (H.mk₀_bijective (N := N) (F := F)).surjective x
    rw [H.mapExactFunctor_mk₀, H.mapExactFunctor_mk₀, H.push_mk₀, H.map_mk₀, η.naturality]
  | succ n ih =>
    obtain ⟨y, rfl⟩ := H.delta_coind_surjective N F n x
    rw [H.mapExactFunctor_delta, H.mapExactFunctor_delta,
      H.push_delta ((coind_shortExact F).map_of_exact Φ) ((coind_shortExact F).map_of_exact Ψ)
        (η.app _) (η.app _) (η.app _) (η.naturality _) (η.naturality _), ih, H.map_delta]

lemma H.mapExactFunctor_id {n : ℕ} (x : H N F n) :
    x.mapExactFunctor (𝟭 (D ⥤ AddCommGrpCat.{1})) = x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨f, rfl⟩ := (H.mk₀_bijective (N := N) (F := F)).surjective x
    rw [H.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨y, rfl⟩ := H.delta_coind_surjective N F n x
    rw [H.mapExactFunctor_delta, ih]
    rfl

lemma H.mapExactFunctor_mapExactFunctor
    (Θ : (C ⥤ AddCommGrpCat.{1}) ⥤ (E ⥤ AddCommGrpCat.{1})) [IsExactFunctor Θ] {n : ℕ}
    (x : H N F n) :
    (x.mapExactFunctor Φ).mapExactFunctor Θ = x.mapExactFunctor (Φ ⋙ Θ) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨f, rfl⟩ := (H.mk₀_bijective (N := N) (F := F)).surjective x
    rw [H.mapExactFunctor_mk₀, H.mapExactFunctor_mk₀, H.mapExactFunctor_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨y, rfl⟩ := H.delta_coind_surjective N F n x
    rw [H.mapExactFunctor_delta, H.mapExactFunctor_delta, H.mapExactFunctor_delta, ih]
    rfl

/-- For restriction along a change of tests this is the cochain operation `H.restrict`. -/
lemma H.mapExactFunctor_restrictAlong (φ : C' ⥤ D) {n : ℕ} (x : H N F n) :
    x.mapExactFunctor (restrictAlong φ) = H.restrict φ n x := by
  induction n generalizing F with
  | zero =>
    obtain ⟨f, rfl⟩ := (H.mk₀_bijective (N := N) (F := F)).surjective x
    rw [H.mapExactFunctor_mk₀, H.restrict_mk₀]
    rfl
  | succ n ih =>
    obtain ⟨y, rfl⟩ := H.delta_coind_surjective N F n x
    rw [H.mapExactFunctor_delta, ih]
    exact (H.restrict_delta φ (coind_shortExact F)
      ((coind_shortExact F).map_of_exact (restrictAlong φ)) N n y).symm

lemma H.mapExactFunctor_restrictAlong_id {n : ℕ} (x : H N F n) :
    x.mapExactFunctor (restrictAlong (𝟭 D)) = x :=
  H.mapExactFunctor_id x

/-- In a `3 × 3` diagram with natural exact rows `0 → ΨK → ΞK → ΦK → 0` and columns `Ψ T`, `Φ T`,
the two composites of connecting maps anticommute. -/
lemma H.delta_delta_anticomm {Ψ Ξ : (D ⥤ AddCommGrpCat.{1}) ⥤ (C ⥤ AddCommGrpCat.{1})}
    [IsExactFunctor Ψ] [Ξ.Additive] (i : Ψ ⟶ Ξ) (p : Ξ ⟶ Φ)
    (hrow : ∀ K, IsShortExact (i.app K) (p.app K))
    {X₁ X₂ X₃ : D ⥤ AddCommGrpCat.{1}} {α : X₁ ⟶ X₂} {β : X₂ ⟶ X₃} (hT : IsShortExact α β)
    (M : C ⥤ AddCommGrpCat.{1}) (n : ℕ) (x : H M (Φ.obj X₃) n) :
    H.delta (hrow X₁) M (n + 1) (H.delta (hT.map_of_exact Φ) M n x) =
      -H.delta (hT.map_of_exact Ψ) M (n + 1) (H.delta (hrow X₃) M n x) := by
  sorry -- lift twice through the `3 × 3` diagram of cochain groups

end Transport

/-! ## Functoriality: equivalences and comparisons -/

section Functoriality

open CategoryTheory

variable {C C' C'' : Type 1} [Category.{0, 1} C] [Category.{0, 1} C'] [Category.{0, 1} C'']
  {F G M N K : AbFunctor C} {F' G' M' N' : AbFunctor C'} {F'' N'' : AbFunctor C''} {n : ℕ}

lemma IsCohomEquiv.of_isIso (α : M ⟶ N) [IsIso α] : IsCohomEquiv F α := fun n ↦
  Function.bijective_iff_has_inverse.2 ⟨H.map F (inv α) n,
    fun x ↦ by rw [← H.map_comp, IsIso.inv_hom_id, H.map_id],
    fun x ↦ by rw [← H.map_comp, IsIso.hom_inv_id, H.map_id]⟩

lemma IsCohomEquiv.comp_iff {α' : K ⟶ M} {α : M ⟶ N} (h : IsCohomEquiv F α') :
    IsCohomEquiv F (α' ≫ α) ↔ IsCohomEquiv F α := by
  refine forall_congr' fun n ↦ ?_
  have e : ⇑(H.map F (α' ≫ α) n) = H.map F α' n ∘ H.map F α n := funext (H.map_comp α' α n)
  rw [e]
  exact Function.Bijective.of_comp_iff' (h n) _

/-- Restriction commutes with pull-back. -/
lemma H.restrict_map (φ : C' ⥤ C) (α : M ⟶ N) (x : H N F n) :
    H.map (φ ⋙ F) (φ.whiskerLeft α) n (H.restrict φ n x) = H.restrict φ n (H.map F α n x) := by
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx (φ ⋙ M) (φ ⋙ F)).cls n) (Subtype.ext ?_)
  cases n <;> rfl

/-- Restriction commutes with push-forward. -/
lemma H.restrict_push (φ : C' ⥤ C) (β : F ⟶ G) (x : H N F n) :
    H.push (φ ⋙ N) (φ.whiskerLeft β) n (H.restrict φ n x) = H.restrict φ n (H.push N β n x) := by
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx (φ ⋙ N) (φ ⋙ G)).cls n) (Subtype.ext ?_)
  cases n <;> rfl

lemma H.restrict_id (x : H N F n) : H.restrict (𝟭 C) n x = x := by
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx N F).cls n) (Subtype.ext ?_)
  cases n <;> rfl

lemma H.restrict_restrict (φ : C' ⥤ C) (ψ : C'' ⥤ C') (x : H N F n) :
    H.restrict ψ n (H.restrict φ n x) = H.restrict (ψ ⋙ φ) n x := by
  obtain ⟨z, rfl⟩ := (resCx N F).cls_surjective n x
  refine congrArg ((resCx ((ψ ⋙ φ) ⋙ N) ((ψ ⋙ φ) ⋙ F)).cls n) (Subtype.ext ?_)
  cases n <;> rfl

namespace Comparison

variable (c : Comparison F F') (c' : Comparison F' F'')

@[simp]
lemma id_pull (α : M ⟶ N) : (Comparison.id F).pull α n = H.map F α n := by
  ext x
  change H.map F α n (H.push N (𝟙 F) n (H.restrict (𝟭 C) n x)) = H.map F α n x
  rw [H.restrict_id, H.push_id]

/-- `(𝟭, β)` along the identity is push-forward. -/
lemma pull_id_eq_push (β : F ⟶ G) :
    (Comparison.of (𝟭 C) β).pull (N := N) (N' := N) (𝟙 N) n = H.push N β n := by
  ext x
  change H.map G (𝟙 N) n (H.push N β n (H.restrict (𝟭 C) n x)) = H.push N β n x
  rw [H.restrict_id, H.map_id]

/-- Comparisons commute with push-forward when the coefficient maps do. -/
lemma pull_push (β : c.functor ⋙ G ⟶ G') (γ : F ⟶ G) (γ' : F' ⟶ G')
    (h : c.functor.whiskerLeft γ ≫ β = c.coeffHom ≫ γ')
    (α : N' ⟶ c.functor ⋙ N) (x : H N F n) :
    (Comparison.of c.functor β).pull α n (H.push N γ n x) = H.push N' γ' n (c.pull α n x) := by
  change H.map G' α n (H.push _ β n (H.restrict c.functor n (H.push N γ n x))) =
    H.push N' γ' n (H.map F' α n (H.push _ c.coeffHom n (H.restrict c.functor n x)))
  rw [← H.restrict_push, ← H.push_comp, h, H.push_comp, H.map_push]

/-- Naturality in the source. -/
lemma map_pull_eq_pull_map {a' : M' ⟶ N'} {a : N' ⟶ c.functor ⋙ N} {α : M ⟶ N}
    {b : M' ⟶ c.functor ⋙ M} (h : a' ≫ a = b ≫ c.functor.whiskerLeft α) (n : ℕ) (x : H N F n) :
    H.map F' a' n (c.pull a n x) = c.pull b n (H.map F α n x) := by
  change H.map F' a' n (H.map F' a n (H.push _ c.coeffHom n (H.restrict c.functor n x))) =
    H.map F' b n (H.push _ c.coeffHom n (H.restrict c.functor n (H.map F α n x)))
  rw [← H.map_comp, h, H.map_comp, H.map_push, H.restrict_map]

/-- Composite comparison. -/
abbrev trans : Comparison F F'' where
  functor := c'.functor ⋙ c.functor
  coeffHom := c'.functor.whiskerLeft c.coeffHom ≫ c'.coeffHom

lemma pull_trans (a : N' ⟶ c.functor ⋙ N) (α' : N'' ⟶ c'.functor ⋙ N') (x : H N F n) :
    c'.pull α' n (c.pull a n x) = (c.trans c').pull (α' ≫ c'.functor.whiskerLeft a) n x := by
  change H.map F'' α' n (H.push _ c'.coeffHom n (H.restrict c'.functor n
      (H.map F' a n (H.push _ c.coeffHom n (H.restrict c.functor n x))))) =
    H.map F'' (α' ≫ c'.functor.whiskerLeft a) n
      (H.push _ (c'.functor.whiskerLeft c.coeffHom ≫ c'.coeffHom) n
        (H.restrict (c'.functor ⋙ c.functor) n x))
  rw [← H.restrict_map, ← H.restrict_push, H.restrict_restrict, H.map_comp, H.push_comp,
    H.map_push, ← H.map_push, ← H.map_push] <;> rfl

/-- A natural change `η` of the test functor may be put in the coefficients or in the source. -/
lemma pull_whiskerRight {φ ψ : C' ⥤ C} (η : φ ⟶ ψ) (β : ψ ⋙ F ⟶ F') (α : N' ⟶ φ ⋙ N) :
    (Comparison.of φ (Functor.whiskerRight η F ≫ β)).pull α n =
      (Comparison.of ψ β).pull (α ≫ Functor.whiskerRight η N) n := by
  sorry -- homotopy of cochains: the prism on `η`, as for natural transformations of categories

end Comparison

end Functoriality

end New.Variety

end
