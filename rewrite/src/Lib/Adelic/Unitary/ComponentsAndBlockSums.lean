import Lib.Adelic.Witt.WittTheorem

/-!
# Coordinates of adelic unitary groups: places and blocks

Model. An element of `G_f` is a family of matrices, one for each finite place; unitarity reads the
component at `w̄` off the component at `w` (conjugate transpose of the inverse). So a condition on
components (trivial, integral) only has to be checked at one place of each conjugate pair, and
keeping some components is multiplication by an idempotent of `𝔸_f`. A direct sum of hermitian
spaces is a block diagonal matrix, a change of index set is a relabelling of rows and columns.

* Components: `New.Gf.ext`, `New.Gf.supportedOn`/`trivialOn` lemmas, `New.Gf.componentOn`.
* Split places: `New.range_ofSplitPlace`, `New.ofSplitPlaces`.
* Blocks: `New.blockGL`, `New.U.sum`, `New.U.reindex`, `New.G.sum`, `New.G.neg`, `New.G.reindex`.
* Spaces with a point: `New.signedSpace`, `New.Space.sum`, `reindex`, `neg`, `move`.
-/

noncomputable section

namespace New

open Gf NumberField Filter Matrix MonoidHom

section ComponentsAtPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]

/-- Cutting along the idempotent of `S` keeps the component at `w ∈ S` and puts `1` elsewhere. -/
lemma map_evalAt_cutGL (w : FinPlace E) (S : Set (FinPlace E)) [Decidable (w ∈ S)]
    (g : GL n (𝔸f E)) :
    (cutGL (idem_mul_self S) g).map (evalAt w) = if w ∈ S then g.map (evalAt w) else 1 := by
  split_ifs with hw
  · have h : evalAt w (idem S : 𝔸f E) = 1 := idem_of_mem hw
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    change evalAt w (idem S * g.val i j + (1 - idem S) * (1 : Matrix n n (𝔸f E)) i j) =
      evalAt w (g.val i j)
    rw [map_add, map_mul, map_mul, map_sub, map_one, h, one_mul, sub_self, zero_mul, add_zero]
  · have h : evalAt w (idem S : 𝔸f E) = 0 := idem_of_notMem hw
    refine Units.ext (Matrix.ext fun i j ↦ ?_)
    change evalAt w (idem S * g.val i j + (1 - idem S) * (1 : Matrix n n (𝔸f E)) i j) =
      (1 : Matrix n n (LocField w)) i j
    rw [map_add, map_mul, map_mul, map_sub, map_one, h, zero_mul, zero_add, sub_zero, one_mul]
    exact congr_fun (congr_fun (Matrix.map_one (evalAt w) (map_zero _) (map_one _)) i) j

/-- `g ∈ GL_n(Ô)` if and only if every component of `g` is in `GL_n(O_w)`. -/
lemma mem_intGL_Ô {g : GL n (𝔸f E)} :
    g ∈ intGL n (Ô E) ↔ ∀ w : FinPlace E, g.map (evalAt w) ∈ localIntGL n w := by
  refine ⟨fun h w ↦ ?_, fun h ↦ ?_⟩
  · exact mem_intGL.2 ⟨fun i j ↦ mem_Ô.1 ((mem_intGL.1 h).1 i j) w,
      fun i j ↦ mem_Ô.1 ((mem_intGL.1 h).2 i j) w⟩
  · exact mem_intGL.2 ⟨fun i j ↦ mem_Ô.2 fun w ↦ (mem_intGL.1 (h w)).1 i j,
      fun i j ↦ mem_Ô.2 fun w ↦ (mem_intGL.1 (h w)).2 i j⟩

lemma isOpen_localIntGL (w : FinPlace E) : (localIntGL n w).IsOpen :=
  isOpen_intGL (Valued.isOpen_valuationSubring _)

lemma isCompact_localIntGL (w : FinPlace E) :
    IsCompact (localIntGL n w : Set (GL n (LocField w))) :=
  isCompact_intGL (isCompact_LocInt w)

variable [IsCMField E] (S : Set (FinPlace E)) {g k : Gf E n} {u : FinPlace E} (w : FinPlace E)

/-- The places of `S` together with their complex conjugates. -/
abbrev _root_.Set.conjClosure : Set (FinPlace E) := S ∪ star ⁻¹' S

lemma _root_.Set.Finite.conjClosure (hS : S.Finite) : S.conjClosure.Finite :=
  hS.union (hS.preimage star_injective.injOn)

/-- `S` contains no place together with its conjugate. -/
abbrev _root_.Set.IsConjDisjoint : Prop := Disjoint S (star ⁻¹' S)

@[fun_prop]
lemma Gf.continuous_atPlace : Continuous (Gf.atPlace (n := n) w) := by
  have h : Continuous (evalAt w : 𝔸f E → LocField w) := RestrictedProduct.continuous_eval w
  exact (Continuous.units_map (RingHom.mapMatrix (evalAt w)).toMonoidHom
    (continuous_id.matrix_map h)).comp continuous_subtype_val

variable {S w}

@[ext]
lemma Gf.ext (h_eq : ∀ w : FinPlace E, g.atPlace w = k.atPlace w) : g = k :=
  Gf.val_ext (GL_ext_evalAt h_eq)

/-! ### Integrality and supports in the unitary group -/

/-- Unitarity in coordinates: the component at `w = ū` is the conjugate transpose of the inverse
of the component at `u`. -/
lemma Gf.atPlace_star (huw : star u = w) :
    g.atPlace w = ((g.atPlace u)⁻¹.val.map (conjLoc huw))ᵀ := by
  have h : ((g⁻¹⁻¹ : Gf E n).val : Matrix n n (𝔸f E)) =
      ((g⁻¹ : Gf E n).val : Matrix n n (𝔸f E))ᴴ :=
    U.inv_val_eq_conjTranspose g⁻¹
  rw [inv_inv] at h
  ext i j : 1
  change evalAt w ((g.val : Matrix n n (𝔸f E)) i j) =
    conjLoc huw (evalAt u (((g⁻¹ : Gf E n).val : Matrix n n (𝔸f E)) j i))
  rw [← evalAt_star_eq_conjLoc huw]
  exact congrArg (evalAt w) (congr_fun (congr_fun h i) j)

/-- A unitary adelic matrix is integral at all but finitely many places. -/
lemma Gf.eventually_atPlace_mem_localIntGL :
    ∀ᶠ w : FinPlace E in cofinite, g.atPlace w ∈ localIntGL n w := by
  -- finitely many entries, each a finite adele
  have h (k : Gf E n) : ∀ᶠ w : FinPlace E in cofinite, ∀ i j : n,
      (k.val : Matrix n n (𝔸f E)) i j w ∈ LocInt w :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      ((k.val : Matrix n n (𝔸f E)) i j).property
  filter_upwards [h g, h g⁻¹] with w h₁ h₂
  exact mem_intGL.2 ⟨h₁, h₂⟩

lemma mem_stdLevel_iff : g ∈ stdLevel E n ↔ ∀ w : FinPlace E, g.atPlace w ∈ localIntGL n w :=
  mem_intGL_Ô

/-- Integrality at `w̄` and at `w` are equivalent. -/
@[simp]
lemma Gf.atPlace_star_mem_iff :
    g.atPlace (star w) ∈ localIntGL n (star w) ↔ g.atPlace w ∈ localIntGL n w := by
  have h_entry (k : Gf E n) (u v : FinPlace E) (huv : star u = v)
      (hk : k.atPlace u ∈ localIntGL n u) (i j : n) : (k.atPlace v).val i j ∈ LocInt v := by
    have e : (k.atPlace v).val i j = conjLoc huv ((k.atPlace u)⁻¹.val j i) :=
      congr_fun (congr_fun (Gf.atPlace_star (g := k) huv) i) j
    rw [e, mem_LocInt, v_conjLoc]
    exact mem_LocInt.1 ((mem_intGL.1 hk).2 j i)
  have h_imp (u v : FinPlace E) (huv : star u = v) (hu : g.atPlace u ∈ localIntGL n u) :
      g.atPlace v ∈ localIntGL n v := by
    refine mem_intGL.2 ⟨h_entry g u v huv hu, fun i j ↦ ?_⟩
    have h := h_entry g⁻¹ u v huv (by rw [map_inv]; exact inv_mem hu) i j
    rw [map_inv] at h
    exact h
  exact ⟨h_imp (star w) w (star_star w), h_imp w (star w) rfl⟩

/-- `g` is supported on `S ∪ S̄` if its components are `1` away from `S ∪ S̄`. -/
@[simp low]
lemma Gf.mem_supportedOn :
    g ∈ supportedOn n S ↔ ∀ w : FinPlace E, w ∉ S → star w ∉ S → g.atPlace w = 1 := by
  simp only [supportedOn, Subgroup.mem_iInf, MonoidHom.mem_ker, and_imp]

@[simp low]
lemma Gf.mem_trivialOn : g ∈ trivialOn n S ↔ ∀ w ∈ S, g.atPlace w = 1 := by
  simp only [trivialOn, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- Triviality at `w̄` and at `w` are equivalent. -/
lemma Gf.atPlace_star_eq_one_iff : g.atPlace (star w) = 1 ↔ g.atPlace w = 1 := by
  have h_imp (u v : FinPlace E) (huv : star u = v) (hu : g.atPlace u = 1) : g.atPlace v = 1 := by
    refine Units.ext ?_
    rw [Gf.atPlace_star (g := g) huv, hu, inv_one, Units.val_one, Units.val_one,
      Matrix.map_one (conjLoc huv) (map_zero _) (map_one _), transpose_one]
  exact ⟨h_imp (star w) w (star_star w), h_imp w (star w) rfl⟩

lemma Gf.supportedOn_mono {T : Set (FinPlace E)} (hST : S ⊆ T) :
    supportedOn n S ≤ supportedOn n T := fun _ hg ↦
  mem_supportedOn.2 fun w hw hw' ↦
    mem_supportedOn.1 hg w (fun h ↦ hw (hST h)) fun h ↦ hw' (hST h)

/-- At each place, an element supported on `S ∪ S̄` or one trivial on `S` is `1`. -/
lemma Gf.atPlace_eq_one_or (hg : g ∈ supportedOn n S) (hk : k ∈ trivialOn n S) :
    ∀ u : FinPlace E, g.atPlace u = 1 ∨ k.atPlace u = 1 := by
  intro u
  by_cases hu : u ∈ S
  · exact .inr (mem_trivialOn.1 hk u hu)
  by_cases hu' : star u ∈ S
  · exact .inr (atPlace_star_eq_one_iff.1 (mem_trivialOn.1 hk (star u) hu'))
  exact .inl (mem_supportedOn.1 hg u hu hu')

lemma Gf.supportedOn_compl : supportedOn n S.conjClosureᶜ = trivialOn n S := by
  ext g
  rw [mem_supportedOn, mem_trivialOn]
  refine ⟨fun h w hw ↦ ?_, fun h w hw _ ↦ ?_⟩
  · have hw' : star (star w) ∈ S := by rwa [star_star]
    exact h w (fun h' ↦ h' (.inl hw)) fun h' ↦ h' (.inr hw')
  · rcases not_not.1 hw with h₁ | h₁
    · exact h w h₁
    · exact atPlace_star_eq_one_iff.1 (h (star w) h₁)

/-- Disjoint supports commute. -/
lemma Gf.commute_supportedOn_trivialOn (hg : g ∈ supportedOn n S) (hk : k ∈ trivialOn n S) :
    Commute g k := by
  refine Gf.ext fun u ↦ ?_
  rw [map_mul, map_mul]
  rcases Gf.atPlace_eq_one_or hg hk u with h | h <;> rw [h, one_mul, mul_one]

/-- An element supported on `S ∪ S̄` is determined by its components on `S`. -/
lemma Gf.eq_of_supportedOn (hg : g ∈ supportedOn n S) (hk : k ∈ supportedOn n S)
    (h_eq : ∀ w ∈ S, g.atPlace w = k.atPlace w) : g = k := by
  -- the quotient is both supported on `S ∪ S̄` and trivial on `S`
  have h_supp : g⁻¹ * k ∈ supportedOn n S := mul_mem (inv_mem hg) hk
  have h_triv : g⁻¹ * k ∈ trivialOn n S :=
    mem_trivialOn.2 fun w hw ↦ by rw [map_mul, map_inv, h_eq w hw, inv_mul_cancel]
  refine inv_mul_eq_one.1 (Gf.ext fun u ↦ ?_)
  rw [map_one]
  exact (Gf.atPlace_eq_one_or h_supp h_triv u).elim id id

lemma Gf.mem_stdLevel_iff_of_supportedOn (hg : g ∈ supportedOn n S) :
    g ∈ stdLevel E n ↔ ∀ w ∈ S, g.atPlace w ∈ localIntGL n w := by
  rw [mem_stdLevel_iff]
  refine ⟨fun h w _ ↦ h w, fun h w ↦ ?_⟩
  by_cases hw : w ∈ S
  · exact h w hw
  by_cases hw' : star w ∈ S
  · exact atPlace_star_mem_iff.1 (h (star w) hw')
  rw [mem_supportedOn.1 hg w hw hw']
  exact one_mem _

/-! ### The part supported on `S ∪ S̄`, and generation by local elements -/

@[simp]
lemma star_idem_conjClosure : star (idem S.conjClosure) = idem S.conjClosure := by
  rw [star_idem]
  congr 1
  ext w
  simp only [Set.mem_preimage, Set.mem_union, star_star]
  exact or_comm

variable (n S) in
/-- Keep the components on `S ∪ S̄`, replace the others by `1`. -/
def Gf.componentOn : Gf E n →* Gf E n := U.cutAt (idem_mul_self S.conjClosure) star_idem_conjClosure

open scoped Classical in
@[simp]
lemma Gf.atPlace_componentOn :
    (componentOn n S g).atPlace w = if w ∈ S.conjClosure then g.atPlace w else 1 :=
  map_evalAt_cutGL w S.conjClosure g.val

lemma Gf.componentOn_mem_supportedOn : componentOn n S g ∈ supportedOn n S := by
  classical
  refine mem_supportedOn.2 fun w h₁ h₂ ↦ ?_
  rw [atPlace_componentOn, if_neg]
  rintro (h | h)
  exacts [h₁ h, h₂ h]

lemma Gf.componentOn_mem_stdLevel (hg : g ∈ stdLevel E n) : componentOn n S g ∈ stdLevel E n := by
  classical
  refine mem_stdLevel_iff.2 fun w ↦ ?_
  rw [atPlace_componentOn]
  split_ifs
  exacts [mem_stdLevel_iff.1 hg w, one_mem _]

/-- Split `g` as (part on `S ∪ S̄`) times (part trivial on `S`), preserving integrality. -/
lemma Gf.exists_supportedOn_mul_trivialOn (S : Set (FinPlace E)) (g : Gf E n) :
    ∃ a ∈ supportedOn n S, ∃ b ∈ trivialOn n S,
      g = a * b ∧ (g ∈ stdLevel E n → a ∈ stdLevel E n ∧ b ∈ stdLevel E n) := by
  classical
  refine ⟨componentOn n S g, componentOn_mem_supportedOn, (componentOn n S g)⁻¹ * g,
    mem_trivialOn.2 fun w hw ↦ ?_, (mul_inv_cancel_left _ _).symm, fun hg ↦
    ⟨componentOn_mem_stdLevel hg, mul_mem (inv_mem (componentOn_mem_stdLevel hg)) hg⟩⟩
  have h : w ∈ S.conjClosure := .inl hw
  rw [map_mul, map_inv, atPlace_componentOn, if_pos h, inv_mul_cancel]

/-- `K_0` and the subgroups supported at single pairs `w, w̄` generate `G_f`. -/
lemma Gf.mem_of_stdLevel_le_of_supportedOn_le {H : Subgroup (Gf E n)} (h_std : stdLevel E n ≤ H)
    (h_local : ∀ w : FinPlace E, supportedOn n ({w} : Set (FinPlace E)) ≤ H) (g : Gf E n) :
    g ∈ H := by
  classical
  -- first: everything supported on a finite set, one pair of places at a time
  have h_fin (S : Set (FinPlace E)) (hS : S.Finite) : supportedOn n S ≤ H := by
    induction S, hS using Set.Finite.induction_on with
    | empty =>
      intro k hk
      have h1 : k = 1 := Gf.ext fun w ↦ by
        rw [map_one]
        exact mem_supportedOn.1 hk w (Set.notMem_empty _) (Set.notMem_empty _)
      exact h1 ▸ one_mem H
    | @insert v S _ _ ih =>
      intro k hk
      have h_rest : (componentOn n {v} k)⁻¹ * k ∈ supportedOn n S := by
        refine mem_supportedOn.2 fun w hw hw' ↦ ?_
        rw [map_mul, map_inv, atPlace_componentOn]
        split_ifs with h
        · exact inv_mul_cancel _
        · have hwv : w ≠ v := fun e ↦ h (.inl e)
          have hwv' : star w ≠ v := fun e ↦ h (.inr e)
          rw [inv_one, one_mul]
          exact mem_supportedOn.1 hk w (by simp [hwv, hw]) (by simp [hwv', hw'])
      rw [← mul_inv_cancel_left (componentOn n {v} k) k]
      exact mul_mem (h_local v componentOn_mem_supportedOn) (ih h_rest)
  -- then: cut out the finitely many places where `g` is not integral
  obtain ⟨T, hT, hg⟩ : ∃ T : Set (FinPlace E), T.Finite ∧
      ∀ w ∉ T, g.atPlace w ∈ localIntGL n w :=
    ⟨{w | g.atPlace w ∉ localIntGL n w},
      eventually_cofinite.1 g.eventually_atPlace_mem_localIntGL, fun w hw ↦ not_not.1 hw⟩
  have h_int : (componentOn n T g)⁻¹ * g ∈ stdLevel E n := by
    refine mem_stdLevel_iff.2 fun w ↦ ?_
    rw [map_mul, map_inv, atPlace_componentOn]
    split_ifs with h
    · rw [inv_mul_cancel]
      exact one_mem _
    · rw [inv_one, one_mul]
      exact hg w fun hw ↦ h (.inl hw)
  rw [← mul_inv_cancel_left (componentOn n T g) g]
  exact mul_mem (h_fin T hT componentOn_mem_supportedOn) (h_std h_int)

end ComponentsAtPlaces

section SplitPlaces

variable {E : Type*} [Field E] [NumberField E] {n : Type*} [Fintype n] [DecidableEq n]
  [IsCMField E] {w : FinPlace E} (hw : star w ≠ w) (g : GL n (LocField w))

/-! ### Split places -/

@[local simp]
lemma atPlace_ofSplitPlace_of_ne {u : FinPlace E} (hu : u ≠ w) (hu_star : star u ≠ w) :
    (ofSplitPlace hw g).atPlace u = 1 := by
  change GeneralLinearGroup.map (evalAt u) (singleGL w g * star (singleGL w g⁻¹)) = 1
  rw [map_mul, evalAt_singleGL_of_ne hu, evalAt_star_singleGL hu_star, mul_one]

@[simp]
lemma ofSplitPlace_mem_supportedOn :
    ofSplitPlace hw g ∈ supportedOn n ({w} : Set (FinPlace E)) :=
  mem_supportedOn.2 fun _ hu hu_star ↦ atPlace_ofSplitPlace_of_ne hw g hu hu_star

/-- `ofSplitPlace hw` identifies `GL_n(E_w)` with the elements supported at `w, w̄`. -/
lemma range_ofSplitPlace : (ofSplitPlace hw).range = supportedOn n ({w} : Set (FinPlace E)) := by
  refine le_antisymm ?_ fun k hk ↦ ⟨k.atPlace w, ?_⟩
  · rintro _ ⟨g, rfl⟩
    exact ofSplitPlace_mem_supportedOn hw g
  · refine eq_of_supportedOn (ofSplitPlace_mem_supportedOn hw _) hk fun u hu ↦ ?_
    rw [Set.mem_singleton_iff.1 hu]
    exact atPlace_ofSplitPlace hw _

@[simp]
lemma ofSplitPlace_mem_stdLevel : ofSplitPlace hw g ∈ stdLevel E n ↔ g ∈ localIntGL n w := by
  rw [mem_stdLevel_iff_of_supportedOn (ofSplitPlace_mem_supportedOn hw g)]
  simp only [Set.mem_singleton_iff, forall_eq, atPlace_ofSplitPlace]

@[fun_prop]
lemma continuous_ofSplitPlace : Continuous (ofSplitPlace (n := n) hw) := by
  have h_mat : Continuous (placeMatrix (n := n) w) :=
    (continuous_id.matrix_map (continuous_singleAdele w)).add continuous_const
  have h : Continuous (singleGL (n := n) w) := Continuous.units_map _ h_mat
  exact Continuous.subtype_mk (h.mul (h.comp continuous_inv).star)
    fun g ↦ singleGL_mul_star_singleGL_inv_mem_U hw g

variable {S : Finset (FinPlace E)} (hS : ∀ w ∈ S, star w ∉ S)

include hS in
private lemma star_ne_of_mem (v w : S) : star (v : FinPlace E) ≠ w :=
  fun e ↦ hS v v.2 (e ▸ w.2)

/-- Prescribed components `g w` at the split places `w ∈ S`, and `1` away from `S ∪ S̄`. -/
def ofSplitPlaces : (∀ w : S, GL n (LocField w.val)) →* Gf E n :=
  noncommPiCoprod (fun w : S ↦ ofSplitPlace (n := n) (w := w.val) (star_ne_of_mem hS w w))
    fun v w hvw g h ↦
      commute_supportedOn_trivialOn (ofSplitPlace_mem_supportedOn _ _)
        (mem_trivialOn.2 fun u hu ↦ by
          rw [Set.mem_singleton_iff.1 hu]
          exact atPlace_ofSplitPlace_of_ne _ h (Subtype.coe_injective.ne hvw)
            (star_ne_of_mem hS v w))

private lemma ofSplitPlaces_mulSingle (v : S) (x : GL n (LocField v.val)) :
    ofSplitPlaces (n := n) hS (Pi.mulSingle v x) =
      ofSplitPlace (n := n) (w := v.val) (star_ne_of_mem hS v v) x :=
  MonoidHom.noncommPiCoprod_mulSingle _ v x

@[simp]
lemma atPlace_ofSplitPlaces (g : (i : S) → GL n (LocField (i : FinPlace E))) (w : S) :
    (ofSplitPlaces (n := n) hS g).atPlace w = g w := by
  -- two homomorphisms from the product: it is enough to compare them on one factor
  have h : (Gf.atPlace (n := n) (w : FinPlace E)).comp (ofSplitPlaces hS) =
      Pi.evalMonoidHom (fun i : S ↦ GL n (LocField i.val)) w := by
    refine pi_ext fun v x ↦ ?_
    change (ofSplitPlaces (n := n) hS (Pi.mulSingle v x)).atPlace w = Pi.mulSingle v x w
    rw [ofSplitPlaces_mulSingle]
    rcases eq_or_ne w v with rfl | hwv
    · rw [Pi.mulSingle_eq_same]
      exact atPlace_ofSplitPlace _ x
    · rw [Pi.mulSingle_eq_of_ne hwv]
      exact atPlace_ofSplitPlace_of_ne _ x (Subtype.coe_injective.ne hwv) (star_ne_of_mem hS w v)
  exact DFunLike.congr_fun h g

lemma ofSplitPlaces_mem_supportedOn (g : (i : S) → GL n (LocField (i : FinPlace E))) :
    ofSplitPlaces hS g ∈ supportedOn n S := by
  refine mem_supportedOn.2 fun u hu hu_star ↦ ?_
  have h : (Gf.atPlace (n := n) u).comp (ofSplitPlaces hS) = 1 := by
    refine pi_ext fun v x ↦ ?_
    change (ofSplitPlaces (n := n) hS (Pi.mulSingle v x)).atPlace u = 1
    have huv : u ≠ v.val := fun e ↦ hu (Finset.mem_coe.2 (e ▸ v.2))
    have huv' : star u ≠ v.val := fun e ↦ hu_star (Finset.mem_coe.2 (e ▸ v.2))
    rw [ofSplitPlaces_mulSingle]
    exact atPlace_ofSplitPlace_of_ne _ x huv huv'
  exact DFunLike.congr_fun h g

lemma ofSplitPlaces_mem_stdLevel (g : (i : S) → GL n (LocField (i : FinPlace E))) :
    ofSplitPlaces hS g ∈ stdLevel E n ↔ ∀ w : S, g w ∈ localIntGL n w := by
  rw [mem_stdLevel_iff_of_supportedOn (ofSplitPlaces_mem_supportedOn hS g)]
  refine ⟨fun h w ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [← atPlace_ofSplitPlaces hS g w]
    exact h w w.2
  · have e : (ofSplitPlaces (n := n) hS g).atPlace w = g ⟨w, hw⟩ :=
      atPlace_ofSplitPlaces hS g ⟨w, hw⟩
    rw [e]
    exact h ⟨w, hw⟩

end SplitPlaces

end New

end

/-!
## Block sums and changes of index set

Negation of spaces and the signed standard spaces use a unit of `Ô` of norm `-1`
(`New.Weil.normNegOne`), available under `New.HasPrimitiveRoot5040`.
-/

noncomputable section SpaceOperations

open NumberField Matrix

namespace New

section

variable {m n R : Type*} [DecidableEq m] [DecidableEq n] [CommRing R]

/-! ### Sign matrices, and blocks and reindexing over a ring -/

/-- `(g, h) ↦ diag(g, h)`. -/
@[simps! apply_val]
def blockGL [Fintype m] [Fintype n] : GL m R × GL n R →* GL (m ⊕ n) R :=
  MonoidHom.toHomUnits
    { toFun g := fromBlocks g.1.val 0 0 g.2.val
      map_one' := fromBlocks_one
      map_mul' g h := by
        rw [fromBlocks_multiply]
        simp }

lemma signMatrix_sum (s : m → ℤˣ) (t : n → ℤˣ) :
    fromBlocks (signMatrix s) 0 0 (signMatrix t) = signMatrix (n := m ⊕ n) (s ⊕ᵥ t) := by
  rw [signMatrix, signMatrix, signMatrix, fromBlocks_diagonal]
  congr 1
  funext i
  cases i <;> rfl

@[simp]
lemma signMatrix_neg (s : n → ℤˣ) : signMatrix (-s) = -signMatrix (n := n) s := by
  rw [signMatrix, signMatrix, diagonal_neg]
  congr 1
  funext i
  simp

variable [Fintype m] [Fintype n] [StarRing R] (e : m ≃ n) {J : Matrix m m R}

/-- Relabel rows and columns along `e`. -/
@[simps! apply_val]
def reindexGL : GL m R ≃* GL n R := Units.mapEquiv (reindexRingEquiv R e).toMulEquiv

/-- `U J × U J' → U (J ⊕ J')`, block diagonal. -/
def U.sum {J' : Matrix n n R} {J'' : Matrix (m ⊕ n) (m ⊕ n) R} (h : fromBlocks J 0 0 J' = J'') :
    U J × U J' →* U J'' :=
  (blockGL.comp ((U J).subtype.prodMap (U J').subtype)).codRestrict (U J'') fun g ↦ by
    refine mem_U.2 ?_
    change (fromBlocks g.1.val.val 0 0 g.2.val.val)ᴴ * J'' *
      fromBlocks g.1.val.val 0 0 g.2.val.val = J''
    subst h
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    rw [mem_U.1 g.1.2, mem_U.1 g.2.2]

/-- Block diagonal sum for identity forms. -/
abbrev U.blockSumOne :
    U (1 : Matrix m m R) × U (1 : Matrix n n R) →* U (1 : Matrix (m ⊕ n) (m ⊕ n) R) :=
  sum (fromBlocks_one (l := m) (m := n) (α := R))

/-- Relabelling identifies `U J` with the unitary group of the relabelled form. -/
def U.reindex {J' : Matrix n n R} (h : J.submatrix e.symm e.symm = J') : U J ≃* U J' where
  toEquiv := (reindexGL e).toEquiv.subtypeEquiv fun g ↦ by
    subst h
    change g.valᴴ * J * g.val = J ↔
      (g.val.submatrix e.symm e.symm)ᴴ * J.submatrix e.symm e.symm * g.val.submatrix e.symm e.symm =
        J.submatrix e.symm e.symm
    rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
    exact ((Matrix.reindex e e).injective.eq_iff).symm
  map_mul' a b := Subtype.ext (map_mul (reindexGL e) a.val b.val)

variable {l : Type*} [Fintype l] [DecidableEq l] (e : m ⊕ l ≃ n)

/-- `U_m × U_l → U_n` along `m ⊕ l ≃ n`. -/
def U.block : U (1 : Matrix m m R) × U (1 : Matrix l l R) →* U (1 : Matrix n n R) :=
  (reindex e (submatrix_one_equiv e.symm)).toMonoidHom.comp blockSumOne

@[simp]
lemma U.block_val (g : U (1 : Matrix m m R) × U (1 : Matrix l l R)) :
    (block e g).val.val = (fromBlocks g.1 0 0 g.2).submatrix e.symm e.symm := rfl

end

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ}

/-! ### The adelic unitary groups -/

/-- Block diagonal sum of adelic unitary groups. -/
def G.sum : G E s × G E t →* G E (s ⊕ᵥ t) :=
  .prod (.mk' (fun g w ↦ U.sum (signMatrix_sum s t) (g.1.1 w, g.2.1 w))
      fun a b ↦ funext fun w ↦
        map_mul (U.sum (signMatrix_sum s t)) (a.1.1 w, a.2.1 w) (b.1.1 w, b.2.1 w))
    ((U.blockSumOne (m := n) (n := m) (R := 𝔸f E)).comp
      (.prodMap (.snd (GInf E s) (Gf E n)) (.snd (GInf E t) (Gf E m))))

@[simp]
lemma G.adeleMatrix_sum (g : G E s × G E t) :
    (sum g).adeleMatrix = g.1.adeleMatrix.fromBlocks 0 0 g.2.adeleMatrix :=
  Matrix.ext fun i j ↦ by cases i <;> cases j <;> rfl

/-- `U(J) = U(-J)` at each infinite place, so the groups for `s` and `-s` are the same. -/
def G.neg : G E s ≃* G E (-s) :=
  .prodCongr (.piCongrRight fun _ ↦ MulEquiv.subgroupCongr (by
    ext g
    rw [mem_U, mem_U, signMatrix_neg, Matrix.mul_neg, Matrix.neg_mul, neg_inj])) (.refl (Gf E n))

omit [IsCMField E] [Fintype m] [Fintype n] in
lemma stdForm_sum : fromBlocks (stdForm E s) 0 0 (stdForm E t) = stdForm E (s ⊕ᵥ t) := by
  rw [stdForm, stdForm, stdForm, fromBlocks_diagonal]
  congr 1
  funext i
  cases i <;> rfl

private lemma stdForm_submatrix (e : n ≃ m) (h : s ∘ e.symm = t) :
    (stdForm E s).submatrix e.symm e.symm = stdForm E t := by
  subst h
  rw [stdForm, stdForm, submatrix_diagonal_equiv]
  rfl

end

variable {E : Type*} [Field E] [CMType E] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n] {s : n → ℤˣ} {t : m → ℤˣ} (V : Space E n s) (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

/-- Adelic matrices with the right Gram matrix at each place glue to a point. -/
lemma gram_mkAdelicGL {J : Matrix n n E} {a : InfinitePlace E → GL n ℂ} {b : GL n (𝔸f E)}
    (ha : ∀ w : InfinitePlace E, (a w).valᴴ * map J (Φ w) * (a w).val = signMatrix s)
    (hb : b.valᴴ * J.map (algebraMap E (𝔸f E)) * b.val = 1) :
    (mkAdelicGL (a, b)).valᴴ * J.map toAdele * (mkAdelicGL (a, b)).val = stdForm E s := by
  refine matrix_ext_𝔸 (fun w ↦ ?_) ?_
  · rw [map_conjTranspose_mul_mul (evalInf w) (fun _ ↦ rfl), stdForm_map_evalInf]
    exact ha w
  · rw [map_conjTranspose_mul_mul (RingHom.snd (InfinitePlace E → ℂ) (𝔸f E)) (fun _ ↦ rfl),
      stdForm_map_snd]
    exact hb

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (e : n ≃ m) (h : s ∘ e.symm = t)
  (g : G E s)

@[simp]
lemma G.adeleMatrix_neg : (neg g).adeleMatrix = g.adeleMatrix := Matrix.ext fun _ _ ↦ rfl

/-- Relabel rows and columns in every component. -/
def G.reindex : G E s ≃* G E t :=
  toUnitary.trans ((U.reindex e (stdForm_submatrix e h)).trans toUnitary.symm)

@[simp]
lemma G.adeleMatrix_reindex :
    (reindex e h g).adeleMatrix = g.adeleMatrix.submatrix e.symm e.symm := rfl

end

variable [HasPrimitiveRoot5040 E]

/-! ### A unit of norm `-1` and the standard spaces -/

private lemma exists_normNegOne (E : Type*) [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] : ∃ x : (Ô E)ˣ, star (x : 𝔸f E) * x = -1 :=
  exists_unit_star_mul_self_eq (u := -1) (by rw [star_neg, star_one]) fun w ↦ by
    change Valued.v (-1 : LocField w) = 1
    rw [Valuation.map_neg, map_one]

/-- A chosen unit `ε` of `Ô` with `ε̄ ε = -1`. -/
def Weil.normNegOne {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] :
    (Ô E)ˣ :=
  (exists_normNegOne E).choose

open Weil

@[simp]
lemma star_normNegOne_mul_self {E : Type*} [Field E] [NumberField E] [IsCMField E]
    [HasPrimitiveRoot5040 E] : star normNegOne.val.val * normNegOne.val.val = (-1 : 𝔸f E) :=
  (exists_normNegOne E).choose_spec

variable (E)

/-- The idele `(1, ε)`. -/
def normNegOneIdele (E : Type*) [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E] :
    (𝔸 E)ˣ := normNegOne.map (MonoidHom.prod 1 (Ô E).subtype.toMonoidHom)

private lemma star_normNegOneIdele_mul_self :
    star (normNegOneIdele E : 𝔸 E) * (normNegOneIdele E : 𝔸 E) = (1, -1) :=
  Prod.ext (by
    change star (1 : InfinitePlace E → ℂ) * 1 = 1
    rw [star_one, one_mul]) star_normNegOne_mul_self

/-- The space `diag(s)`, with point `1` in the positive and `(1, ε)` in the negative
coordinates. -/
def signedSpace (s : n → ℤˣ) : Space E n s where
  J := diagonal fun i ↦ s i
  x := diagGL fun i ↦ if s i = 1 then 1 else normNegOneIdele E
  gram_point := by
    rw [coe_diagGL, diagonal_conjTranspose, diagonal_map (map_zero _), diagonal_mul_diagonal,
      diagonal_mul_diagonal, stdForm]
    congr 1
    funext i
    dsimp only [Pi.star_apply]
    rcases Int.units_eq_one_or (s i) with h | h
    · rw [if_pos h]
      refine Prod.ext (funext fun w ↦ ?_) ?_ <;> simp [h]
    · -- the norm `-1` of the point cancels the sign
      rw [if_neg (by rw [h]; decide), h, show (((-1 : ℤˣ) : ℤ) : E) = -1 by simp, map_neg,
        map_one, mul_neg_one, neg_mul, star_normNegOneIdele_mul_self]
      refine Prod.ext (funext fun w ↦ ?_) ?_ <;> simp

variable {E}

namespace Space

/-! ### Operations on spaces -/

/-- Orthogonal direct sum. -/
def sum (W : Space E m t) : Space E (n ⊕ m) (s ⊕ᵥ t) where
  J := V.J.fromBlocks 0 0 W.J
  x := blockGL (V.x, W.x)
  gram_point := by
    change (fromBlocks V.x.val 0 0 W.x.val)ᴴ * (fromBlocks V.J 0 0 W.J).map toAdele *
      fromBlocks V.x.val 0 0 W.x.val = stdForm E (s ⊕ᵥ t)
    rw [← stdForm_sum, ← V.gram_point, ← W.gram_point, fromBlocks_map, fromBlocks_conjTranspose,
      fromBlocks_multiply, fromBlocks_multiply]
    simp only [conjTranspose_zero, Matrix.map_zero toAdele (map_zero _), Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]

/-- The same space in another index set. -/
def reindex : Space E m t where
  J := V.J.reindex e e
  x := reindexGL e V.x
  gram_point := by
    change (V.x.val.submatrix e.symm e.symm)ᴴ * (V.J.submatrix e.symm e.symm).map toAdele *
      V.x.val.submatrix e.symm e.symm = stdForm E t
    rw [← submatrix_map, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      V.gram_point]
    exact stdForm_submatrix e h

/-- The space `-J` with signs `-s`; the point is scaled by `(1, ε)`. -/
def neg : Space E n (-s) where
  J := -V.J
  x := normNegOneIdele E • V.x
  gram_point := by
    have hJ : (-V.J).map toAdele = -(V.J.map toAdele) := Matrix.ext fun i j ↦ map_neg _ _
    change ((normNegOneIdele E : 𝔸 E) • V.x.val)ᴴ * (-V.J).map toAdele *
      ((normNegOneIdele E : 𝔸 E) • V.x.val) = stdForm E (-s)
    rw [hJ, conjTranspose_smul, Matrix.mul_neg, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, V.gram_point, star_normNegOneIdele_mul_self, stdForm, stdForm,
      ← diagonal_smul, diagonal_neg]
    congr 1
    funext i
    exact Prod.ext (funext fun _ ↦ by simp) (by simp)

/-- Move the point by `g ∈ G`. -/
def move : Space E n s where
  J := V.J
  x := V.x * g.toUnitary.1
  gram_point := by
    rw [Units.val_mul, gram_mul, V.gram_point]
    exact mem_U.1 g.toUnitary.2

attribute [simps J] signedSpace sum reindex neg move

end Space

end New

end SpaceOperations
