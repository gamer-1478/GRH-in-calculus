import Lib.ClassField.GaloisCohomology.ContinuousCocycles
import Lib.General.Topology
import Mathlib

/-!
# Characters as compatible residues: `ℚ/ℤ`, finite levels, duality

Model. An element of `ℚ/ℤ` is a fraction mod `1`, i.e. the unit phase `exp (2πix)`; its `n`-torsion
is `ZMod n` (`b ↦ b/n`). A continuous character of a profinite group takes finitely many values, so
a finite set of characters is a single level `N`, a map to `(ZMod N)^S`. Duality at level `N` is
linear algebra: a functional on `(ZMod N)^S` is `x ↦ ∑ c_χ x_χ`.
-/

noncomputable section

/-! ## `ℚ/ℤ`, `ZMod n` and finite abelian groups -/

section RatModInt

open Function Complex

variable {n : ℕ} {G H A B W : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Monoid H] [TopologicalSpace H] [AddCommGroup A] [AddCommGroup B] [AddCommGroup W]

/-- With an open kernel every preimage is a union of cosets of the kernel, hence open. -/
lemma Continuous.of_isOpen_ker (f : G →* H) (h_open : f.ker.IsOpen) : Continuous f := by
  refine ⟨fun s _ ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
  have h : (fun y ↦ x⁻¹ * y) ⁻¹' (f.ker : Set G) ∈ nhds x :=
    (h_open.preimage (continuous_const.mul continuous_id)).mem_nhds (by simp)
  filter_upwards [h] with y hy
  have h1 : f (x⁻¹ * y) = 1 := hy
  have h2 : f y = f x := by rw [← mul_inv_cancel_left x y, map_mul, h1, mul_one]
  change f y ∈ s
  rw [h2]
  exact hx

namespace New.QZ

lemma mk_surjective : Surjective mk := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples 1)

lemma mk_eq_zero_iff {x : ℚ} : mk x = 0 ↔ ∃ k : ℤ, x = k := by
  change ((x : ℚ) : ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp [eq_comm]

lemma mk_intCast (k : ℤ) : mk (k : ℚ) = 0 := mk_eq_zero_iff.2 ⟨k, rfl⟩

/-- Every element has finite order: clear the denominator. -/
lemma isAddTorsion : IsAddTorsion QZ := by
  intro a
  obtain ⟨x, rfl⟩ := mk_surjective a
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨x.den, x.den_pos, ?_⟩
  rw [← map_nsmul, nsmul_eq_mul, mul_comm, Rat.mul_den_eq_num, mk_intCast]

/-- `k / n` vanishes mod `1` exactly when `n ∣ k`. -/
lemma zsmul_mk_inv_eq_zero_iff (hn : 0 < n) (k : ℤ) : k • mk (n : ℚ)⁻¹ = 0 ↔ (n : ℤ) ∣ k := by
  have h0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [← map_zsmul, zsmul_eq_mul, mk_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    rw [mul_inv_eq_iff_eq_mul₀ h0, mul_comm] at hm
    exact_mod_cast hm
  · rintro ⟨m, rfl⟩
    exact ⟨m, by push_cast; field_simp⟩

lemma addOrderOf_mk_inv (hn : 0 < n) : addOrderOf (mk (n : ℚ)⁻¹) = n := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero ?_) ?_
  · rw [← natCast_zsmul]
    exact (zsmul_mk_inv_eq_zero_iff hn _).2 dvd_rfl
  · have h := addOrderOf_nsmul_eq_zero (mk (n : ℚ)⁻¹)
    rw [← natCast_zsmul, zsmul_mk_inv_eq_zero_iff hn] at h
    exact_mod_cast h

/-- The phase `x ↦ exp (2πix)`. -/
def expUnit : Multiplicative QZ →* ℂˣ :=
  AddMonoidHom.toMultiplicativeLeft
    (QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ))
      (AddMonoidHom.mk' (fun x : ℚ ↦ Additive.ofMul
          (Units.mk0 (exp (x * (2 * Real.pi * I))) (exp_ne_zero _)))
        fun a b ↦ by
          refine congrArg Additive.ofMul (Units.ext ?_)
          simp only [Units.val_mul, Units.val_mk0, Rat.cast_add, add_mul, exp_add])
      (by
        rw [AddSubgroup.zmultiples_le]
        refine congrArg Additive.ofMul (Units.ext ?_)
        simp [exp_two_pi_mul_I]) : QZ →+ Additive ℂˣ)

lemma coe_expUnit_ofAdd_mk (x : ℚ) :
    (expUnit (.ofAdd (mk x)) : ℂ) = Complex.exp (x * (2 * Real.pi * Complex.I)) := rfl

lemma expUnit_eq_one_iff {a : Multiplicative QZ} : expUnit a = 1 ↔ a = 1 := by
  obtain ⟨x, rfl⟩ : ∃ x : ℚ, Multiplicative.ofAdd (mk x) = a := mk_surjective a.toAdd
  rw [Units.ext_iff, coe_expUnit_ofAdd_mk, Units.val_one, exp_eq_one_iff, ofAdd_eq_one,
    mk_eq_zero_iff]
  refine exists_congr fun k ↦ ?_
  rw [mul_left_inj' two_pi_I_ne_zero]
  norm_cast

/-- Homomorphisms into a divisible group extend (Baer). -/
lemma exists_extend [DivisibleBy W ℤ] (f : A →+ B) (u : A →+ W) (h_ker : f.ker ≤ u.ker) :
    ∃ v : B →+ W, ∀ a : A, v (f a) = u a := by
  obtain ⟨v, hv⟩ := (Module.Baer.of_divisible W).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift f) (QuotientAddGroup.kerLift_injective f)
    (QuotientAddGroup.lift f.ker u h_ker)
  exact ⟨v, fun a ↦ DFunLike.congr_fun hv (QuotientAddGroup.mk a)⟩

lemma eq_zero_of_forall_hom_eq_zero {a : A} (h_eval : ∀ u : A →+ QZ, u a = 0) : a = 0 :=
  CharacterModule.eq_zero_of_character_apply h_eval

/-! ### The embedding `b ↦ b / n` of `ZMod n` -/

/-- `b ↦ b.val / n mod 1`; additive because the carry is an integer. -/
def ofZMod (n : ℕ) [NeZero n] : ZMod n →+ QZ :=
  AddMonoidHom.mk' (fun b ↦ mk (b.val / n)) fun a b ↦ by
    have h0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    have h : (a.val : ℚ) / n + b.val / n = (a + b).val / n + (((a.val + b.val) / n : ℕ) : ℤ) := by
      have e : ((a + b).val : ℚ) + n * (((a.val + b.val) / n : ℕ) : ℚ) = a.val + b.val := by
        rw [ZMod.val_add]
        exact_mod_cast Nat.mod_add_div (a.val + b.val) n
      rw [Int.cast_natCast]
      field_simp
      linear_combination -e
    rw [← map_add, h, map_add, mk_intCast, add_zero]

variable [NeZero n]

lemma ofZMod_apply (b : ZMod n) : ofZMod n b = mk (b.val / n) := rfl

@[simp]
lemma ofZMod_injective : Injective (ofZMod n) := by
  rw [injective_iff_map_eq_zero]
  intro b hb
  obtain ⟨k, hk⟩ := mk_eq_zero_iff.1 hb
  have hn : (0 : ℚ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have h1 : (k : ℚ) < 1 := by
    rw [← hk, div_lt_one hn]
    exact_mod_cast ZMod.val_lt b
  have h2 : (0 : ℚ) ≤ k := by rw [← hk]; positivity
  have hk0 : k = 0 := by
    have : k < 1 := by exact_mod_cast h1
    have : 0 ≤ k := by exact_mod_cast h2
    omega
  rw [hk0, Int.cast_zero, div_eq_zero_iff] at hk
  exact (ZMod.val_eq_zero b).1 (by exact_mod_cast hk.resolve_right hn.ne')

lemma exists_ofZMod {a : QZ} (ha : n • a = 0) : ∃ b : ZMod n, ofZMod n b = a := by
  obtain ⟨x, rfl⟩ := mk_surjective a
  rw [← map_nsmul, nsmul_eq_mul, mk_eq_zero_iff] at ha
  obtain ⟨k, hk⟩ := ha
  have h0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  refine ⟨(k : ZMod n), ?_⟩
  have hv : (((k : ZMod n).val : ℕ) : ℤ) = k % n := ZMod.val_intCast k
  have e : ((k : ZMod n).val : ℚ) + n * ((k / n : ℤ) : ℚ) = k := by
    have := Int.emod_add_mul_ediv k n
    rw [← hv] at this
    exact_mod_cast this
  have hx : x = (k : ZMod n).val / n + ((k / n : ℤ) : ℚ) := by
    field_simp
    linear_combination hk - e
  rw [ofZMod_apply]
  conv_rhs => rw [hx, map_add, mk_intCast, add_zero]

lemma bijective_ofZMod_comp (h_exp : ∀ a : A, n • a = 0) :
    Bijective ((ofZMod n).comp (M := A)) := by
  refine ⟨fun g g' h ↦ (AddMonoidHom.cancel_left ofZMod_injective).1 h, fun f ↦ ?_⟩
  choose g hg using fun a : A ↦ exists_ofZMod (n := n) (a := f a)
    (by rw [← map_nsmul, h_exp, map_zero])
  exact ⟨AddMonoidHom.mk' g fun a b ↦ ofZMod_injective (by rw [map_add, hg, hg, hg, map_add]),
    AddMonoidHom.ext hg⟩

end QZ

variable (A) [Finite A]

/-- A finite abelian group and its dual have the same order: characters into `ℚ/ℤ` are the unit
phase characters `A → ℂ`, of which there are `|A|`. -/
@[simp]
lemma card_hom_QZ : Nat.card (A →+ QZ) = Nat.card A := by
  have := Fintype.ofFinite A
  let ph (u : A →+ QZ) : AddChar A ℂ :=
    { toFun := fun a ↦ (QZ.expUnit (.ofAdd (u a)) : ℂ)
      map_zero_eq_one' := by rw [map_zero, ofAdd_zero, map_one, Units.val_one]
      map_add_eq_mul' := fun a b ↦ by rw [map_add, ofAdd_add, map_mul, Units.val_mul] }
  have inj : Function.Injective ph := fun u v h ↦ by
    refine AddMonoidHom.ext fun a ↦ ?_
    have h1 : QZ.expUnit (.ofAdd (u a)) = QZ.expUnit (.ofAdd (v a)) :=
      Units.ext (DFunLike.congr_fun h a)
    have h2 : QZ.expUnit (.ofAdd (u a) / .ofAdd (v a)) = 1 := by
      rw [map_div, h1, div_self']
    exact div_eq_one.1 (QZ.expUnit_eq_one_iff.1 h2)
  have surj : Function.Surjective ph := fun ψ ↦ by
    have hN : NeZero (Fintype.card A) := ⟨Fintype.card_ne_zero⟩
    -- every value is an `|A|`-th root of unity
    have root (a : A) : ∃ x : ℚ, ψ a = Complex.exp (x * (2 * Real.pi * Complex.I)) := by
      have h1 : ψ a ^ Fintype.card A = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one]
      obtain ⟨i, -, hi⟩ := (Complex.isPrimitiveRoot_exp _ Fintype.card_ne_zero)
        |>.eq_pow_of_pow_eq_one h1
      refine ⟨i / Fintype.card A, ?_⟩
      rw [← hi, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    choose x hx using root
    have val (a : A) : (QZ.expUnit (.ofAdd (QZ.mk (x a))) : ℂ) = ψ a := (hx a).symm
    have add (a b : A) : QZ.mk (x (a + b)) = QZ.mk (x a) + QZ.mk (x b) := by
      have h1 : QZ.expUnit (.ofAdd (QZ.mk (x (a + b)))) =
          QZ.expUnit (.ofAdd (QZ.mk (x a) + QZ.mk (x b))) := by
        refine Units.ext ?_
        rw [ofAdd_add, map_mul, Units.val_mul, val, val, val, AddChar.map_add_eq_mul]
      have h2 : QZ.expUnit (.ofAdd (QZ.mk (x (a + b))) / .ofAdd (QZ.mk (x a) + QZ.mk (x b))) = 1 :=
        by rw [map_div, h1, div_self']
      exact div_eq_one.1 (QZ.expUnit_eq_one_iff.1 h2)
    exact ⟨AddMonoidHom.mk' (fun a ↦ QZ.mk (x a)) add, DFunLike.ext _ _ val⟩
  rw [Nat.card_eq_of_bijective ph ⟨inj, surj⟩, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    AddChar.card_eq]

instance : Finite (A →+ QZ) :=
  Nat.finite_of_card_ne_zero (by rw [card_hom_QZ]; exact Nat.card_pos.ne')

end New

end RatModInt

/-! ## Characters of a profinite group and its abelianisation -/

namespace New

open Subgroup QuotientGroup QZ

variable {G C : Type*} [Group G] [CommGroup C] [TopologicalSpace G] [IsTopologicalGroup G]

attribute [instance] isClosed_topologicalClosure

namespace QZChar

/-- Level-`n` characters (`ℤ/n`-valued cocycles) as characters into `ℚ/ℤ`. -/
noncomputable abbrev ofZModCocycle (n : ℕ) [NeZero n] :
    Z1 (Representation.trivial ℤ G (ZMod n)) →+ QZChar G :=
  pairMapZ1 (ContinuousMonoidHom.id G) (ofZMod n).toIntLinearMap

omit [IsTopologicalGroup G] in
lemma continuous_val (χ : QZChar G) : Continuous χ.val :=
  χ.prop.1

instance (χ : QZChar G) : Fact (toHom χ).ker.IsOpen :=
  ⟨(continuous_val χ).isOpen_preimage {0} (isOpen_discrete _)⟩

@[simp]
theorem abelianLift_mk (χ : QZChar G) (g : G) :
    abelianLift χ g = Multiplicative.ofAdd (χ.val g) := rfl

@[fun_prop]
lemma continuous_abelianLift (χ : QZChar G) : Continuous (abelianLift χ) :=
  (continuous_val χ).quotient_lift _

omit [IsTopologicalGroup G] in
lemma isOpen_ker (χ : QZChar G) : (ker χ).IsOpen := Fact.out

omit [IsTopologicalGroup G] in
/-- A level `V` avoiding `σ` modulo `ker f` carries a character separating `σ` from `ker f`. -/
lemma exists_apply_ne_zero_of_notMem_ker [NonarchimedeanGroup G] (f : G →* C) (σ : G)
    (hf : IsClosed (f.ker : Set G)) (hσ : σ ∉ f.ker) :
    ∃ χ : QZChar G, (∀ g ∈ f.ker, χ.val g = 0) ∧ χ.val σ ≠ 0 := by
  have hnhds : (fun g ↦ σ * g) ⁻¹' (f.ker : Set G)ᶜ ∈ nhds (1 : G) :=
    (hf.isOpen_compl.preimage (continuous_const.mul continuous_id)).mem_nhds
      (by simpa using hσ)
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean _ hnhds
  have h_ne : Additive.ofMul (f σ : C ⧸ V.toSubgroup.map f) ≠ 0 := by
    intro h0
    obtain ⟨g, hg, hfg⟩ : ∃ g ∈ V.toSubgroup, f g = f σ :=
      (QuotientGroup.eq_one_iff (f σ)).1 h0
    refine hV (V.toSubgroup.inv_mem hg) ?_
    change f (σ * g⁻¹) = 1
    rw [map_mul, map_inv, hfg, mul_inv_cancel]
  obtain ⟨u, hu⟩ : ∃ u : Additive (C ⧸ V.toSubgroup.map f) →+ QZ,
      u (.ofMul (f σ : C ⧸ V.toSubgroup.map f)) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_ne (eq_zero_of_forall_hom_eq_zero h)
  let ψ : G →* Multiplicative QZ :=
    (u.toMultiplicativeRight.comp (mk' (V.toSubgroup.map f))).comp f
  have h_le : V.toSubgroup ≤ ψ.ker := by
    intro g hg
    have h1 : (f g : C ⧸ V.toSubgroup.map f) = 1 :=
      (QuotientGroup.eq_one_iff (f g)).2 (mem_map_of_mem f hg)
    change ψ g = 1
    change u.toMultiplicativeRight (f g : C ⧸ V.toSubgroup.map f) = 1
    rw [h1, map_one]
  have h_cont : Continuous ψ := .of_isOpen_ker ψ (isOpen_mono h_le V.isOpen)
  refine ⟨⟨fun g ↦ (ψ g).toAdd, continuous_toAdd.comp h_cont,
    fun a b ↦ by simp [map_mul]⟩, fun g hg ↦ ?_, hu⟩
  change u (.ofMul (f g : C ⧸ V.toSubgroup.map f)) = 0
  rw [MonoidHom.mem_ker.1 hg, QuotientGroup.mk_one, ofMul_one, map_zero]

variable [CompactSpace G]

/-- A character of a compact group takes finitely many values, hence has a finite level. -/
lemma isOfFinAddOrder_of_compactSpace (χ : QZChar G) : IsOfFinAddOrder χ := by
  classical
  have hfin : (Set.range χ.val).Finite :=
    (isCompact_range (continuous_val χ)).finite_of_discrete
  refine isOfFinAddOrder_iff_nsmul_eq_zero.2
    ⟨∏ a ∈ hfin.toFinset, addOrderOf a,
      Finset.prod_pos fun a _ ↦ (isAddTorsion a).addOrderOf_pos, ?_⟩
  refine Subtype.ext (funext fun g ↦ ?_)
  change (∏ a ∈ hfin.toFinset, addOrderOf a) • χ.val g = 0
  exact addOrderOf_dvd_iff_nsmul_eq_zero.1
    (Finset.dvd_prod_of_mem _ (hfin.mem_toFinset.2 ⟨g, rfl⟩))

/-- Duality at a finite level: an additive `t` on characters is a point on any finite set `S`.
Otherwise a functional `x ↦ ∑ c_χ x_χ` kills all points but not `(t χ)`. -/
lemma exists_eval_eq_on_finset (t : QZChar G →+ QZ) (S : Finset (QZChar G)) :
    ∃ g : G, ∀ χ ∈ S, χ.val g = t χ := by
  classical
  let Φ : Additive G →+ (S → QZ) :=
    AddMonoidHom.mk' (fun g χ ↦ (χ : QZChar G).val g.toMul) fun a b ↦
      funext fun χ ↦ QZChar.apply_mul _ _ _
  let τ : S → QZ := fun χ ↦ t χ
  suffices h : τ ∈ Φ.range by
    obtain ⟨g, hg⟩ := h
    exact ⟨g.toMul, fun χ hχ ↦ congrFun hg ⟨χ, hχ⟩⟩
  by_contra hτ
  obtain ⟨u, hu⟩ : ∃ u : (S → QZ) ⧸ Φ.range →+ QZ, u (QuotientAddGroup.mk τ) ≠ 0 := by
    by_contra h
    push Not at h
    exact hτ ((QuotientAddGroup.eq_zero_iff τ).1 (eq_zero_of_forall_hom_eq_zero h))
  let w : (S → QZ) →+ QZ := u.comp (QuotientAddGroup.mk' Φ.range)
  -- a common level for `S`
  set N := ∏ χ ∈ S, addOrderOf χ with hNdef
  have hNpos : 0 < N := Finset.prod_pos fun χ _ ↦
    (isOfFinAddOrder_of_compactSpace χ).addOrderOf_pos
  have : NeZero N := ⟨hNpos.ne'⟩
  have level (χ : S) : N • (χ : QZChar G) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.1 (Finset.dvd_prod_of_mem _ χ.2)
  have one_tor : N • ofZMod N 1 = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  -- the coefficients of `w`
  have coeff (χ : S) : ∃ c : ZMod N, ofZMod N c = w (Pi.single χ (ofZMod N 1)) :=
    exists_ofZMod (by rw [← map_nsmul, ← Pi.single_smul, one_tor, Pi.single_zero, map_zero])
  choose c hc using coeff
  have lin (χ : S) (x : QZ) (hx : N • x = 0) : w (Pi.single χ x) = (c χ).val • x := by
    obtain ⟨b, rfl⟩ := exists_ofZMod hx
    have hb : ofZMod N b = b.val • ofZMod N 1 := by
      rw [← map_nsmul, nsmul_one, ZMod.natCast_zmod_val]
    conv_lhs => rw [hb, Pi.single_smul, map_nsmul, ← hc]
    rw [← map_nsmul, ← map_nsmul, nsmul_eq_mul, nsmul_eq_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, mul_comm]
  have expand (y : S → QZ) (hy : ∀ χ, N • y χ = 0) : w y = ∑ χ : S, (c χ).val • y χ := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun χ _ ↦ lin χ _ (hy χ)
  set ψ : QZChar G := ∑ χ : S, (c χ).val • (χ : QZChar G) with hψ
  have ψ0 : ψ = 0 := by
    refine Subtype.ext (funext fun g ↦ ?_)
    have hy (χ : S) : N • (χ : QZChar G).val g = 0 :=
      congrFun (congrArg Subtype.val (level χ)) g
    have h := expand (Φ (Additive.ofMul g)) hy
    have h0 : w (Φ (Additive.ofMul g)) = 0 := by
      change u (QuotientAddGroup.mk (Φ (Additive.ofMul g))) = 0
      rw [(QuotientAddGroup.eq_zero_iff _).2 ⟨_, rfl⟩, map_zero]
    rw [h0] at h
    rw [hψ, Submodule.coe_sum, Finset.sum_apply]
    exact h.symm
  have hτN (χ : S) : N • τ χ = 0 := by
    change N • t χ = 0
    rw [← map_nsmul, level, map_zero]
  refine hu ?_
  change w τ = 0
  rw [expand τ hτN]
  have := congrArg t ψ0
  rw [hψ, map_sum, map_zero] at this
  simpa only [map_nsmul] using this

/-- By compactness one point serves all characters. -/
lemma exists_eval_eq (t : QZChar G →+ QZ) : ∃ g : G, ∀ χ : QZChar G, χ.val g = t χ := by
  have h : (⋂ χ : QZChar G, {g : G | χ.val g = t χ}).Nonempty :=
    CompactSpace.iInter_nonempty (fun χ ↦ isClosed_eq (continuous_val χ) continuous_const)
      fun S ↦ by
        obtain ⟨g, hg⟩ := exists_eval_eq_on_finset t S
        exact ⟨g, Set.mem_iInter₂.2 hg⟩
  obtain ⟨g, hg⟩ := h
  exact ⟨g, Set.mem_iInter.1 hg⟩

variable [TotallyDisconnectedSpace G]

instance : NonarchimedeanGroup G where
  is_nonarchimedean U hU := by
    obtain ⟨O, hOU, hO, h1⟩ := mem_nhds_iff.1 hU
    obtain ⟨W, hW, h1W, hWO⟩ := compact_exists_isClopen_in_isOpen hO h1
    obtain ⟨V, hV⟩ := IsTopologicalGroup.exist_openSubgroup_sub_clopen_nhds_of_one hW h1W
    exact ⟨V, fun x hx ↦ hOU (hWO (hV hx))⟩

/-! ### Duality for profinite groups -/

/-- Characters separate a point of the abelianisation from a closed subgroup. -/
lemma mem_of_forall_abelianLift {H : Subgroup (TopologicalAbelianization G)}
    (hH : IsClosed H.carrier) (σ : TopologicalAbelianization G)
    (hσ : ∀ χ : QZChar G, (∀ g ∈ H, abelianLift χ g = 1) → abelianLift χ σ = 1) :
    σ ∈ H := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective σ
  by_contra h
  let π : G →* TopologicalAbelianization G ⧸ H :=
    (mk' H).comp (mk' (_root_.commutator G).topologicalClosure)
  have hπ (g : G) : g ∈ π.ker ↔ (g : TopologicalAbelianization G) ∈ H :=
    QuotientGroup.eq_one_iff _
  have h_closed : IsClosed (π.ker : Set G) := by
    have e : (π.ker : Set G) = (fun g : G ↦ (g : TopologicalAbelianization G)) ⁻¹' H.carrier :=
      Set.ext hπ
    rw [e]
    exact hH.preimage QuotientGroup.continuous_mk
  obtain ⟨χ, hχ, hne⟩ := exists_apply_ne_zero_of_notMem_ker π τ h_closed (mt (hπ τ).1 h)
  refine hne (ofAdd_eq_one.1 (hσ χ fun x hx ↦ ?_))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  exact ofAdd_eq_one.2 (hχ g ((hπ g).2 hx))

@[ext]
lemma abelianization_ext {g g' : TopologicalAbelianization G}
    (h_lift : ∀ χ : QZChar G, abelianLift χ g = abelianLift χ g') :
    g = g' := by
  have h : g / g' ∈ (⊥ : Subgroup (TopologicalAbelianization G)) :=
    mem_of_forall_abelianLift isClosed_singleton _ fun χ _ ↦ by rw [map_div, h_lift, div_self']
  exact div_eq_one.1 (mem_bot.1 h)

/-- A compatible system of values on characters is a point, multiplicatively in a parameter. -/
lemma exists_hom_abelianLift_eq {X : Type*} [Group X] (s : Additive X →+ QZChar G →+ QZ) :
    ∃ f : X →* TopologicalAbelianization G, ∀ (χ : QZChar G) (x : X),
      abelianLift χ (f x) = Multiplicative.ofAdd (s (Additive.ofMul x) χ) := by
  choose g hg using fun x : X ↦ exists_eval_eq (s (.ofMul x))
  have h (χ : QZChar G) (x : X) : abelianLift χ (g x) = .ofAdd (s (.ofMul x) χ) := by
    rw [abelianLift_mk, hg]
  refine ⟨MonoidHom.mk' (fun x ↦ (g x : TopologicalAbelianization G)) fun x y ↦ ?_, h⟩
  refine abelianization_ext fun χ ↦ ?_
  rw [map_mul, h, h, h, ofMul_mul, map_add, AddMonoidHom.add_apply, ofAdd_add]

/-- Continuity into the abelianisation is checked on characters: by compactness finitely many of
them already confine a point to a given neighbourhood of `1`. -/
lemma continuous_iff_forall_isOpen_ker_comp [TopologicalSpace C] [IsTopologicalGroup C]
    {f : C →* TopologicalAbelianization G} :
    Continuous f ↔ ∀ χ : QZChar G, ((abelianLift χ).comp f).ker.IsOpen := by
  refine ⟨fun hf χ ↦ ((continuous_abelianLift χ).comp hf).isOpen_preimage {1}
    (isOpen_discrete _), fun h ↦ continuous_of_continuousAt_one f ?_⟩
  rw [ContinuousAt, map_one, tendsto_nhds]
  intro U hU h1
  have empty : Uᶜ ∩ ⋂ χ : QZChar G, {x | abelianLift χ x = 1} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x ⟨hxU, hx⟩ ↦ hxU ?_
    have : x = 1 := abelianization_ext fun χ ↦ by
      rw [map_one]; exact Set.mem_iInter.1 hx χ
    rwa [this]
  obtain ⟨S, hS⟩ := hU.isClosed_compl.isCompact.elim_finite_subfamily_closed _
    (fun χ ↦ isClosed_eq (continuous_abelianLift χ) continuous_const) empty
  have hW : (⋂ χ ∈ S, (((abelianLift χ).comp f).ker : Set C)) ∈ nhds (1 : C) :=
    (isOpen_biInter_finset fun χ _ ↦ h χ).mem_nhds
      (Set.mem_iInter₂.2 fun χ _ ↦ one_mem _)
  filter_upwards [hW] with c hc
  by_contra hcU
  have : f c ∈ Uᶜ ∩ ⋂ χ ∈ S, {x | abelianLift χ x = 1} :=
    ⟨hcU, Set.mem_iInter₂.2 fun χ hχ ↦ Set.mem_iInter₂.1 hc χ hχ⟩
  rw [hS] at this
  exact this

end QZChar

end New

/-! ## Extension of homomorphisms into a divisible group -/

/-- A character of `A` trivial over `H` is pulled back from a character of `G` trivial on `H`. -/
lemma New.exists_monoidHom_extend {A G C : Type*} [CommGroup A] [CommGroup G] [CommGroup C]
    [d : DivisibleBy (Additive C) ℤ] (f : A →* G) (θ : A →* C) (H : Subgroup G)
    (h_triv : ∀ a : A, f a ∈ H → θ a = 1) :
    ∃ χ : G →* C, H ≤ χ.ker ∧ ∀ a : A, χ (f a) = θ a := by
  let g : A →* G ⧸ H := (QuotientGroup.mk' H).comp f
  obtain ⟨v, hv⟩ := New.QZ.exists_extend g.toAdditive θ.toAdditive
    fun a ha ↦ h_triv a.toMul ((QuotientGroup.eq_one_iff (f a.toMul)).1 ha)
  refine ⟨v.toMultiplicative.comp (QuotientGroup.mk' H), fun x hx ↦ ?_, hv⟩
  change v.toMultiplicative (x : G ⧸ H) = 1
  rw [(QuotientGroup.eq_one_iff x).2 hx, map_one]

end
