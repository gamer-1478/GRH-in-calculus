import Lib.ClassField.Places.ProfiniteGalois
import Lib.General.Topology

/-!
# Decomposition and inertia groups; cyclotomic characters at Frobenius and on inertia

Model. `σ ζ = ζ ^ a` with `a ∈ (ZMod N)ˣ`. Two `N`-th roots of unity stay apart modulo a prime not
dividing `N`, so the congruence `σ ζ ≡ ζ ^ q` is an equality and the character at a Frobenius for
`q` is the residue of `q`. The `l`-adic character is the compatible sequence of residues mod `l ^ r`.
-/

noncomputable section

/-!
## Decomposition and inertia groups in a Galois group
-/

section DecompositionInertia

open MulSemiringAction Set

namespace New

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {A : ValuationSubring Ω} {σ : Γ}
  {K : Type*} [Field K] [Algebra K Ω] [TopologicalSpace Γ] [IsProGalois Γ K Ω]

include K

/-- A set of `σ` is closed if every `σ` outside it is separated by its value at one number. -/
private lemma isClosed_of_forall_witness {T : Set Γ}
    (h : ∀ σ ∉ T, ∃ x : Ω, ∀ τ : Γ, τ • x = σ • x → τ ∉ T) : IsClosed T := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun σ hσ ↦ ?_)
  obtain ⟨x, hx⟩ := h σ hσ
  exact ⟨{τ : Γ | τ • x = σ • x}, fun τ hτ ↦ hx τ hτ,
    (isLocallyConstant_smul x).isOpen_fiber _, rfl⟩

/-- The decomposition group is closed. -/
instance isClosed_decompGroup : IsClosed (decompGroup Γ A : Set Γ) := by
  refine isClosed_of_forall_witness (Ω := Ω) (K := K) fun σ hσ ↦ ?_
  obtain ⟨x, hx⟩ := not_forall.mp fun h ↦ hσ (mem_decompGroup_iff.mpr h)
  refine ⟨x, fun τ hτ h_mem ↦ hx ?_⟩
  rw [← hτ]
  exact mem_decompGroup_iff.mp h_mem x

/-- An element of the decomposition group preserves the valuation exactly. It preserves `≤`, and
some power of it fixes `x`; so a strict increase would go round a cycle. -/
lemma decompGroup.val_smul (hσ : σ ∈ decompGroup Γ A) (x : Ω) :
    A.valuation (σ • x) = A.valuation x := by
  have h_mono (s : Γ) (hs : s ∈ decompGroup Γ A) (a b : Ω) (h : A.valuation a ≤ A.valuation b) :
      A.valuation (s • a) ≤ A.valuation (s • b) := by
    obtain ⟨c, hc⟩ := (A.valuation_le_iff a b).mp h
    refine (A.valuation_le_iff _ _).mpr
      ⟨⟨s • (c : Ω), (mem_decompGroup_iff.mp hs c).mpr c.2⟩, ?_⟩
    show s • (c : Ω) * s • b = s • a
    rw [← smul_mul', hc]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, σ ^ (m + 1) • x = x := by
    have : Finite (Γ ⧸ MulAction.stabilizer Γ x) :=
      Subgroup.quotient_finite_of_isOpen _ (IsProGalois.isOpen_stabilizer (K := K) x)
    obtain ⟨n, hn, -, h_mem⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (H := MulAction.stabilizer Γ x) Subgroup.index_ne_zero_of_finite σ
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact ⟨m, h_mem⟩
  have h_pow (k : ℕ) : σ ^ k ∈ decompGroup Γ A := pow_mem hσ k
  rcases le_total (A.valuation x) (A.valuation (σ • x)) with h | h
  · have h_chain (k : ℕ) : A.valuation (σ • x) ≤ A.valuation (σ ^ (k + 1) • x) := by
      induction k with
      | zero => rw [zero_add, pow_one]
      | succ k ih =>
        refine ih.trans ?_
        rw [pow_succ σ (k + 1), mul_smul]
        exact h_mono _ (h_pow _) _ _ h
    exact le_antisymm ((h_chain m).trans_eq (by rw [hm])) h
  · have h_chain (k : ℕ) : A.valuation (σ ^ (k + 1) • x) ≤ A.valuation (σ • x) := by
      induction k with
      | zero => rw [zero_add, pow_one]
      | succ k ih =>
        refine le_trans ?_ ih
        rw [pow_succ σ (k + 1), mul_smul]
        exact h_mono _ (h_pow _) _ _ h
    have h_back := h_chain m
    rw [hm] at h_back
    exact le_antisymm h h_back

/-- The inertia group is closed. -/
instance isClosed_inertiaGroup : IsClosed (inertiaGroup Γ A : Set Γ) := by
  refine isClosed_of_forall_witness (Ω := Ω) (K := K) fun σ hσ ↦ ?_
  by_cases hD : σ ∈ decompGroup Γ A
  · obtain ⟨x, hx⟩ := not_forall.mp fun h ↦ hσ ⟨hD, h⟩
    refine ⟨x, fun τ hτ h_mem ↦ hx fun h_int ↦ ?_⟩
    rw [← hτ]
    exact h_mem.2 x h_int
  · obtain ⟨x, hx⟩ := not_forall.mp fun h ↦ hD (mem_decompGroup_iff.mpr h)
    refine ⟨x, fun τ hτ h_mem ↦ hx ?_⟩
    rw [← hτ]
    exact mem_decompGroup_iff.mp h_mem.1 x

end New

end DecompositionInertia

/-!
## Cyclotomic characters
-/

namespace New

open Function NeZero ZMod HasEnoughRootsOfUnity PadicInt Units rootsOfUnity

variable {Γ Ω : Type*} [Group Γ] [Field Ω] [MulSemiringAction Γ Ω]
  {N q : ℕ} {σ g : Γ} {A : ValuationSubring Ω} (h_frob : IsFrob A q σ) (hN : A N = 1) {ζ : Ω}

section

/-! ### Roots of unity modulo a prime -/

/-- `N`-th roots of unity closer than `N` are equal: if `z = x / y ≠ 1` then
`∑_{i<N} z ^ i = 0`, but each `z ^ i` is closer to `1` than `N`, so the sum has the size of `N`. -/
lemma eq_of_pow_eq_one_of_val_sub_lt {x y : Ω} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h_val_lt : A.valuation (x - y) < A.valuation N) : x = y := by
  have hN_ne : N ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, map_zero] at h_val_lt
    exact not_lt_zero' h_val_lt
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hN_ne] at hy
    exact zero_ne_one hy
  have hvy : A.valuation y = 1 :=
    (pow_eq_one_iff hN_ne).mp (by rw [← map_pow, hy, map_one])
  set z : Ω := x * y⁻¹ with hz
  have hzN : z ^ N = 1 := by rw [hz, mul_pow, inv_pow, hx, hy, inv_one, mul_one]
  have hvz : A.valuation z = 1 := (pow_eq_one_iff hN_ne).mp (by rw [← map_pow, hzN, map_one])
  have h_near : A.valuation (z - 1) < A.valuation N := by
    have h_eq : z - 1 = (x - y) * y⁻¹ := by rw [hz, sub_mul, mul_inv_cancel₀ hy0]
    rwa [h_eq, map_mul, map_inv₀, hvy, inv_one, mul_one]
  have hz1 : z = 1 := by
    by_contra h_ne
    have h_sum : ∑ i ∈ Finset.range N, z ^ i = 0 := by
      have h := geom_sum_mul z N
      rw [hzN, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr h_ne)
    have h_term (i : ℕ) : A.valuation (z ^ i - 1) ≤ A.valuation (z - 1) := by
      rw [← geom_sum_mul z i, map_mul]
      exact mul_le_of_le_one_left zero_le'
        (A.valuation.map_sum_le fun j _ ↦ by rw [map_pow, hvz, one_pow])
    have h_small : A.valuation (∑ i ∈ Finset.range N, (z ^ i - 1)) < A.valuation N :=
      A.valuation.map_sum_lt (ne_zero_of_lt h_near) fun i _ ↦ (h_term i).trans_lt h_near
    rw [Finset.sum_sub_distrib, h_sum, Finset.sum_const, Finset.card_range, nsmul_one, zero_sub,
      Valuation.map_neg] at h_small
    exact lt_irrefl _ h_small
  rw [hz, ← div_eq_mul_inv, div_eq_one_iff_eq hy0] at hz1
  exact hz1

/-- For `N` a unit at the prime, congruent `N`-th roots of unity are equal. -/
lemma eq_of_val_sub_lt_one (hN : A N = 1) {x y : Ω} (hx : x ^ N = 1) (hy : y ^ N = 1)
    (h_lt : A (x - y) < 1) : x = y :=
  eq_of_pow_eq_one_of_val_sub_lt hx hy (h_lt.trans_eq hN.symm)

end

variable [IsAlgClosed Ω] [CharZero Ω] [NeZero N] {a M : ℕ} [NeZero M]

/-! ### The character modulo `N` -/

lemma smul_eq_pow_cyclotomicCharMod (g : Γ) (hζ : ζ ^ N = 1) :
    g • ζ = ζ ^ (cyclotomicCharMod Ω N g : ZMod N).val :=
  modularCyclotomicCharacter.spec Ω _ (MulSemiringAction.toRingAut Γ Ω g) (mkOfPowEq ζ hζ).property

lemma cyclotomicCharMod_eq_of_isPrimitiveRoot (hζ : IsPrimitiveRoot ζ N) (hg : g • ζ = ζ ^ a) :
    (cyclotomicCharMod Ω N g).val = a := by
  have h := (smul_eq_pow_cyclotomicCharMod (N := N) g hζ.pow_eq_one).symm.trans hg
  rw [pow_eq_pow_mod a hζ.pow_eq_one] at h
  have h_exp := hζ.pow_inj (ZMod.val_lt _) (Nat.mod_lt a (Nat.pos_of_ne_zero (NeZero.ne N))) h
  rw [← ZMod.natCast_zmod_val (cyclotomicCharMod Ω N g : ZMod N), h_exp, ZMod.natCast_mod]

/-- The value at `g` is `a` iff `g ζ = ζ ^ a` for every `N`-th root of unity. -/
lemma cyclotomicCharMod_eq_iff :
    (cyclotomicCharMod Ω N g).val = a ↔ ∀ ζ : Ω, ζ ^ N = 1 → g • ζ = ζ ^ a := by
  constructor
  · intro h ζ hζ
    rw [smul_eq_pow_cyclotomicCharMod g hζ, h, ZMod.val_natCast, ← pow_eq_pow_mod a hζ]
  · intro h
    obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := prim
    exact cyclotomicCharMod_eq_of_isPrimitiveRoot hζ (h ζ hζ.pow_eq_one)

lemma cyclotomicCharMod_eq_of_dvd (h_dvd : M ∣ N) (h_val : (cyclotomicCharMod Ω N g).val = a) :
    (cyclotomicCharMod Ω M g).val = a := by
  refine cyclotomicCharMod_eq_iff.mpr fun ζ hζ ↦ cyclotomicCharMod_eq_iff.mp h_val ζ ?_
  obtain ⟨c, hc⟩ := h_dvd
  rw [hc, pow_mul, hζ, one_pow]

lemma cyclotomicCharMod_eq_one_of_dvd (h_dvd : M ∣ N) (h_one : cyclotomicCharMod Ω N g = 1) :
    cyclotomicCharMod Ω M g = 1 := by
  have hN1 : (cyclotomicCharMod Ω N g).val = ((1 : ℕ) : ZMod N) := by
    rw [h_one, Units.val_one, Nat.cast_one]
  have hM := cyclotomicCharMod_eq_of_dvd h_dvd hN1
  rw [Nat.cast_one] at hM
  exact Units.ext hM

/-- The same criterion on the `N`-torsion of `Ωˣ`, written additively. -/
lemma cyclotomicCharMod_eq_iff_unitsRep :
    (cyclotomicCharMod Ω N g).val = a ↔ ∀ ⦃u : DiscreteUnits Ω⦄,
      N • u = 0 → unitsRep g u = a • u := by
  rw [cyclotomicCharMod_eq_iff]
  constructor
  · intro h u hu
    have h_root : (u.toMul : Ω) ^ N = 1 := by
      have h_unit : u.toMul ^ N = 1 := hu
      rw [← Units.val_pow_eq_pow_val, h_unit, Units.val_one]
    exact Units.ext (h _ h_root)
  · intro h ζ hζ
    have h_tor : N • Additive.ofMul ((rootsOfUnity.mkOfPowEq ζ hζ : rootsOfUnity N Ω) : Ωˣ) = 0 :=
      (rootsOfUnity.mkOfPowEq ζ hζ).property
    exact congrArg (fun v : DiscreteUnits Ω ↦ ((v.toMul : Ωˣ) : Ω)) (h h_tor)

lemma cyclotomicCharMod_eq_one_iff :
    cyclotomicCharMod Ω N g = 1 ↔ ∀ y : DiscreteUnits Ω, N • y = 0 → unitsRep g y = y := by
  have h := cyclotomicCharMod_eq_iff_unitsRep (Ω := Ω) (N := N) (g := g) (a := 1)
  simp only [Nat.cast_one, one_smul, Units.val_eq_one] at h
  exact h

section

include h_frob hN

/-- The character modulo `N` takes the value `q` at a Frobenius for `q`, if `N` is a unit. -/
lemma IsFrob.cyclotomicCharMod_eq : (cyclotomicCharMod Ω N σ).val = q := by
  refine cyclotomicCharMod_eq_iff.mpr fun ζ hζ ↦ ?_
  have hvζ : A.valuation ζ = 1 :=
    (pow_eq_one_iff (NeZero.ne N)).mp (by rw [← map_pow, hζ, map_one])
  refine eq_of_val_sub_lt_one (N := N) hN ?_ ?_ (h_frob.valuation_sub_pow_lt_one hvζ.le)
  · rw [← smul_pow', hζ, smul_one]
  · rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

lemma IsFrob.mem_ker_cyclotomicCharMod_iff :
    σ ∈ (New.cyclotomicCharMod Ω N).ker ↔ q ≡ 1 [MOD N] := by
  rw [MonoidHom.mem_ker, ← Units.val_eq_one, h_frob.cyclotomicCharMod_eq hN,
    ← ZMod.natCast_eq_natCast_iff, Nat.cast_one]

end

lemma cyclotomicCharMod_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hN : A N = 1) :
    cyclotomicCharMod Ω N σ = 1 :=
  (IsFrob.mem_ker_cyclotomicCharMod_iff (q := 1) hσ hN).mpr (Nat.ModEq.refl 1)

lemma zmod_eq_natCast_val {g : ZMod N} : g = g.val := (ZMod.natCast_zmod_val g).symm

/-- An additive map out of `ZMod N` into `Ωˣ` is equivariant for the action through the
character. -/
lemma map_cyclotomicCharMod_mul (μ : ZMod N →+ DiscreteUnits Ω) (g : Γ) (a : ZMod N) :
    μ ((cyclotomicCharMod Ω N g).val * a) = unitsRep g (μ a) := by
  set c : ZMod N := (cyclotomicCharMod Ω N g).val with hc
  have h_tor : N • μ a = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have h_val : (cyclotomicCharMod Ω N g).val = (c.val : ZMod N) := zmod_eq_natCast_val
  rw [cyclotomicCharMod_eq_iff_unitsRep.mp h_val h_tor, ← map_nsmul, nsmul_eq_mul,
    ZMod.natCast_zmod_val]

variable {l : ℕ} [Fact (Nat.Prime l)] {K : Type*} [Field K] [Algebra K Ω]

/-! ### The `l`-adic character -/

lemma cyclotomicCharMod_prime_pow_eq (r : ℕ) :
    cyclotomicCharMod (Γ := Γ) Ω (l ^ r) =
      (map (toZModPow r).toMonoidHom).comp (cyclotomicChar Ω l) :=
  MonoidHom.ext fun _ ↦ Units.ext (cyclotomicCharacter.toZModPow ..).symm

lemma pow_dvd_cyclotomicChar_sub_iff (r : ℕ) :
    l.cast ^ r ∣ (cyclotomicChar Ω l σ).val - q ↔ (cyclotomicCharMod Ω (l ^ r) σ).val = q := by
  have h_res : (cyclotomicCharMod Ω (l ^ r) σ).val =
      toZModPow r (cyclotomicChar Ω l σ).val := by
    rw [cyclotomicCharMod_prime_pow_eq]
    rfl
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
    sub_eq_zero, h_res]

/-- On a module killed by `l ^ r` the `l`-adic character acts through its residue. -/
lemma map_cyclotomicChar_smul {A B : Type*} [AddCommGroup A] [Module ℤ_[l] A] [AddCommGroup B]
    (f : A →+ B) (r : ℕ) (h_kill : ∀ x : A, l ^ r • f x = 0) (x : A) :
    f ((cyclotomicChar Ω l σ).val • x) =
      (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val • f x := by
  set n : ℕ := (cyclotomicCharMod Ω (l ^ r) σ : ZMod (l ^ r)).val with hn
  obtain ⟨c, hc⟩ : (l : ℤ_[l]) ^ r ∣ (cyclotomicChar Ω l σ).val - (n : ℤ_[l]) :=
    (pow_dvd_cyclotomicChar_sub_iff r).mpr zmod_eq_natCast_val
  have h_dec : (cyclotomicChar Ω l σ).val = (n : ℤ_[l]) + ((l ^ r : ℕ) : ℤ_[l]) * c := by
    rw [Nat.cast_pow, ← hc]
    ring
  rw [h_dec, add_smul, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_add,
    map_nsmul, map_nsmul, h_kill, add_zero]

variable (l)

/-- The `l`-adic cyclotomic character at a Frobenius for `q` is `q`, if `l` is a unit: all its
residues are those of `q`. -/
lemma IsFrob.cyclotomicChar_eq (h_frob : IsFrob A q σ) (hl : A l = 1) :
    (cyclotomicChar Ω l σ).val = q := by
  refine ext_of_toZModPow.mp fun r ↦ ?_
  have h_unit : A ((l ^ r : ℕ) : Ω) = 1 := by
    change A.valuation ((l ^ r : ℕ) : Ω) = 1
    rw [Nat.cast_pow, map_pow, show A.valuation (l : Ω) = 1 from hl, one_pow]
  have h := h_frob.cyclotomicCharMod_eq (N := l ^ r) h_unit
  rw [cyclotomicCharMod_prime_pow_eq] at h
  rw [map_natCast]
  exact h

lemma cyclotomicChar_eq_one_of_mem_inertiaGroup (hσ : σ ∈ inertiaGroup Γ A) (hl : A l = 1) :
    cyclotomicChar Ω l σ = 1 := by
  refine Units.ext ?_
  rw [IsFrob.cyclotomicChar_eq (q := 1) l hσ hl, Nat.cast_one, Units.val_one]

variable {Γ' Ω' : Type*} [Group Γ'] [Field Ω'] [MulSemiringAction Γ' Ω'] [IsAlgClosed Ω']
  [CharZero Ω'] {j : Ω →+* Ω'} {g' : Γ'}

/-- The characters agree for intertwined actions: test on one primitive root. -/
lemma cyclotomicCharMod_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicCharMod Ω N g = cyclotomicCharMod Ω' N g' := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := prim
  have hζ' : IsPrimitiveRoot (j ζ) N := hζ.map_of_injective j.injective
  have h_act : g' • j ζ = j ζ ^ (cyclotomicCharMod Ω N g : ZMod N).val := by
    rw [← h_comm, smul_eq_pow_cyclotomicCharMod (N := N) g hζ.pow_eq_one, map_pow]
  have h := cyclotomicCharMod_eq_of_isPrimitiveRoot hζ' h_act
  exact Units.ext (zmod_eq_natCast_val.trans h.symm)

lemma cyclotomicChar_eq_of_equivariant (h_comm : ∀ x : Ω, j (g • x) = g' • j x) :
    cyclotomicChar Ω l g = cyclotomicChar Ω' l g' := by
  refine Units.ext (ext_of_toZModPow.mp fun r ↦ ?_)
  have h := cyclotomicCharMod_eq_of_equivariant (N := l ^ r) h_comm
  rw [cyclotomicCharMod_prime_pow_eq, cyclotomicCharMod_prime_pow_eq] at h
  exact congrArg Units.val h

variable [TopologicalSpace Γ] [G : IsProGalois Γ K Ω]

include G in
omit [IsAlgClosed Ω] [CharZero Ω] in
lemma continuous_cyclotomicChar : Continuous (cyclotomicChar (Γ := Γ) Ω l) :=
  (cyclotomicCharacter.continuous l K Ω).comp
    (continuous_of_equivariant_emb (φ := MulSemiringAction.toAlgAut Γ K Ω) (RingHom.id Ω)
      fun _ _ ↦ rfl)

open IntermediateField Subgroup MonoidHom IsCyclotomicExtension Polynomial

/-- The kernel of the character modulo `N` is open: it contains the stabiliser of one primitive
root. -/
instance isOpen_ker_cyclotomicCharMod : Fact (cyclotomicCharMod (Γ := Γ) Ω N).ker.IsOpen := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Ω, IsPrimitiveRoot ζ N := prim
  refine ⟨Subgroup.isOpen_mono (H₁ := MulAction.stabilizer Γ ζ) (fun g hg ↦ ?_)
    (G.isOpen_stabilizer ζ)⟩
  have h_fix : g • ζ = ζ ^ 1 := by rw [pow_one]; exact hg
  have h := cyclotomicCharMod_eq_of_isPrimitiveRoot (N := N) hζ h_fix
  rw [Nat.cast_one] at h
  exact MonoidHom.mem_ker.mpr (Units.ext h)

variable (Ω N)

/-! ### Roots of unity and the cyclotomic field -/

/-- `a ↦ ζ ^ a` for a chosen primitive `N`-th root of unity: injective, onto the `N`-torsion. -/
def rootPowHom :
    {f : ZMod N →+ DiscreteUnits Ω //
      Injective f ∧ ∀ y : DiscreteUnits Ω, y ∈ f.range ↔ N • y = 0} :=
  have hζ₀ : IsPrimitiveRoot (prim (M := Ω) (n := N)).choose N :=
    (prim (M := Ω) (n := N)).choose_spec
  let ζ : Ωˣ := (hζ₀.isUnit (NeZero.ne N)).unit
  have hζ : IsPrimitiveRoot ζ N := hζ₀.isUnit_unit (NeZero.ne N)
  have h_per : zmultiplesHom (DiscreteUnits Ω) (Additive.ofMul ζ) N = 0 := by
    rw [zmultiplesHom_apply, natCast_zsmul]
    exact congrArg Additive.ofMul hζ.pow_eq_one
  let f : ZMod N →+ DiscreteUnits Ω :=
    ZMod.lift N ⟨zmultiplesHom (DiscreteUnits Ω) (Additive.ofMul ζ), h_per⟩
  have h_nat (k : ℕ) : f k = Additive.ofMul (ζ ^ k) := by
    have h := ZMod.lift_coe N
      ⟨zmultiplesHom (DiscreteUnits Ω) (Additive.ofMul ζ), h_per⟩ (k : ℤ)
    rw [Int.cast_natCast, zmultiplesHom_apply, natCast_zsmul] at h
    exact h
  have h_val (a : ZMod N) : f a = Additive.ofMul (ζ ^ a.val) := by
    rw [← h_nat, ZMod.natCast_zmod_val]
  ⟨f, fun a b h ↦ by
      rw [h_val, h_val] at h
      exact ZMod.val_injective N
        (hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) (Additive.ofMul.injective h)),
    fun y ↦ by
      constructor
      · rintro ⟨a, rfl⟩
        rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
      · intro hy
        have h_unit : y.toMul ^ N = 1 := hy
        have h_root : (y.toMul : Ω) ^ N = 1 := by
          rw [← Units.val_pow_eq_pow_val, h_unit, Units.val_one]
        obtain ⟨i, -, hi⟩ := hζ₀.eq_pow_of_pow_eq_one h_root
        refine ⟨(i : ZMod N), ?_⟩
        rw [h_nat]
        refine congrArg Additive.ofMul (Units.ext ?_)
        rw [Units.val_pow_eq_pow_val]
        exact hi⟩

lemma isPrimitiveRoot_rootPowHom_one : IsPrimitiveRoot ((rootPowHom Ω N).val 1).toMul N := by
  refine IsPrimitiveRoot.iff_orderOf.mpr ?_
  rw [← addOrderOf_ofMul_eq_orderOf, ofMul_toMul,
    addOrderOf_injective _ (rootPowHom Ω N).property.1, ZMod.addOrderOf_one]

/-- The absolute Galois group of `ℚ(ζ_N)`. -/
abbrev cycloGalGroup : Subgroup Gal(New.Ω/ℚ) := (cyclotomicCharMod New.Ω N).ker

/-- The field `ℚ(ζ_N)`. -/
abbrev cycloField : IntermediateField ℚ New.Ω := fixedFieldOf (cycloGalGroup N)

/-- It is generated by one primitive root `ζ`: `σ` has trivial character iff `σ ζ = ζ`. -/
instance : IsCyclotomicExtension {N} ℚ (cycloField N) := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : New.Ω, IsPrimitiveRoot ζ N := prim
  have h_group : cycloGalGroup N =
      _root_.fixingSubgroup Gal(New.Ω/ℚ) (ℚ⟮ζ⟯ : Set New.Ω) := by
    ext g
    rw [_root_.mem_fixingSubgroup_iff]
    constructor
    · intro hg x hx
      have h_one : (cyclotomicCharMod New.Ω N g).val = ((1 : ℕ) : ZMod N) := by
        rw [MonoidHom.mem_ker.mp hg, Units.val_one, Nat.cast_one]
      have hgζ : g ζ = ζ := by
        have h := cyclotomicCharMod_eq_iff.mp h_one ζ hζ.pow_eq_one
        rwa [pow_one] at h
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff ℚ x).mp hx
      change g (aeval ζ r / aeval ζ s) = _
      rw [map_div₀, ← aeval_algHom_apply, ← aeval_algHom_apply, hgζ]
    · intro hg
      have hgζ : g • ζ = ζ ^ 1 := by
        rw [pow_one]
        exact hg ζ (mem_adjoin_simple_self ℚ ζ)
      have h := cyclotomicCharMod_eq_of_isPrimitiveRoot (N := N) hζ hgζ
      rw [Nat.cast_one] at h
      exact MonoidHom.mem_ker.mpr (Units.ext h)
  rw [cycloField, h_group, fixedFieldOf_fixingSubgroup]
  exact hζ.intermediateField_adjoin_isCyclotomicExtension ℚ

/-- Over `ℚ` the character modulo `N` is onto: `ζ` and `ζ ^ a` are roots of the same irreducible
cyclotomic polynomial, so some automorphism carries one to the other. -/
lemma cyclotomicCharMod_surjective :
    Surjective (cyclotomicCharMod (Γ := Gal(New.Ω/ℚ)) New.Ω N) := by
  intro a
  obtain ⟨ζ, hζ⟩ : ∃ ζ : New.Ω, IsPrimitiveRoot ζ N := prim
  have hζa : IsPrimitiveRoot (ζ ^ (a : ZMod N).val) N :=
    hζ.pow_of_coprime _ (ZMod.val_coe_unit_coprime a)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨g, hg⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) New.Ω).mp
    ((cyclotomic_eq_minpoly_rat hζa hN_pos).symm.trans (cyclotomic_eq_minpoly_rat hζ hN_pos))
  refine ⟨g, Units.ext ?_⟩
  have h := cyclotomicCharMod_eq_of_isPrimitiveRoot (N := N) (g := g) hζ hg
  exact h.trans zmod_eq_natCast_val.symm

end New

end
