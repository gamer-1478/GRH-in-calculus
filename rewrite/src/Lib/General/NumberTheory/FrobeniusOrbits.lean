import Lib.Adelic.Adeles.Basic

/-!
# Frobenius `x ↦ x^q` as a permutation: orbits and fixed points

Model. On a finite field with `Q^f` elements, `z ↦ z^Q` has order `f` (root counting). For `P`
irreducible of degree `d` over a field with `q` elements, the roots form one cycle
`x, x^q, …, x^(q^(d−1))`. At a finite place of a CM field fixed by conjugation, conjugation is an
involution of the residue field moving `√−1`, which forces the size to be `r²` with `r ≡ 3 mod 4`.
-/

/-! ## Integer powers with a sum as exponent -/

/-- A power of `s ≠ 0` whose exponent is a finite sum is the product of the powers. -/
theorem New.DiscreteSeries.zpow_sum_of_ne_zero {ι K : Type*} [Field K] {s : K} (hs : s ≠ 0)
    (t : Finset ι) (f : ι → ℤ) : s ^ ∑ i ∈ t, f i = ∏ i ∈ t, s ^ f i := by
  classical
  refine Finset.induction_on t (by simp) fun a u ha h ↦ ?_
  simp only [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hs, h]

/-! ## The order of Frobenius on a finite field -/

open Polynomial in
/-- On a field with `Q ^ f` elements, `z ↦ z ^ (Q ^ n)` is the identity iff `f ∣ n`: for a
remainder `0 < r < f` the polynomial `X ^ (Q ^ r) − X` has too few roots. -/
lemma New.forall_pow_pow_eq_iff_dvd {F : Type*} [Field F] [Finite F] {Q f n : ℕ} (hQ : 1 < Q)
    (h_card : Nat.card F = Q ^ f) : (∀ z : F, z ^ Q ^ n = z) ↔ f ∣ n := by
  classical
  have := Fintype.ofFinite F
  have h_fix (z : F) : z ^ Q ^ f = z := by
    rw [← h_card, Nat.card_eq_fintype_card, FiniteField.pow_card]
  have h_mult (m : ℕ) (z : F) : z ^ Q ^ (f * m) = z := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h_fix]
  refine ⟨fun h ↦ Nat.dvd_of_mod_eq_zero ?_, fun ⟨m, hm⟩ z ↦ hm ▸ h_mult m z⟩
  by_contra hr
  have hf : 0 < f := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, pow_zero] at h_card
    exact (Finite.one_lt_card (α := F)).ne' h_card
  have h_red (z : F) : z ^ Q ^ (n % f) = z := by
    have h1 := h z
    rwa [← Nat.div_add_mod n f, pow_add, pow_mul, h_mult] at h1
  have h_one : 1 < Q ^ (n % f) := Nat.one_lt_pow hr hQ
  have h_deg : (X ^ (Q ^ (n % f)) - X : F[X]).natDegree = Q ^ (n % f) :=
    FiniteField.X_pow_card_sub_X_natDegree_eq F h_one
  have h_ne : (X ^ (Q ^ (n % f)) - X : F[X]) ≠ 0 := fun h0 ↦ by
    rw [h0, natDegree_zero] at h_deg; omega
  have h_sub : (Finset.univ : Finset F) ⊆ (X ^ (Q ^ (n % f)) - X : F[X]).roots.toFinset :=
    fun z _ ↦ by simp [h_ne, h_red, sub_eq_zero]
  have h_le : Q ^ f ≤ Q ^ (n % f) := by
    rw [← h_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← h_deg]
    exact (Finset.card_le_card h_sub).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' _))
  exact absurd h_le (not_le.2 (Nat.pow_lt_pow_right hQ (Nat.mod_lt n hf)))

/-! ## Residue fields at self-conjugate places of a CM field -/

section InertResidue

open Nat NumberField New HasPrimitiveRoot5040 Ideal selfAdjoint

/-- A finite field with an involution that moves a square root of `-1` has `r ^ 2` elements,
where `r`, the number of fixed points, is `3` modulo `4`: split into real and imaginary parts. -/
lemma New.card_selfAdjoint {k : Type*} [Field k] [StarRing k] [Finite k] {i : k}
    (hi_sq : i * i = -1) (hi_moved : star i ≠ i) :
    Nat.card (selfAdjoint k) ^ 2 = Nat.card k ∧ Nat.card (selfAdjoint k) % 4 = 3 := by
  have h_star : star i = -i := by
    have h : star i * star i = i * i := by rw [← star_mul, hi_sq, star_neg, star_one]
    exact (mul_self_eq_mul_self_iff.1 h).resolve_left hi_moved
  have hi0 : i ≠ 0 := fun h ↦ by simp [h] at hi_sq
  have h2 : (2 : k) ≠ 0 := fun h ↦ hi_moved (by
    rw [h_star]; linear_combination (-i) * h)
  have h_two : star (2 : k) = 2 := by
    rw [← one_add_one_eq_two, star_add, star_one]
  constructor
  · have h_re (z : k) : star ((z + star z) / 2) = (z + star z) / 2 := by
      rw [star_div₀, star_add, star_star, h_two, add_comm]
    have h_im (z : k) : star ((z - star z) / (2 * i)) = (z - star z) / (2 * i) := by
      rw [star_div₀, star_sub, star_star, star_mul', h_two, h_star, mul_neg, div_neg,
        ← neg_div, neg_sub]
    let e : k ≃ selfAdjoint k × selfAdjoint k :=
      { toFun := fun z ↦ (⟨_, h_re z⟩, ⟨_, h_im z⟩)
        invFun := fun xy ↦ (xy.1 : k) + i * xy.2
        left_inv := fun z ↦ by
          change (z + star z) / 2 + i * ((z - star z) / (2 * i)) = z
          field_simp
          ring
        right_inv := by
          rintro ⟨⟨x, hx : star x = x⟩, ⟨y, hy : star y = y⟩⟩
          have h_conj : star (x + i * y) = x - i * y := by
            rw [star_add, star_mul', hx, hy, h_star, neg_mul, ← sub_eq_add_neg]
          refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
          · change (x + i * y + star (x + i * y)) / 2 = x
            rw [h_conj]; field_simp; ring
          · change (x + i * y - star (x + i * y)) / (2 * i) = y
            rw [h_conj]; field_simp; ring }
    rw [sq, ← Nat.card_prod]
    exact (Nat.card_congr e).symm
  · have := Fintype.ofFinite (selfAdjoint k)
    rw [Nat.card_eq_fintype_card]
    by_contra h_mod
    obtain ⟨a, ha⟩ := FiniteField.isSquare_neg_one_iff.2 h_mod
    have ha_star : star (a : k) = a := a.2
    have h_sq : (a : k) * a = i * i := by
      rw [hi_sq]
      exact (congrArg Subtype.val ha).symm
    rcases mul_self_eq_mul_self_iff.1 h_sq with h | h
    · exact hi_moved (by rwa [h] at ha_star)
    · rw [h, star_neg, neg_inj] at ha_star
      exact hi_moved ha_star

section

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {w : FinPlace E}

/-- If `β + β̄ = 1` and `β β̄` is even, no self-conjugate place lies above `2`. -/
lemma New.two_notMem_of_star_eq {β : 𝓞 E} (hβ : β + star β = 1) (h_even : 2 ∣ β * star β)
    (hw : star w = w) : 2 ∉ w.asIdeal := by
  intro h2
  have h_conj (x : 𝓞 E) (hx : x ∈ w.asIdeal) : star x ∈ w.asIdeal :=
    mem_star_place.1 (by rwa [hw])
  have h_one : (1 : 𝓞 E) ∈ w.asIdeal := by
    obtain ⟨c, hc⟩ := h_even
    have h_prod : β * star β ∈ w.asIdeal := hc ▸ w.asIdeal.mul_mem_right c h2
    rw [← hβ]
    rcases w.isPrime.mem_or_mem h_prod with h | h
    · exact add_mem h (h_conj _ h)
    · exact add_mem (by simpa only [star_star] using h_conj _ h) h
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h_one)

/-- The norm of a self-conjugate place is `r²` with `r ≡ 3` modulo `4`. -/
lemma New.exists_sq_eq_q_of_star_eq {i β : 𝓞 E} (hi_sq : i * i = -1) (hi_star : star i = -i)
    (hβ : β + star β = 1) (h_even : 2 ∣ β * star β) (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  let : Field (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
  have h_card : Nat.card (𝓞 E ⧸ w.asIdeal) = w.q := by
    rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
  have : Finite (𝓞 E ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (h_card ▸ w.q_pos.ne')
  have h_stable : ∀ x ∈ w.asIdeal, (Ideal.Quotient.mk w.asIdeal).comp (starRingEnd (𝓞 E)) x = 0 :=
    fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.2 (mem_star_place.1 (by rwa [hw]))
  let τ : 𝓞 E ⧸ w.asIdeal →+* 𝓞 E ⧸ w.asIdeal :=
    Ideal.Quotient.lift w.asIdeal _ h_stable
  have h_invol : Function.Involutive τ := fun z ↦ by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg (Ideal.Quotient.mk w.asIdeal) (star_star x)
  let : StarRing (𝓞 E ⧸ w.asIdeal) := starRingOfInvolution τ h_invol
  have h_sq : Ideal.Quotient.mk w.asIdeal i * Ideal.Quotient.mk w.asIdeal i = -1 := by
    rw [← map_mul, hi_sq, map_neg, map_one]
  have h_skew : star (Ideal.Quotient.mk w.asIdeal i) = -Ideal.Quotient.mk w.asIdeal i := by
    rw [← map_neg, ← hi_star]; rfl
  have h_two : (2 : 𝓞 E ⧸ w.asIdeal) ≠ 0 := fun h ↦
    New.two_notMem_of_star_eq hβ h_even hw
      (Ideal.Quotient.eq_zero_iff_mem.1 (by rwa [map_ofNat]))
  have h_moved : star (Ideal.Quotient.mk w.asIdeal i) ≠ Ideal.Quotient.mk w.asIdeal i := by
    rw [h_skew]
    intro h
    have h0 : Ideal.Quotient.mk w.asIdeal i = 0 :=
      (mul_eq_zero.1 (by linear_combination -h :
        (2 : 𝓞 E ⧸ w.asIdeal) * Ideal.Quotient.mk w.asIdeal i = 0)).resolve_left h_two
    simp [h0] at h_sq
  obtain ⟨h1, h2⟩ := New.card_selfAdjoint h_sq h_moved
  exact ⟨_, h1.trans h_card, h2⟩

end

/-- In a CM field only finitely many places of prime norm are fixed by conjugation: each divides
`y − ȳ`, because its residue field is `ℤ/p`. -/
lemma New.finite_prime_q_star_eq (E : Type*) [Field E] [NumberField E] [IsCMField E] :
    {w : FinPlace E | w.q.Prime ∧ star w = w}.Finite := by
  obtain ⟨y, hy⟩ : ∃ y : 𝓞 E, star y ≠ y := by
    by_contra! h
    refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun x ↦ ?_)
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
    have h_int (z : 𝓞 E) : IsCMField.complexConj E (algebraMap (𝓞 E) E z) = algebraMap (𝓞 E) E z :=
      congrArg (algebraMap (𝓞 E) E) (h z)
    rw [AlgEquiv.one_apply, map_div₀, h_int, h_int]
  have h_fin : {w : FinPlace E | y - star y ∈ w.asIdeal}.Finite := by
    have := Ideal.finite_factors (R := 𝓞 E) (I := span {y - star y})
      (by simpa [sub_eq_zero] using hy.symm)
    simpa only [Ideal.dvd_span_singleton] using this
  refine h_fin.subset fun w ⟨h_prime, hw⟩ ↦ ?_
  have : Fact w.q.Prime := ⟨h_prime⟩
  have h_card : Nat.card (𝓞 E ⧸ w.asIdeal) = w.q := by
    rw [FinPlace.q, absNorm_apply, Submodule.cardQuot_apply]
  have : Nontrivial (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.2 w.isPrime.ne_top
  have : Finite (𝓞 E ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (h_card ▸ h_prime.ne_zero)
  have : Fintype (𝓞 E ⧸ w.asIdeal) := Fintype.ofFinite _
  have : CharP (𝓞 E ⧸ w.asIdeal) w.q :=
    charP_of_card_eq_prime (by rw [← Nat.card_eq_fintype_card]; exact h_card)
  have : NeZero w.q := ⟨h_prime.ne_zero⟩
  have : Finite (𝓞 E ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (h_card ▸ h_prime.ne_zero)
  have h_surj : Function.Surjective (ZMod.castHom (dvd_refl w.q) (𝓞 E ⧸ w.asIdeal)) :=
    ((Nat.bijective_iff_injective_and_card _).2
      ⟨ZMod.castHom_injective _, by rw [Nat.card_zmod, h_card]⟩).2
  obtain ⟨a, ha⟩ := h_surj (Ideal.Quotient.mk w.asIdeal y)
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  have h_mem : y - n ∈ w.asIdeal :=
    Ideal.Quotient.eq.1 (by rw [← ha, map_intCast, map_intCast])
  have h_conj : star (y - n) ∈ w.asIdeal := mem_star_place.1 (by rwa [hw])
  have h := w.asIdeal.sub_mem h_mem h_conj
  rwa [star_sub, star_intCast, sub_sub_sub_cancel_right] at h

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] [HasPrimitiveRoot5040 E]
  {w : FinPlace E}

/-- With a primitive `5040`-th root of unity, a place above `2` is split. -/
lemma New.HasPrimitiveRoot5040.isSplit_of_two_mem (h_two : (2 : 𝓞 E) ∈ w.asIdeal) : w.IsSplit := by
  obtain ⟨ω, h_tr, h_nm⟩ := exists_add_star_eq_one_mul_star_eq_two (E := E)
  intro hw
  exact New.two_notMem_of_star_eq h_tr ⟨1, by rw [h_nm, mul_one]⟩ hw h_two

/-- The norm of a self-conjugate place is `r²` with `r ≡ 3 mod 4`. -/
lemma New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert (hw : star w = w) :
    ∃ r : ℕ, r ^ 2 = w.q ∧ r % 4 = 3 := by
  obtain ⟨i, hi_sq, hi_star⟩ := exists_mul_self_eq_neg_one (E := E)
  obtain ⟨ω, h_tr, h_nm⟩ := exists_add_star_eq_one_mul_star_eq_two (E := E)
  exact New.exists_sq_eq_q_of_star_eq hi_sq hi_star h_tr ⟨1, by rw [h_nm, mul_one]⟩ hw

/-- Places of prime norm are split. -/
lemma New.isSplit_of_q_prime (hq_prime : w.q.Prime) : w.IsSplit := fun hw ↦ by
  obtain ⟨r, hr, -⟩ := New.HasPrimitiveRoot5040.exists_sq_eq_q_of_inert (w := w) hw
  rw [← hr] at hq_prime
  exact Nat.Prime.not_prime_pow le_rfl hq_prime

end InertResidue

/-! ## Frobenius on the roots of polynomials over a finite field -/

namespace New

open Polynomial FiniteField IntermediateField Finset

attribute [local instance low] Fintype.ofFinite

variable {k K : Type*} [Field k] [Finite k] [Field K] [Algebra k K]

@[simp]
lemma pow_pred_eq_one_iff {x : K} {Q : ℕ} (hQ : 2 ≤ Q) : x ^ (Q - 1) = 1 ↔ x ≠ 0 ∧ x ^ Q = x := by
  have h : x ^ Q = x ^ (Q - 1) * x := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_pow (show Q - 1 ≠ 0 by omega)]
  · simp [h, hx]

/-- A unit of a finite field with `q` elements has `(q - 1)`-st power `1`. -/
@[simp]
lemma algebraMap_pow_card_pred_eq_one (a : kˣ) : algebraMap k K a ^ (Nat.card k - 1) = 1 := by
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one _ a.ne_zero,
    map_one]

lemma frobeniusAlgHom_pow_apply {L : Type*} [Field L] [Algebra k L] (n : ℕ) (z : L) :
    (frobeniusAlgHom k L ^ n) z = z ^ Nat.card k ^ n := by
  rw [AlgHom.coe_pow, coe_frobeniusAlgHom, pow_iterate, Nat.card_eq_fintype_card]

/-- `x^(q^n) = x` iff `deg P ∣ n`: Frobenius has order `deg P` on `k(x)`. -/
lemma root_pow_card_pow_eq_self_iff {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {n : ℕ} : x ^ Nat.card k ^ n = x ↔ P.natDegree ∣ n := by
  have h_int : IsIntegral k x := IsAlgebraic.isIntegral ⟨P, hP.ne_zero, hx⟩
  have : FiniteDimensional k k⟮x⟯ := adjoin.finiteDimensional h_int
  have : Finite k⟮x⟯ := Module.finite_of_finite k
  have h_deg : Module.finrank k k⟮x⟯ = P.natDegree := by
    rw [adjoin.finrank h_int, ← minpoly.eq_of_irreducible hP hx, natDegree_mul_leadingCoeff_inv _
      hP.ne_zero]
  have h_card : Nat.card k⟮x⟯ = Nat.card k ^ P.natDegree := by
    rw [Module.natCard_eq_pow_finrank (K := k), h_deg]
  rw [← forall_pow_pow_eq_iff_dvd Finite.one_lt_card h_card]
  constructor
  · intro h z
    have h_id : frobeniusAlgHom k k⟮x⟯ ^ n = AlgHom.id k k⟮x⟯ := by
      refine (adjoin.powerBasis h_int).algHom_ext ?_
      rw [frobeniusAlgHom_pow_apply, AlgHom.id_apply, adjoin.powerBasis_gen]
      exact Subtype.ext (by simpa using h)
    have h1 := DFunLike.congr_fun h_id z
    rwa [frobeniusAlgHom_pow_apply, AlgHom.id_apply] at h1
  · intro h
    simpa using congrArg Subtype.val (h (AdjoinSimple.gen k x))

/-- `x^(q^a) = x^(q^b)` iff `a ≡ b` modulo `deg P`: cancel the injective map `z ↦ z^(q^a)`. -/
lemma root_pow_card_pow_eq_iff_modEq {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {a b : ℕ} : x ^ Nat.card k ^ a = x ^ Nat.card k ^ b ↔ a ≡ b [MOD P.natDegree] := by
  have key (a b : ℕ) (hab : a ≤ b) :
      x ^ Nat.card k ^ a = x ^ Nat.card k ^ b ↔ a ≡ b [MOD P.natDegree] := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    have h_inj : Function.Injective fun z : K ↦ z ^ Nat.card k ^ a := by
      have h := (frobeniusAlgHom k K ^ a).toRingHom.injective
      intro u v huv
      refine h ?_
      change (frobeniusAlgHom k K ^ a) u = (frobeniusAlgHom k K ^ a) v
      rw [frobeniusAlgHom_pow_apply, frobeniusAlgHom_pow_apply]
      exact huv
    have h_split : x ^ Nat.card k ^ (a + t) = (x ^ Nat.card k ^ t) ^ Nat.card k ^ a := by
      rw [← pow_mul, ← pow_add, add_comm a]
    rw [h_split, Nat.modEq_iff_dvd' hab, Nat.add_sub_cancel_left,
      ← root_pow_card_pow_eq_self_iff hP hx]
    exact ⟨fun h ↦ (h_inj h).symm, fun h ↦ by rw [h]⟩
  rcases le_total a b with h | h
  · exact key a b h
  · rw [eq_comm, key b a h]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩

/-- The roots of the irreducible `P`, with multiplicity, are the cycle `x, x^q, …, x^(q^(d-1))`. -/
lemma aroots_eq_frobenius_orbit {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0) :
    P.aroots K = Multiset.map (fun i : ℕ ↦ x ^ Nat.card k ^ i) (Multiset.range P.natDegree) := by
  classical
  set f : ℕ → K := fun i ↦ x ^ Nat.card k ^ i with hf
  have h_inj : Set.InjOn f (range P.natDegree) := fun a ha b hb h ↦
    ((root_pow_card_pow_eq_iff_modEq hP hx).1 h).eq_of_lt_of_lt
      (mem_range.1 ha) (mem_range.1 hb)
  have h_sub : (range P.natDegree).image f ⊆ (P.aroots K).toFinset := fun z hz ↦ by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hz
    have h := aeval_algHom_apply (frobeniusAlgHom k K ^ i) x P
    rw [hx, map_zero, frobeniusAlgHom_pow_apply] at h
    exact Multiset.mem_toFinset.2 (mem_aroots.2 ⟨hP.ne_zero, h⟩)
  have h_roots : (P.aroots K).card ≤ P.natDegree :=
    (card_roots' _).trans natDegree_map_le
  have h_card : ((range P.natDegree).image f).card = P.natDegree := by
    rw [card_image_of_injOn h_inj, card_range]
  have h_eq : (range P.natDegree).image f = (P.aroots K).toFinset :=
    eq_of_subset_of_card_le h_sub
      (by rw [h_card]; exact (Multiset.toFinset_card_le _).trans h_roots)
  have h_nodup : (P.aroots K).Nodup := by
    rw [← Multiset.toFinset_card_eq_card_iff_nodup]
    refine le_antisymm (Multiset.toFinset_card_le _) ?_
    rw [← h_eq, h_card]
    exact h_roots
  rw [← Multiset.dedup_eq_self.2 h_nodup, ← Multiset.toFinset_val, ← h_eq,
    image_val_of_injOn h_inj, Finset.range_val]

/-- The roots of `P ^ j` go `j` times round the cycle. -/
lemma aroots_pow_eq_frobenius_orbit {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {j : ℕ} :
    (P ^ j).aroots K =
        Multiset.map (fun i : ℕ ↦ x ^ Nat.card k ^ i) (Multiset.range (P ^ j).natDegree) ∧
      x ^ Nat.card k ^ (P ^ j).natDegree = x := by
  have h_period (m : ℕ) : x ^ Nat.card k ^ (m * P.natDegree) = x :=
    (root_pow_card_pow_eq_self_iff hP hx).2 (dvd_mul_left _ _)
  rw [natDegree_pow]
  refine ⟨?_, h_period j⟩
  rw [aroots_pow, aroots_eq_frobenius_orbit hP hx]
  induction j with
  | zero => simp
  | succ j ih =>
    have h_shift (i : ℕ) :
        x ^ Nat.card k ^ (j * P.natDegree + i) = x ^ Nat.card k ^ i := by
      rw [pow_add, pow_mul, h_period]
    rw [succ_nsmul, ih, add_one_mul, Multiset.range_add, Multiset.map_add, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun i _ ↦ (h_shift i).symm

/-- Every root of `P` is `x^(q^i)` for some `i < deg P`. -/
lemma exists_pow_card_pow_eq_of_root {P : k[X]} (hP : Irreducible P) {x : K} (hx : aeval x P = 0)
    {y : K} (hy : aeval y P = 0) : ∃ i < P.natDegree, x ^ Nat.card k ^ i = y := by
  have h : y ∈ P.aroots K := mem_aroots.2 ⟨hP.ne_zero, hy⟩
  rw [aroots_eq_frobenius_orbit hP hx] at h
  obtain ⟨i, hi, h_eq⟩ := Multiset.mem_map.1 h
  exact ⟨i, Multiset.mem_range.1 hi, h_eq⟩

end New

/-! ## Sums over `ℤ/N` for `N` prime -/

/-- A sum over `ℤ/N`, `N` prime, is the term at `0` plus the sum over the units. -/
lemma New.sum_eq_add_sum_units {N : ℕ} [Fact N.Prime] {V : Type*} [AddCommMonoid V]
    (f : ZMod N → V) : ∑ c : ZMod N, f c = f 0 + ∑ c : (ZMod N)ˣ, f c.val := by
  classical
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ 0)]
  congr 1
  refine Finset.sum_bij' (fun c hc ↦ Units.mk0 c (Finset.ne_of_mem_erase hc))
    (fun u _ ↦ (u : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
    (fun u _ ↦ Finset.mem_erase.2 ⟨u.ne_zero, Finset.mem_univ _⟩) (fun _ _ ↦ rfl)
    (fun _ _ ↦ Units.ext rfl) (fun _ _ ↦ rfl)
