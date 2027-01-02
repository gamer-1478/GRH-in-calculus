import Lib.Base

/-!
# `π`-adic numbers as digit sequences

Model: an element of a completion is a sequence of representatives `d n` with `d n - d m ∈ I ^ m`
for `m ≤ n`; two are equal when all residues agree. Limits are built digit by digit, with an
explicit error `I ^ n` at step `n`. The disc of `ℂ_p` is the set `‖x‖ ≤ 1`.
-/

noncomputable section

namespace New

open Ideal Padic

/-- A fixed prime. -/
class ThePrime (p : outParam ℕ) : Prop extends Fact p.Prime

/-- A normed field containing `ℚ_p`. -/
class PadicField (F : Type*) (p : outParam ℕ) [Fact p.Prime] [NormedField F] extends
  NormedAlgebra ℚ_[p] F

/-- An identification of `ℂ` with `ℚ̄_ℓ`. -/
class PadicIso (ℓ : outParam ℕ) [Fact ℓ.Prime] where
  ιℓ : ℂ ≃+* PadicAlgCl ℓ

export PadicIso (ιℓ)

/-- An embedding of `ℂ` into `ℂ_p`. -/
class PadicPlace (p : outParam ℕ) [Fact p.Prime] where
  ιₚ : ℂ →+* ℂ_[p]

export PadicPlace (ιₚ)

variable {R : Type*} (N : Type*) [CommRing R] [AddCommGroup N] [Module R N] {π x y : R}
  {p n : ℕ} [Fact p.Prime] {F : Type*} [NormedField F] [PadicField F p] {S : Type*} [CommRing S]

noncomputable instance : PadicField ℂ_[p] p where

noncomputable instance : PadicField (PadicAlgCl p) p where

/-! ### Absolute values -/

lemma norm_p_eq_inv : ‖(p : F)‖ = (↑p)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', Padic.norm_p]

lemma norm_p_lt_one : ‖(p : F)‖ < 1 :=
  norm_p_eq_inv (p := p) (F := F) ▸
    inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- The closed unit disc of `ℂ_p`; it is a ring because the absolute value is ultrametric. -/
noncomputable def valRingCp (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  mul_mem' {a b} ha hb := by
    show ‖a * b‖ ≤ 1
    rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
  neg_mem' {a} ha := by show ‖-a‖ ≤ 1; rwa [norm_neg]

@[simp]
lemma mem_valRingCp {x : ℂ_[p]} : x ∈ valRingCp p ↔ ‖x‖ ≤ 1 := Iff.rfl

@[simp]
lemma valRingCp.algebraMap_apply (x : valRingCp p) : algebraMap (valRingCp p) ℂ_[p] x = x := rfl

/-- Divisibility in the disc is comparison of absolute values: the quotient is in the disc. -/
lemma valRingCp.dvd_iff_norm_le (x y : valRingCp p) : x ∣ y ↔ ‖(y : ℂ_[p])‖ ≤ ‖(x : ℂ_[p])‖ := by
  constructor
  · rintro ⟨c, rfl⟩
    rw [Subring.coe_mul, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) c.2
  · intro h
    by_cases hx : (x : ℂ_[p]) = 0
    · rw [hx, norm_zero, norm_le_zero_iff] at h
      exact ⟨0, Subtype.ext (by simp [h])⟩
    refine ⟨⟨(y : ℂ_[p]) / x, ?_⟩, Subtype.ext (mul_div_cancel₀ _ hx).symm⟩
    rw [mem_valRingCp, norm_div]
    exact div_le_one_of_le₀ h (norm_nonneg _)

lemma valRingCp.isClosed : IsClosed (valRingCp p : Set ℂ_[p]) :=
  isClosed_le continuous_norm continuous_const

/-- Of two numbers in the disc, the larger divides the smaller. -/
instance : ValuationRing (valRingCp p) where
  cond' a b := by
    rcases le_total ‖(b : ℂ_[p])‖ ‖(a : ℂ_[p])‖ with h | h
    · obtain ⟨c, hc⟩ := (valRingCp.dvd_iff_norm_le a b).2 h
      exact ⟨c, Or.inl hc.symm⟩
    · obtain ⟨c, hc⟩ := (valRingCp.dvd_iff_norm_le b a).2 h
      exact ⟨c, Or.inr hc.symm⟩

/-- Every `x ∈ ℂ_p` times a high power of `p` lies in the disc. -/
instance : IsFractionRing (valRingCp p) ℂ_[p] := by
  have key : ∀ z : ℂ_[p], ∃ a b : valRingCp p, (b : ℂ_[p]) ≠ 0 ∧ z * (b : ℂ_[p]) = a := by
    intro z
    have hp : (p : ℂ_[p]) ≠ 0 := by
      exact_mod_cast (Fact.out : p.Prime).ne_zero
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (by positivity : (0 : ℝ) < ‖z‖ + 1))
      (norm_p_lt_one (p := p) (F := ℂ_[p]))
    have hb : ‖(p : ℂ_[p]) ^ k‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_p_lt_one (p := p)).le
    have ha : ‖z * (p : ℂ_[p]) ^ k‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      calc ‖z‖ * ‖(p : ℂ_[p])‖ ^ k ≤ (‖z‖ + 1) * (‖z‖ + 1)⁻¹ :=
            mul_le_mul (by linarith) hk.le (by positivity) (by positivity)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    exact ⟨⟨_, ha⟩, ⟨_, hb⟩, pow_ne_zero _ hp, rfl⟩
  refine
    { map_units := fun b ↦ isUnit_iff_ne_zero.2 fun h ↦
        nonZeroDivisors.coe_ne_zero b (Subtype.ext h)
      surj := fun z ↦ ?_
      exists_of_eq := fun {a b} h ↦ ⟨1, by rw [Subtype.ext h]⟩ }
  obtain ⟨a, b, hb, h⟩ := key z
  exact ⟨⟨a, ⟨b, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hb (by rw [h0]; rfl)⟩⟩, h⟩

instance : IsLocalRing (valRingCp p) := ValuationRing.isLocalRing (valRingCp p)

/-- A root of a monic polynomial with coefficients in the disc is in the disc: otherwise the
leading term is strictly the largest one. -/
instance : IsIntegrallyClosed (valRingCp p) := by
  refine (isIntegrallyClosed_iff ℂ_[p]).2 fun {x} ⟨P, hP, hx⟩ ↦ ⟨⟨x, ?_⟩, rfl⟩
  by_contra h
  have h1 : 1 < ‖x‖ := lt_of_not_ge h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP.coeff_natDegree, map_one,
    one_mul] at hx
  have hd : 0 < P.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hx
  have hlow : ‖∑ i ∈ Finset.range P.natDegree, algebraMap (valRingCp p) ℂ_[p] (P.coeff i) * x ^ i‖
      ≤ ‖x‖ ^ (P.natDegree - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [norm_mul, norm_pow, valRingCp.algebraMap_apply]
    exact (mul_le_of_le_one_left (by positivity) (P.coeff i).2).trans
      (pow_le_pow_right₀ h1.le (by omega))
  rw [eq_neg_of_add_eq_zero_left hx, norm_neg, norm_pow] at hlow
  exact absurd hlow (not_le.2 (pow_lt_pow_right₀ h1 (by omega)))

instance : Module.Flat (valRingCp p) ℂ_[p] :=
  IsLocalization.flat ℂ_[p] (nonZeroDivisors (valRingCp p))

/-- Bezout: from `n a + p b = 1` with `‖p b‖ < 1` one gets `‖n a‖ = 1`. -/
lemma _root_.Nat.Coprime.norm_natCast_eq_one (h_coprime : p.Coprime n) (F : Type*)
    [NormedField F] [PadicField F p] : ‖(n : F)‖ = 1 := by
  have hz : ∀ z : ℤ, ‖(z : ℚ_[p])‖ ≤ 1 := fun z ↦ Padic.norm_int_le_one z
  have hn : ‖(n : ℚ_[p])‖ ≤ 1 := by simpa using hz n
  have hb : (1 : ℤ) = p * p.gcdA n + n * p.gcdB n := by
    have := Nat.gcd_eq_gcd_ab p n
    rwa [h_coprime.gcd_eq_one, Nat.cast_one] at this
  have h1 : (1 : ℚ_[p]) = p * (p.gcdA n : ℚ_[p]) + n * (p.gcdB n : ℚ_[p]) := by
    exact_mod_cast hb
  have hsmall : ‖(p : ℚ_[p]) * (p.gcdA n : ℚ_[p])‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz _)).trans_lt (Padic.norm_p_lt_one (p := p))
  have key : ‖(n : ℚ_[p])‖ = 1 := by
    refine le_antisymm hn (le_of_not_gt fun hlt ↦ ?_)
    have : ‖(1 : ℚ_[p])‖ < 1 := by
      rw [h1]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hsmall ?_)
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hz _)).trans_lt hlt
    simp at this
  rw [← map_natCast (algebraMap ℚ_[p] F), norm_algebraMap', key]

/-! ### Powers of `π` -/

/-- Raise the exponent `m` of `π` dividing `x` one step at a time up to `n`. -/
lemma pow_dvd_of_map {ϖ : S} {T : R → S} (hT : ∀ a : R, T (π * a) = ϖ * T a)
    (hϖ : ϖ ∈ nonZeroDivisors S) (h_one : ∀ a : R, ϖ ∣ T a → π ∣ a) (h_pow : ϖ ^ n ∣ T x) :
    π ^ n ∣ x := by
  have hiter : ∀ (m : ℕ) (a : R), T (π ^ m * a) = ϖ ^ m * T a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => intro a; rw [pow_succ, mul_assoc, ih, hT, pow_succ, mul_assoc]
  have key : ∀ m ≤ n, π ^ m ∣ x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro hm
      obtain ⟨a, ha⟩ := ih (by omega)
      have h : ϖ ^ m * ϖ ∣ ϖ ^ m * T a := by
        rw [← pow_succ, ← hiter, ← ha]
        exact (pow_dvd_pow ϖ hm).trans h_pow
      obtain ⟨b, hb⟩ := h_one a
        ((dvd_cancel_left_mem_nonZeroDivisors (pow_mem hϖ m)).1 h)
      exact ⟨b, by rw [ha, hb, pow_succ, mul_assoc]⟩
  exact key n le_rfl

lemma smodEq_span_pow_iff_dvd :
    x ≡ y [SMOD ((span {π} : Ideal R) ^ n • ⊤ : Ideal R)] ↔ π ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton]

/-- Two numbers with the same digits to every order are equal. -/
lemma eq_of_forall_pow_dvd_sub (π : R) [IsHausdorff (span {π}) R]
    (h_dvd : ∀ n : ℕ, π ^ n ∣ x - y) : x = y :=
  sub_eq_zero.1 <| IsHausdorff.haus (I := span {π}) inferInstance _ fun n ↦
    smodEq_span_pow_iff_dvd.2 (by simpa using h_dvd n)

/-- The geometric series lifts an inverse mod `π` to an inverse. -/
lemma isUnit_of_dvd_sub [IsAdicComplete (span {π}) R] (hy : IsUnit y) (h_dvd : π ∣ x - y) :
    IsUnit x := by
  obtain ⟨u, rfl⟩ := hy
  have hjac : (x - u) * ↑u⁻¹ ∈ (span {π} : Ideal R) :=
    Ideal.mul_mem_right _ _ (mem_span_singleton.2 h_dvd)
  have h := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot (span {π}) hjac) 1
  have e : x = u * ((x - u) * ↑u⁻¹ * 1 + 1) := by
    rw [mul_one, mul_add, mul_one, mul_left_comm, Units.mul_inv, mul_one, sub_add_cancel]
  rw [e]; exact u.isUnit.mul h

omit [Fact p.Prime] in
lemma isAdicComplete_over_base [Algebra S R] (h_complete : IsAdicComplete (span {(p : R)}) R) :
    IsAdicComplete (span {(p : S)}) R := by
  have h : (span {(p : S)}).map (algebraMap S R) = span {(p : R)} := by
    rw [map_span, Set.image_singleton, map_natCast]
  rw [← h] at h_complete
  exact (IsAdicComplete.map_algebraMap_iff (span {(p : S)}) R).1 h_complete

/-- `(a_j) ↦ (a_j - π a_{j+1})`; its inverse is `a_j = ∑_k π^k b_{j+k}`. -/
def shiftDiff (π : R) (x : ℕ → N) (j : ℕ) : N := x j - π • x (j + 1)

lemma shiftDiff_apply (π : R) (u : ℕ → N) (j : ℕ) : shiftDiff N π u j = u j - π • u (j + 1) := rfl

/-- Limits for the ideal `(x, y)`: split each step `f(2k) - f(2k+2)` into an `x^k`-part and a
`y^k`-part and sum the two series by the recursion; the partial sums are explicit. -/
lemma isPrecomplete_of_shiftDiff_surjective (hx : (shiftDiff R x).Surjective)
    (hy : (shiftDiff R y).Surjective) : IsPrecomplete (span {x, y}) R := by
  refine ⟨fun f hf ↦ ?_⟩
  simp only [SModEq.sub_mem, smul_eq_mul, mul_top] at hf ⊢
  have split (k : ℕ) : ∃ u v : R, u * x ^ k + v * y ^ k = f (2 * k) - f (2 * (k + 1)) := by
    have h : f (2 * k) - f (2 * (k + 1)) ∈ (span {x} ⊔ span {y}) ^ (k + k) := by
      rw [← span_insert, ← two_mul]; exact hf (by omega)
    have h' := Ideal.sup_pow_add_le_pow_sup_pow h
    rwa [span_singleton_pow, span_singleton_pow, ← span_insert, mem_span_pair] at h'
  choose u v huv using split
  obtain ⟨U, hU⟩ := hx u
  obtain ⟨V, hV⟩ := hy v
  have partial_sum (z : R) (a A : ℕ → R) (h : shiftDiff R z A = a) (m : ℕ) :
      ∑ k ∈ Finset.range m, a k * z ^ k = A 0 - A m * z ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, ← h, shiftDiff_apply, smul_eq_mul, pow_succ]; ring
  have tele (m : ℕ) : f 0 - f (2 * m) =
      (U 0 - U m * x ^ m) + (V 0 - V m * y ^ m) := by
    rw [← partial_sum x u U hU, ← partial_sum y v V hV, ← Finset.sum_add_distrib]
    simp only [huv]
    exact (Finset.sum_range_sub' (fun k ↦ f (2 * k)) m).symm
  refine ⟨f 0 - U 0 - V 0, fun n ↦ ?_⟩
  have e : f n - (f 0 - U 0 - V 0) = (f n - f (2 * n)) + (U n * x ^ n + V n * y ^ n) := by
    linear_combination (-1 : R) * tele n
  have gen {a b : R} (ha : a ∈ ({x, y} : Set R)) : b * a ^ n ∈ span {x, y} ^ n :=
    mul_mem_left _ _ (pow_mem_pow (subset_span ha) n)
  rw [e]
  exact add_mem (hf (by omega)) (add_mem (gen (by simp)) (gen (by simp)))

end New

/-- Ring maps into a separated ring which agree on a dense set of residues agree. -/
lemma New.Adic.ringHom_ext_of_approx {p : ℕ} {A R : Type*} [CommRing A] [CommRing R]
    [IsHausdorff (.span {(p : R)}) R] {F G : A →+* R}
    (h_approx : ∀ (a : A) (n : ℕ), ∃ b : A, F b = G b ∧ (p : A) ^ n ∣ a - b) : F = G := by
  refine RingHom.ext fun a ↦ New.eq_of_forall_pow_dvd_sub (p : R) fun n ↦ ?_
  obtain ⟨b, hb, h⟩ := h_approx a n
  have hF := map_dvd F h
  have hG := map_dvd G h
  rw [map_sub, map_pow, map_natCast] at hF hG
  have e : F a - G a = (F a - F b) - (G a - G b) := by rw [hb]; ring
  rw [e]; exact dvd_sub hF hG

namespace New

/-! ## Digit sequences -/

section Digits

open Ideal AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R)

/-- A representative of the `n`-th residue of `x`. -/
def Adic.digit (x : AdicCompletion I R) (n : ℕ) : R := Quotient.out (evalₐ I n x)

lemma Adic.mk_digit (x : AdicCompletion I R) (n : ℕ) :
    Ideal.Quotient.mk (I ^ n) (Adic.digit I x n) = evalₐ I n x := Quotient.out_eq _

/-- Digits are compatible: higher digits refine lower ones. -/
lemma Adic.digit_sub_mem (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    Adic.digit I x n - Adic.digit I x m ∈ I ^ m := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I R x
  have h (k : ℕ) : Adic.digit I (AdicCompletion.mk I R a) k - a k ∈ I ^ k :=
    Ideal.Quotient.eq.1 (by rw [Adic.mk_digit, evalₐ_mk])
  have ha : a m - a n ∈ I ^ m := by simpa [SModEq.sub_mem] using a.2 hmn
  have e : Adic.digit I (AdicCompletion.mk I R a) n - Adic.digit I (AdicCompletion.mk I R a) m =
      (Adic.digit I (AdicCompletion.mk I R a) n - a n) - (a m - a n) -
        (Adic.digit I (AdicCompletion.mk I R a) m - a m) := by ring
  rw [e]
  exact sub_mem (sub_mem (Ideal.pow_le_pow_right hmn (h n)) ha) (h m)

/-- The element with a prescribed compatible digit sequence. -/
def Adic.ofDigits (d : ℕ → R) (hd : ∀ m n, m ≤ n → d n - d m ∈ I ^ m) : AdicCompletion I R :=
  AdicCompletion.mk I R ⟨d, fun {m n} hmn ↦ SModEq.sub_mem.2 (by
    rw [smul_eq_mul, mul_top, ← neg_sub]; exact neg_mem (hd m n hmn))⟩

lemma Adic.evalₐ_ofDigits (d : ℕ → R) (hd : ∀ m n, m ≤ n → d n - d m ∈ I ^ m) (n : ℕ) :
    evalₐ I n (Adic.ofDigits I d hd) = Ideal.Quotient.mk (I ^ n) (d n) := evalₐ_mk ..

lemma Adic.evalₐ_coe (y : R) (n : ℕ) :
    evalₐ I n (algebraMap R (AdicCompletion I R) y) = Ideal.Quotient.mk (I ^ n) y := by
  rw [AlgHom.commutes]; rfl

end Digits

section RingActions

open Ideal MulSemiringAction AdicCompletion IsLocalization Algebra algebraMap

variable (M : Type*) {R : Type*} {S : Type*} [Monoid M] [CommRing R] [MulSemiringAction M R]
  [CommRing S] {I : Ideal R} {J : Ideal S} (f : R →+* S) {π : R}

/-- Apply `f` to the digits. -/
def adicMap (h : I ≤ comap f J) : AdicCompletion I R →+* AdicCompletion J S :=
  have hd (x : AdicCompletion I R) (m n : ℕ) (hmn : m ≤ n) :
      f (Adic.digit I x n) - f (Adic.digit I x m) ∈ J ^ m := by
    rw [← map_sub]
    exact le_comap_pow f m (pow_right_mono h m (Adic.digit_sub_mem I x hmn))
  let F (x : AdicCompletion I R) : AdicCompletion J S :=
    Adic.ofDigits J (fun n ↦ f (Adic.digit I x n)) (hd x)
  have hF (x : AdicCompletion I R) (n : ℕ) : evalₐ J n (F x) =
      quotientMap (J ^ n) f (by grw [h, le_comap_pow]) (evalₐ I n x) := by
    rw [← Adic.mk_digit I x n, quotientMap_mk]; exact Adic.evalₐ_ofDigits ..
  { toFun := F
    map_one' := ext_evalₐ fun n ↦ by rw [hF, map_one, map_one, map_one]
    map_mul' := fun x y ↦ ext_evalₐ fun n ↦ by simp only [hF, map_mul]
    map_zero' := ext_evalₐ fun n ↦ by rw [hF, _root_.map_zero, _root_.map_zero, _root_.map_zero]
    map_add' := fun x y ↦ ext_evalₐ fun n ↦ by simp only [hF, map_add] }

@[simp]
lemma evalₐ_adicMap (h : I ≤ comap f J) (n : ℕ) (x : AdicCompletion I R) :
    evalₐ J n (adicMap f h x) = quotientMap (J ^ n) f (by grw [h, le_comap_pow]) (evalₐ I n x) := by
  rw [← Adic.mk_digit I x n, quotientMap_mk]
  simp only [adicMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  exact Adic.evalₐ_ofDigits ..

@[simp]
lemma adicMap_algebraMap (h : I ≤ comap f J) (x : R) :
    adicMap f h (x : AdicCompletion I R) = (f x : AdicCompletion J S) :=
  ext_evalₐ fun n ↦ by
    rw [evalₐ_adicMap]
    change quotientMap _ f _ (evalₐ I n (algebraMap R _ x)) = evalₐ J n (algebraMap S _ (f x))
    rw [Adic.evalₐ_coe, Adic.evalₐ_coe, quotientMap_mk]

variable {A : Type*} {B : Type*} [CommRing A] [CommRing B] [Algebra A R]
  (i : R →+* B) (f : M → B →+* B) (m : M)

abbrev actionOfHoms (h_one : f 1 = 1) (h_mul : ∀ a b : M, f (a * b) = f a * f b) :
    MulSemiringAction M B :=
  { MulSemiringAction.compHom B { toFun := f, map_one' := h_one, map_mul' := h_mul } with
    smul := fun m ↦ f m }

@[simp]
lemma smul_natCast' (n : ℕ) : m • (n : R) = n := map_natCast (MulSemiringAction.toRingHom M R m) n

abbrev extendAction (hf : ∀ (m : M) (a : R), f m (i a) = i (m • a))
    (h_ext : ∀ {F G : B →+* B}, (∀ a : R, F (i a) = G (i a)) → F = G) :
    MulSemiringAction M B :=
  actionOfHoms M f (h_ext (by simp [hf])) fun a b ↦ h_ext (by simp [hf, mul_smul])

abbrev locAction (x : R) [Algebra R B] [Away x B]
    (h_unit : ∀ m : M, IsUnit ((algebraMap R B).comp (toRingHom M R m) x)) :
    MulSemiringAction M B :=
  extendAction M (algebraMap R B) (fun m ↦ Away.lift x (h_unit m)) (by simp) fun h_eq ↦
    ringHom_ext (Submonoid.powers x) (RingHom.ext h_eq)

/-- Witt vector digits are acted on one by one. -/
instance (priority := 50) wittAction (p : ℕ) [Fact p.Prime] :
    MulSemiringAction M (WittVector p R) :=
  actionOfHoms M (WittVector.map <| toRingHom M R ·)
    (RingHom.ext fun x ↦ WittVector.ext fun k ↦ by
      change (WittVector.map (toRingHom M R 1) x).coeff k = x.coeff k
      rw [WittVector.map_coeff, toRingHom_apply, one_smul])
    fun a b ↦ RingHom.ext fun x ↦ WittVector.ext fun k ↦ by
      change (WittVector.map (toRingHom M R (a * b)) x).coeff k =
        (WittVector.map (toRingHom M R a) (WittVector.map (toRingHom M R b) x)).coeff k
      simp only [WittVector.map_coeff, toRingHom_apply, mul_smul]

variable {M} [SMul M A]

instance : SMulDistribClass M R R := ⟨smul_mul'⟩

@[simp]
lemma smul_algebraMap_eq_algebraMap_smul [SMulDistribClass M A R] (a : A) :
    m • (a : R) = ↑(m • a) :=
  (algebraMap.smul' m a R).symm

lemma smulDistribClass_of_tower [Algebra A B] [Algebra B R] [IsScalarTower A B R]
    [MulSemiringAction M B] [SMulDistribClass M A B]
    (h_equiv : ∀ {m : M} (b : B), m • (b : R) = ↑(m • b)) :
    SMulDistribClass M A R where
  smul_distrib_smul m a r := by
    have h : m • algebraMap A R a = algebraMap A R (m • a) := by
      rw [IsScalarTower.algebraMap_apply A B R, IsScalarTower.algebraMap_apply A B R]
      refine (h_equiv (m := m) (algebraMap A B a)).trans ?_
      exact congrArg (algebraMap B R) (algebraMap.smul' m a B).symm
    rw [Algebra.smul_def, Algebra.smul_def, smul_mul', h]

/-- Compatible residues modulo powers of `π`. -/
abbrev PrincipalCompletion.{u} (R : Type u) [CommRing R] (π : R) : Type u :=
  AdicCompletion (span {π}) R

namespace Adic

variable (x : PrincipalCompletion R π)

/-- Divisible by `πⁿ` iff the `n`-th residue vanishes. For the converse write
`d_n = πⁿ a` and `d_{n+k+1} - d_{n+k} = π^{n+k} c_k`; the quotient is `a + ∑ π^k c_k`. -/
@[local simp]
lemma pow_dvd_iff_evalₐ_eq_zero (n : ℕ) :
    (π : AdicCompletion (span {π}) R) ^ n ∣ x ↔ evalₐ (span {π}) n x = 0 := by
  have hmem (k : ℕ) (z : R) : z ∈ span {π} ^ k ↔ π ^ k ∣ z := by
    rw [span_singleton_pow, mem_span_singleton]
  have himage : evalₐ (span {π}) n (algebraMap R (AdicCompletion (span {π}) R) π ^ n) = 0 := by
    rw [← map_pow, evalₐ_coe, Ideal.Quotient.eq_zero_iff_mem]
    exact pow_mem_pow (mem_span_singleton_self π) n
  constructor
  · rintro ⟨y, hy⟩
    change x = algebraMap R (AdicCompletion (span {π}) R) π ^ n * y at hy
    rw [hy, map_mul, himage, zero_mul]
  intro h
  set d := digit (span {π}) x with hd
  obtain ⟨a, ha⟩ : π ^ n ∣ d n := by
    rw [← hmem, ← Ideal.Quotient.eq_zero_iff_mem, hd, mk_digit, h]
  have step (k : ℕ) : π ^ (n + k) ∣ d (n + k + 1) - d (n + k) :=
    (hmem _ _).1 (digit_sub_mem _ x (Nat.le_succ _))
  choose c hc using step
  let q : ℕ → R := fun K ↦ a + ∑ k ∈ Finset.range K, π ^ k * c k
  have hq (K : ℕ) : π ^ n * q K = d (n + K) := by
    induction K with
    | zero => simp [q, ha]
    | succ K ih =>
      have e : q (K + 1) = q K + π ^ K * c K := by simp [q, Finset.sum_range_succ, add_assoc]
      rw [e, mul_add, ih, ← mul_assoc, ← pow_add, ← hc, ← add_assoc]
      ring
  have hq' (m k : ℕ) (hmk : m ≤ k) : q k - q m ∈ span {π} ^ m := by
    have e : q k - q m = ∑ j ∈ Finset.Ico m k, π ^ j * c j := by
      rw [Finset.sum_Ico_eq_sub _ hmk]; simp [q]
    rw [e, hmem]
    exact Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left
      (pow_dvd_pow π (Finset.mem_Ico.1 hj).1) _
  refine ⟨ofDigits (span {π}) q hq', ext_evalₐ fun k ↦ ?_⟩
  change evalₐ _ k x = evalₐ _ k (algebraMap R _ π ^ n * _)
  rw [← map_pow, map_mul, evalₐ_coe, evalₐ_ofDigits, ← map_mul, hq, ← mk_digit,
    Ideal.Quotient.eq, ← neg_sub]
  exact neg_mem (digit_sub_mem _ x (Nat.le_add_left k n))

lemma exists_approx (n : ℕ) : ∃ y : R, (π : AdicCompletion (span {π}) R) ^ n ∣ x - y := by
  refine ⟨digit (span {π}) x n, (pow_dvd_iff_evalₐ_eq_zero _ n).2 ?_⟩
  change evalₐ _ n (x - algebraMap R _ (digit (span {π}) x n)) = 0
  rw [map_sub, evalₐ_coe, mk_digit, sub_self]

variable {x} {X : Type*} [AddCommGroup X] [Module R X]

lemma pow_dvd_iff {n : ℕ} {y : R} :
    (π : PrincipalCompletion R π) ^ n ∣ (y : PrincipalCompletion R π) ↔ π ^ n ∣ y := by
  rw [pow_dvd_iff_evalₐ_eq_zero]
  change evalₐ _ n (algebraMap R _ y) = 0 ↔ _
  rw [evalₐ_coe, Ideal.Quotient.eq_zero_iff_mem, span_singleton_pow, mem_span_singleton]

lemma eq_zero_of_forall_pow_dvd (h_dvd : ∀ n : ℕ, (π : AdicCompletion (span {π}) R) ^ n ∣ x) :
    x = 0 :=
  ext_evalₐ fun n ↦ by rw [_root_.map_zero]; exact (pow_dvd_iff_evalₐ_eq_zero x n).1 (h_dvd n)

/-- Diagonal argument: the `n`-th digit of the limit is the `n`-th digit of the `n`-th term. -/
lemma isAdicComplete :
    IsAdicComplete (span {(π : PrincipalCompletion R π)}) (PrincipalCompletion R π) := by
  refine
    { haus' := fun x hx ↦ eq_zero_of_forall_pow_dvd fun n ↦ by
        simpa using smodEq_span_pow_iff_dvd.1 (hx n)
      prec' := fun f hf ↦ ?_ }
  have same (m n : ℕ) (hmn : m ≤ n) : evalₐ (span {π}) m (f n) = evalₐ (span {π}) m (f m) := by
    have h := (pow_dvd_iff_evalₐ_eq_zero _ m).1 (smodEq_span_pow_iff_dvd.1 (hf hmn))
    rw [map_sub, sub_eq_zero] at h
    exact h.symm
  have hd (m n : ℕ) (hmn : m ≤ n) :
      digit (span {π}) (f n) n - digit (span {π}) (f m) m ∈ span {π} ^ m := by
    have h : digit (span {π}) (f n) m - digit (span {π}) (f m) m ∈ span {π} ^ m :=
      Ideal.Quotient.eq.1 (by rw [mk_digit, mk_digit, same m n hmn])
    have e := add_mem (digit_sub_mem (span {π}) (f n) hmn) h
    rwa [sub_add_sub_cancel] at e
  refine ⟨ofDigits _ (fun n ↦ digit (span {π}) (f n) n) hd, fun n ↦
    smodEq_span_pow_iff_dvd.2 ((pow_dvd_iff_evalₐ_eq_zero _ n).2 ?_)⟩
  rw [map_sub, evalₐ_ofDigits, mk_digit, sub_self]

/-- If `n x = 0` then `n a_{k+1} ∈ n^{k+1} X`, so `a_{k+1} ∈ n^k X`, hence `a_k ∈ n^k X`. -/
lemma isSMulRegular_completion {n : ℕ} (h_reg : IsSMulRegular X n) :
    IsSMulRegular (AdicCompletion (span {(n : R)}) X) n := by
  have hmem (k : ℕ) (z : X) : z ∈ (span {(n : R)} ^ k • ⊤ : Submodule R X) ↔
      ∃ w : X, (n ^ k) • w = z := by
    rw [span_singleton_pow, Submodule.ideal_span_singleton_smul,
      Submodule.mem_smul_pointwise_iff_exists]
    simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, Submodule.mem_top, true_and]
  have kill (x : AdicCompletion (span {(n : R)}) X) (hx : n • x = 0) : x = 0 := by
    obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective (span {(n : R)}) X x
    refine AdicCompletion.ext fun k ↦ ?_
    change Submodule.Quotient.mk (a k) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 : n • a (k + 1) ∈ (span {(n : R)} ^ (k + 1) • ⊤ : Submodule R X) := by
      have h := congrArg (fun z : AdicCompletion (span {(n : R)}) X ↦ z.val (k + 1)) hx
      exact (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨w, hw⟩ := (hmem _ _).1 h1
    have h2 : a (k + 1) = n ^ k • w := h_reg (by
      change n • a (k + 1) = n • (n ^ k • w)
      rw [← hw, pow_succ', mul_smul])
    have h3 : a k - a (k + 1) ∈ (span {(n : R)} ^ k • ⊤ : Submodule R X) :=
      SModEq.sub_mem.1 (a.2 (Nat.le_succ k))
    have h4 := add_mem h3 ((hmem k _).2 ⟨w, h2.symm⟩)
    rwa [sub_add_cancel] at h4
  intro x y hxy
  exact sub_eq_zero.1 (kill _ (by rw [smul_sub]; exact sub_eq_zero.2 hxy))

end Adic

end RingActions

/-! ## Extension by continuity and topological bases -/

section AdicExtension

open Quot Ideal Submodule Finsupp AdicCompletion SModEq Function Module

variable {S F M : Type*} [CommRing S] [AddCommGroup F] [Module S F] [AddCommGroup M] [Module S M]
  {C : Type*} [AddCommGroup C] [Module S C] (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)

/-- Write each step of a Cauchy sequence as `∑ cᵢ sᵢ` with `cᵢ ∈ Iⁿ` and sum the coefficients. -/
instance [IsPrecomplete I S] [Module.Finite S M] : IsPrecomplete I M := by
  refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := S) (M := M)
  have step (n : ℕ) : ∃ c : Fin k → S, (∀ i, c i ∈ I ^ n) ∧ ∑ i, c i • s i = x (n + 1) - x n := by
    have h : x (n + 1) - x n ∈ I ^ n • span S (Set.range s) := by
      rw [hs, ← neg_sub]
      exact neg_mem (SModEq.sub_mem.1 (hx (Nat.le_succ n)))
    obtain ⟨a, ha, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).1 h
    refine ⟨a, ha, ?_⟩
    rw [← hsum, Finsupp.sum_fintype]
    simp
  choose c hc hsum using step
  have lim (i : Fin k) : ∃ L : S, ∀ n, ∑ j ∈ Finset.range n, c j i - L ∈ I ^ n := by
    have cauchy : ∀ {m n}, m ≤ n → (∑ j ∈ Finset.range m, c j i) ≡
        (∑ j ∈ Finset.range n, c j i) [SMOD (I ^ m • ⊤ : Submodule S S)] := by
      intro m n hmn
      rw [SModEq.sub_mem, smul_eq_mul, mul_top, ← neg_sub, ← Finset.sum_Ico_eq_sub _ hmn]
      exact neg_mem (sum_mem fun j hj ↦ Ideal.pow_le_pow_right (Finset.mem_Ico.1 hj).1 (hc j i))
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) inferInstance cauchy
    exact ⟨L, fun n ↦ by simpa [SModEq.sub_mem] using hL n⟩
  choose L hL using lim
  refine ⟨x 0 + ∑ i, L i • s i, fun n ↦ SModEq.sub_mem.2 ?_⟩
  have tele : x n = x 0 + ∑ i, (∑ j ∈ Finset.range n, c j i) • s i := by
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    simp_rw [hsum]
    rw [Finset.sum_range_sub x n, add_sub_cancel]
  rw [tele, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact sum_mem fun i _ ↦ by rw [← sub_smul]; exact smul_mem_smul (hL i n) mem_top

lemma isHausdorff_of_injective_pi [IsHausdorff I F] {ι : Type*} (f : M →ₗ[S] ι → F)
    (hf : Function.Injective f) : IsHausdorff I M := by
  refine ⟨fun x hx ↦ hf ?_⟩
  rw [_root_.map_zero]
  funext i
  refine IsHausdorff.haus (I := I) inferInstance _ fun n ↦ SModEq.zero.2 ?_
  exact smul_top_le_comap_smul_top (I ^ n) (LinearMap.proj i ∘ₗ f) (SModEq.zero.1 (hx n))

lemma isAdicComplete_of_free [Nontrivial S] [IsAdicComplete I S] [Free S M] [Module.Finite S M] :
    IsAdicComplete I M := by
  have b := Module.finBasis S M
  have h := isHausdorff_of_injective_pi (F := S) I b.equivFun.toLinearMap b.equivFun.injective
  exact { h, (inferInstance : IsPrecomplete I M) with }

/-- Density modulo `I` gives approximation modulo every `Iⁿ`, one digit at a time. -/
lemma Adic.exists_sub_mem_of_dense (h_dense : Surjective (mkQ (I • ⊤) ∘ₗ β)) (n : ℕ) (x : M) :
    ∃ f : F, x - β f ∈ I ^ n • (⊤ : Submodule S M) := by
  have one (y : M) : ∃ h : F, y - β h ∈ I • (⊤ : Submodule S M) := by
    obtain ⟨h, hh⟩ := h_dense (mkQ _ y)
    refine ⟨h, ?_⟩
    rw [← neg_sub]; exact neg_mem ((Submodule.Quotient.eq _).1 hh)
  induction n generalizing x with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨f, hf⟩ := ih x
    have next : ∃ g : F, (x - β f) - β g ∈ I ^ (n + 1) • (⊤ : Submodule S M) := by
      refine Submodule.smul_induction_on
        (p := fun r ↦ ∃ g : F, r - β g ∈ I ^ (n + 1) • (⊤ : Submodule S M)) hf
        (fun a ha m _ ↦ ?_) fun a b ⟨g, hg⟩ ⟨g', hg'⟩ ↦ ⟨g + g', ?_⟩
      · obtain ⟨h, hh⟩ := one m
        refine ⟨a • h, ?_⟩
        rw [map_smul, ← smul_sub, pow_succ, Submodule.mul_smul]
        exact smul_mem_smul ha hh
      · rw [map_add, add_sub_add_comm]; exact add_mem hg hg'
    obtain ⟨g, hg⟩ := next
    exact ⟨f + g, by rwa [map_add, ← sub_sub]⟩

/-- `G x = lim g(f_n)` where `β f_n ≡ x` modulo `I^{2n}`. -/
lemma exists_adic_extension (I : Ideal S) [IsAdicComplete I C] (β : F →ₗ[S] M)
    (g : F →ₗ[S] C) (h_dense : Surjective (mkQ (I • ⊤) ∘ₗ β))
    (h_cont : ∀ n : ℕ, Submodule.comap β (I ^ (n + n) • ⊤) ≤ Submodule.comap g (I ^ n • ⊤)) :
    ∃ G : M →ₗ[S] C, ∀ f : F, G (β f) = g f := by
  choose a ha using fun (x : M) (n : ℕ) ↦ Adic.exists_sub_mem_of_dense I β h_dense (n + n) x
  have close (x : M) (n : ℕ) (f : F) (hf : x - β f ∈ I ^ (n + n) • (⊤ : Submodule S M)) (m : ℕ)
      (hnm : n ≤ m) : g f - g (a x m) ∈ I ^ n • (⊤ : Submodule S C) := by
    rw [← map_sub]
    refine h_cont n (Submodule.mem_comap.2 ?_)
    have e : β (f - a x m) = (x - β (a x m)) - (x - β f) := by rw [map_sub]; abel
    rw [e]
    exact sub_mem (smul_mono_left (Ideal.pow_le_pow_right (by omega)) (ha x m)) hf
  have lim (x : M) : ∃ L : C, ∀ n, g (a x n) - L ∈ I ^ n • (⊤ : Submodule S C) := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := C) inferInstance
      (f := fun n ↦ g (a x n)) fun {m n} hmn ↦ SModEq.sub_mem.2 (close x m _ (ha x m) n hmn)
    exact ⟨L, fun n ↦ SModEq.sub_mem.1 (hL n)⟩
  choose G hG using lim
  have char (x : M) (y : C) (h : ℕ → F) (hh : ∀ n, x - β (h n) ∈ I ^ (n + n) • (⊤ : Submodule S M))
      (hy : ∀ n, g (h n) - y ∈ I ^ n • (⊤ : Submodule S C)) : G x = y := by
    refine sub_eq_zero.1 (IsHausdorff.haus (I := I) inferInstance _ fun n ↦ SModEq.zero.2 ?_)
    have e : G x - y = (g (h n) - y) - (g (h n) - g (a x n)) - (g (a x n) - G x) := by abel
    rw [e]
    exact sub_mem (sub_mem (hy n) (close x n _ (hh n) n le_rfl)) (hG x n)
  refine ⟨
    { toFun := G
      map_add' := fun x y ↦ char _ _ (fun n ↦ a x n + a y n) (fun n ↦ ?_) fun n ↦ ?_
      map_smul' := fun r x ↦ char _ _ (fun n ↦ r • a x n) (fun n ↦ ?_) fun n ↦ ?_ },
    fun f ↦ char _ _ (fun _ ↦ f) (fun n ↦ by simp) fun n ↦ by simp⟩
  · rw [map_add, add_sub_add_comm]; exact add_mem (ha x n) (ha y n)
  · rw [map_add, add_sub_add_comm]; exact add_mem (hG x n) (hG y n)
  · rw [map_smul, ← smul_sub]; exact Submodule.smul_mem _ _ (ha x n)
  · rw [map_smul, RingHom.id_apply, ← smul_sub]; exact Submodule.smul_mem _ _ (hG x n)

lemma mem_span_pair_smul_top {a b : S} {x : M} :
    x ∈ (Ideal.span {a, b} : Ideal S) • (⊤ : Submodule S M) ↔ ∃ u v : M, a • u + b • v = x := by
  rw [Ideal.span_insert, Submodule.sup_smul, Submodule.mem_sup]
  simp [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]

/-- Write `x ≡ t^k y` modulo `a` and raise `k` up to `n`, using that `t` can be cancelled
modulo `a`. -/
lemma comap_span_pow_smul_le (β : F →ₗ[S] M) {a : S} (t : S)
    (h_one : Submodule.comap β (Ideal.span {a, t} • ⊤) ≤ Ideal.span {a, t} • ⊤)
    (h_div : ∀ y w : M, a • w = t • y → t = 0 ∨ ∃ c : M, a • c = y) (n : ℕ) :
    Submodule.comap β (Ideal.span {t ^ n, a} • ⊤) ≤ Ideal.span {t ^ n, a} • ⊤ := by
  intro x hx
  obtain ⟨v, u, hx⟩ := mem_span_pair_smul_top.1 (Submodule.mem_comap.1 hx)
  have one (y : F) (hy : ∃ v u : M, t • v + a • u = β y) : ∃ y₁ y₂ : F, a • y₁ + t • y₂ = y := by
    obtain ⟨v, u, h⟩ := hy
    refine mem_span_pair_smul_top.1 (h_one (Submodule.mem_comap.2 ?_))
    exact mem_span_pair_smul_top.2 ⟨u, v, by rw [add_comm, h]⟩
  have cancel : t ≠ 0 → ∀ (k : ℕ) (q r : M), t ^ k • q = a • r → ∃ c : M, a • c = q := by
    intro ht k
    induction k with
    | zero => exact fun q r h ↦ ⟨r, by simpa using h.symm⟩
    | succ k ih =>
      intro q r h
      rw [pow_succ', mul_smul] at h
      obtain ⟨c, hc⟩ := (h_div _ r h.symm).resolve_left ht
      exact ih q c hc.symm
  have climb (k : ℕ) (hk : k ≤ n) : ∃ y z : F, t ^ k • y + a • z = x := by
    induction k with
    | zero => exact ⟨x, 0, by simp⟩
    | succ k ih =>
      obtain ⟨y, z, hyz⟩ := ih (by omega)
      by_cases ht : t = 0
      · obtain ⟨y₁, y₂, h⟩ := one x ⟨0, u, by
          rw [← hx, ht, zero_pow (by omega : n ≠ 0), zero_smul, zero_smul]⟩
        exact ⟨0, y₁, by rw [← h, ht, zero_smul, smul_zero]; simp⟩
      have hsplit : t ^ n • v = t ^ k • t ^ (n - k) • v := by
        rw [← mul_smul, ← pow_add, Nat.add_sub_cancel' (by omega : k ≤ n)]
      have hrel : t ^ k • (β y - t ^ (n - k) • v) = a • (u - β z) := by
        have h := congrArg β hyz
        rw [map_add, map_smul, map_smul, ← hx, hsplit] at h
        rw [smul_sub, smul_sub, sub_eq_sub_iff_add_eq_add, h, add_comm]
      obtain ⟨c, hc⟩ := cancel ht k _ _ hrel
      obtain ⟨y₁, y₂, h⟩ := one y ⟨t ^ (n - k - 1) • v, c, by
        rw [← mul_smul, ← pow_succ', show n - k - 1 + 1 = n - k by omega, hc, add_sub_cancel]⟩
      refine ⟨y₂, t ^ k • y₁ + z, ?_⟩
      rw [← hyz, ← h, pow_succ]
      module
  obtain ⟨y, z, h⟩ := climb n le_rfl
  exact mem_span_pair_smul_top.2 ⟨y, z, h⟩

/-- `zⁿ` can be cancelled modulo `p`, so `w = p c` and then `p (zⁿ c - y) = 0`. -/
lemma eq_zero_or_exists_pow_smul_eq {p z : S}
    (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) (n : ℕ) (y w : M) (h_eq : z ^ n • w = p • y) :
    p = 0 ∨ ∃ c : M, z ^ n • c = y := by
  have cancel : ∀ (k : ℕ) (q r : M), z ^ k • q = p • r → ∃ c : M, q = p • c := by
    intro k
    induction k with
    | zero => exact fun q r h ↦ ⟨r, by simpa using h⟩
    | succ k ih =>
      intro q r h
      rw [pow_succ', mul_smul] at h
      obtain ⟨c, hc⟩ := hz _ r h
      exact ih q c hc
  obtain ⟨c, rfl⟩ := cancel n w y h_eq
  have h0 : p • (z ^ n • c - y) = 0 := by rw [smul_sub, smul_comm, h_eq, sub_self]
  exact (hp _ h0).imp_right fun h ↦ ⟨c, sub_eq_zero.1 h⟩

/-- Topological basis: every element is a convergent combination, with continuous coordinates. -/
structure Lift.AdicBasis.{u} (M : Type u) [AddCommGroup M] [Module S M] where
  (Index : Type u)
  (b : Index → M)
  (coord : Index → M →ₗ[S] S)
  dense : Surjective (mkQ (I • ⊤) ∘ₗ linearCombination S b)
  dual (i : Index) (f : Index →₀ S) : coord i (linearCombination S b f) = f i

/-- A finitely supported vector lies in `J · S^(κ)` when all its coordinates lie in `J`. -/
lemma Adic.mem_smul_top_finsupp {κ : Type*} (J : Ideal S) (x : κ →₀ S) :
    x ∈ J • (⊤ : Submodule S (κ →₀ S)) ↔ ∀ i, x i ∈ J := by
  constructor
  · intro h i
    have := smul_top_le_comap_smul_top J (lapply i : (κ →₀ S) →ₗ[S] S) h
    simpa using this
  · intro h
    rw [← x.sum_single]
    refine sum_mem fun i _ ↦ ?_
    have e : single i (x i) = x i • single i (1 : S) := by simp
    change single i (x i) ∈ _
    rw [e]
    exact smul_mem_smul (h i) mem_top

/-- Lift a basis of `M / I M`; coefficients of combinations in `(pⁿ, zⁿ) M` lie in `(pⁿ, zⁿ)`,
which makes the coordinates continuous. -/
lemma Lift.exists_adicBasis {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal]
    [IsAdicComplete I S] (hz : ∀ a b : M, z • a = p • b → ∃ c : M, a = p • c) (t : Set M)
    (ht : LinearIndepOn (S ⧸ I) (I • ⊤ : Submodule S M).mkQ t)
    (hp : ∀ a : M, p • a = 0 → p = 0 ∨ a = 0) :
    ∃ c : AdicBasis I M, t ⊆ Set.range c.b := by
  let : Field (S ⧸ I) := Quotient.field I
  obtain ⟨s, -, hts, h_span, h_indep⟩ := exists_linearIndepOn_extension ht (Set.subset_univ t)
  let β : (s →₀ S) →ₗ[S] M := linearCombination S (↑)
  have dense : Surjective (mkQ (I • ⊤) ∘ₗ β) := by
    intro q
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have hm := h_span (Set.mem_image_of_mem (I • ⊤ : Submodule S M).mkQ (Set.mem_univ m))
    refine Submodule.span_induction (p := fun q _ ↦ ∃ x, (mkQ (I • ⊤) ∘ₗ β) x = q)
      ?_ ⟨0, map_zero _⟩ ?_ ?_ hm
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨single ⟨i, hi⟩ 1, by simp [β]⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, map_add _ _ _⟩
    · rintro r _ _ ⟨x, rfl⟩
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
      exact ⟨r • x, map_smul _ r x⟩
  have coef₁ : Submodule.comap β (span {p, z} • ⊤) ≤ span {p, z} • ⊤ := by
    rw [← hI]
    intro x hx
    rw [Adic.mem_smul_top_finsupp]
    intro i
    by_cases hi : i ∈ x.support
    swap
    · simp [Finsupp.notMem_support_iff.1 hi]
    have hsum : ∑ j ∈ x.support, Ideal.Quotient.mk I (x j) •
        (I • ⊤ : Submodule S M).mkQ (j : M) = 0 := by
      have h0 : (I • ⊤ : Submodule S M).mkQ (β x) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hx
      simp only [β, linearCombination_apply, Finsupp.sum, map_sum] at h0
      exact h0
    exact Ideal.Quotient.eq_zero_iff_mem.1
      (linearIndependent_iff'.1 h_indep x.support _ hsum i hi)
  have coef₂ (n : ℕ) : Submodule.comap β (span {z ^ n, p} • ⊤) ≤ span {z ^ n, p} • ⊤ :=
    comap_span_pow_smul_le β z coef₁
      (fun y w h ↦ Or.inr ((hz y w h.symm).imp fun c hc ↦ hc.symm)) n
  have coef₃ (n : ℕ) : Submodule.comap β (span {p ^ n, z ^ n} • ⊤) ≤ span {p ^ n, z ^ n} • ⊤ :=
    comap_span_pow_smul_le β p (coef₂ n)
      (fun y w h ↦ eq_zero_or_exists_pow_smul_eq hz hp n y w h) n
  have cont (i : s) (n : ℕ) : Submodule.comap β (I ^ (n + n) • ⊤) ≤
      Submodule.comap (lapply i) (I ^ n • (⊤ : Submodule S S)) := by
    intro x hx
    have le₁ : I ^ (n + n) ≤ span {p ^ n, z ^ n} := by
      rw [hI, Ideal.span_insert, Ideal.span_insert, ← span_singleton_pow, ← span_singleton_pow]
      exact Ideal.sup_pow_add_le_pow_sup_pow
    have le₂ : span {p ^ n, z ^ n} ≤ I ^ n := by
      rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff, hI]
      exact ⟨pow_mem_pow (Ideal.subset_span (by simp)) n, pow_mem_pow (Ideal.subset_span (by simp)) n⟩
    have h := coef₃ n (show β x ∈ _ from smul_mono_left le₁ hx)
    have hi := (Adic.mem_smul_top_finsupp _ x).1 h i
    rw [Submodule.mem_comap, smul_eq_mul, mul_top]
    exact le₂ hi
  choose coord h_coord using fun i : s ↦ exists_adic_extension I β (lapply i) dense (cont i)
  exact ⟨⟨s, (↑), coord, dense, h_coord⟩, by simpa using hts⟩

end AdicExtension

end New

/-- Finiteness from a rank bound. With finitely many basis vectors the expansion
`x = ∑ coordᵢ(x) bᵢ` holds: the difference lies in `Iⁿ M` for every `n`. -/
lemma New.free_finite_of_rank_le {S M : Type} [CommRing S] [Nontrivial S] [AddCommGroup M]
    [Module S M] {I : Ideal S} {p z : S} (hI : I = Ideal.span {p, z}) [I.IsMaximal]
    [IsAdicComplete I S] (h_sep : IsHausdorff I M)
    (hz : ∀ x y : M, z • x = p • y → ∃ w : M, x = p • w) (d : ℕ) (h_rank : Module.rank S M ≤ d)
    (hp : ∀ x : M, p • x = 0 → p = 0 ∨ x = 0) :
    Module.Free S M ∧ Module.Finite S M := by
  obtain ⟨c, -⟩ := New.Lift.exists_adicBasis hI hz ∅ (by simp) hp
  have h_indep : LinearIndependent S c.b :=
    linearIndependent_iff.2 fun f hf ↦ Finsupp.ext fun i ↦ by rw [← c.dual i f, hf]; simp
  have : Finite c.Index :=
    Cardinal.mk_lt_aleph0_iff.1
      ((h_indep.cardinal_le_rank.trans h_rank).trans_lt (Cardinal.natCast_lt_aleph0))
  have surj : Function.Surjective (Finsupp.linearCombination S c.b) := by
    intro x
    let q : c.Index →₀ S := Finsupp.equivFunOnFinite.symm fun i ↦ c.coord i x
    refine ⟨q, sub_eq_zero.1 (h_sep.haus _ fun n ↦ SModEq.zero.2 ?_)⟩
    obtain ⟨f, hf⟩ := New.Adic.exists_sub_mem_of_dense I _ c.dense n x
    have hq : q - f ∈ I ^ n • (⊤ : Submodule S (c.Index →₀ S)) := by
      refine (New.Adic.mem_smul_top_finsupp _ _).2 fun i ↦ ?_
      have h := Submodule.smul_top_le_comap_smul_top (I ^ n) (c.coord i) hf
      rw [Submodule.mem_comap, map_sub, c.dual, smul_eq_mul, Ideal.mul_top] at h
      exact h
    have h := Submodule.smul_top_le_comap_smul_top (I ^ n) (Finsupp.linearCombination S c.b) hq
    rw [Submodule.mem_comap, map_sub] at h
    have e := sub_mem h hf
    rwa [sub_sub_sub_cancel_right] at e
  have e : (c.Index →₀ S) ≃ₗ[S] M := LinearEquiv.ofBijective _ ⟨h_indep, surj⟩
  exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩

namespace New.Period

open Ideal Submodule

abbrev nsmulRange (n : ℕ) (X : Type*) [AddCommGroup X] : AddSubgroup X :=
  (nsmulAddMonoidHom (α := X) n).range

variable {X Y S : Type*} [AddCommGroup X] [AddCommGroup Y] [CommRing S] [Module S X] [Module S Y]
  {p : ℕ}

lemma nsmulRange.map_mem (f : X →ₗ[S] Y) {n : ℕ} {x : X} :
    x ∈ nsmulRange n X → f x ∈ nsmulRange n Y := by
  rintro ⟨a, rfl⟩
  exact ⟨f a, (map_nsmul f n a).symm⟩

lemma nsmulRange.mem_span_pow_smul_top_iff {k : ℕ} {x : X} :
    x ∈ Ideal.span {(p : S)} ^ k • (⊤ : Submodule S X) ↔ x ∈ nsmulRange (p ^ k) X := by
  rw [span_singleton_pow, ideal_span_singleton_smul, ← Nat.cast_pow]
  simp only [mem_smul_pointwise_iff_exists, mem_top, true_and, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, nsmulRange, AddSubgroup.mem_map, LinearMap.mem_range]
  rfl

end New.Period

namespace New.Lift.AdicBasis

open Finsupp Submodule AdicCompletion

variable {S A : Type*} [CommRing S] [AddCommGroup A] [Module S A] {I : Ideal S} (c : AdicBasis I A)

/-- Coordinates are `I`-adically continuous. -/
lemma coord_sub_mem_pow {n : ℕ} {y : A} {f : c.Index →₀ S}
    (h : y - linearCombination S c.b f ∈ I ^ n • (⊤ : Submodule S A)) (i : c.Index) :
    c.coord i y - f i ∈ I ^ n := by
  have hm := smul_top_le_comap_smul_top (I ^ n) (c.coord i) h
  rwa [Submodule.mem_comap, map_sub, c.dual, smul_eq_mul, Ideal.mul_top] at hm

/-- The series `∑ coordᵢ(y) bᵢ` converges to `y`. -/
lemma eventually_sub_sum_mem (y : A) (n : ℕ) :
    ∀ᶠ F : Finset c.Index in Filter.atTop,
      y - ∑ i ∈ F, c.coord i y • c.b i ∈ I ^ n • (⊤ : Submodule S A) := by
  obtain ⟨f, hf⟩ := New.Adic.exists_sub_mem_of_dense I _ c.dense n y
  refine Filter.eventually_atTop.2 ⟨f.support, fun F hF ↦ ?_⟩
  have e : linearCombination S c.b f = ∑ i ∈ F, f i • c.b i := by
    rw [linearCombination_apply]
    exact Finsupp.sum_of_support_subset f hF _ fun i _ ↦ zero_smul _ _
  have h2 : ∑ i ∈ F, (c.coord i y - f i) • c.b i ∈ I ^ n • (⊤ : Submodule S A) :=
    sum_mem fun i _ ↦ smul_mem_smul (c.coord_sub_mem_pow hf i) mem_top
  have h3 := sub_mem hf h2
  simp only [sub_smul, Finset.sum_sub_distrib, ← e] at h3
  rwa [sub_sub_sub_cancel_right] at h3

lemma mem_of_coord {P : Submodule S A} {n : ℕ} {y : A} (hP : I ^ n • ⊤ ≤ P)
    (h : ∀ i : c.Index, c.coord i y • c.b i ∈ P) :
    y ∈ P := by
  obtain ⟨F, hF⟩ := (c.eventually_sub_sum_mem y n).exists
  have := add_mem (hP hF) (sum_mem (t := F) fun i _ ↦ h i)
  rwa [sub_add_cancel] at this

lemma eq_zero_of_coord [H : IsHausdorff I A] {y : A} (h : ∀ i : c.Index, c.coord i y = 0) :
    y = 0 :=
  H.haus y fun n ↦ SModEq.zero.2 <| c.mem_of_coord le_rfl fun i ↦ by
    rw [h i, zero_smul]; exact zero_mem _

end New.Lift.AdicBasis

namespace New

open IsHausdorff AdicCompletion Submodule

variable {R R' N M : Type*} [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R' M] {π : R} {π' : R'}

/-- A solution of `a = π · shift a` satisfies `a_j = π^k a_{j+k}`. -/
instance [IsHausdorff (Ideal.span {π}) N] : Fact (shiftDiff N π).Injective := by
  refine ⟨fun x y h ↦ funext fun j ↦ sub_eq_zero.1 ?_⟩
  have step (j : ℕ) : x j - y j = π • (x (j + 1) - y (j + 1)) := by
    have := congrFun h j
    rwa [shiftDiff_apply, shiftDiff_apply, sub_eq_sub_iff_sub_eq_sub, ← smul_sub] at this
  have iter (k j : ℕ) : x j - y j = π ^ k • (x (j + k) - y (j + k)) := by
    induction k generalizing j with
    | zero => simp
    | succ k ih =>
      rw [step j, ih (j + 1), ← mul_smul, ← pow_succ', show j + 1 + k = j + (k + 1) by omega]
  refine IsHausdorff.haus (I := Ideal.span {π}) inferInstance _ fun k ↦ SModEq.zero.2 ?_
  rw [iter k j]
  exact smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self π) k) mem_top

/-- Solve by the convergent series `a_j = ∑ π^k b_{j+k}`. -/
instance [IsAdicComplete (Ideal.span {π}) N] : Fact (shiftDiff N π).Surjective := by
  refine ⟨fun b ↦ ?_⟩
  let s : ℕ → ℕ → N := fun j n ↦ ∑ k ∈ Finset.range n, π ^ k • b (j + k)
  have mem (n : ℕ) (w : N) : π ^ n • w ∈ (Ideal.span {π} ^ n • ⊤ : Submodule R N) :=
    smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self π) n) mem_top
  have cauchy (j : ℕ) : ∀ {m n}, m ≤ n →
      s j m ≡ s j n [SMOD (Ideal.span {π} ^ m • ⊤ : Submodule R N)] := by
    intro m n hmn
    rw [SModEq.sub_mem, ← neg_sub]
    refine neg_mem ?_
    simp only [s]
    rw [← Finset.sum_Ico_eq_sub _ hmn]
    refine sum_mem fun k hk ↦ ?_
    exact smul_mono_left (Ideal.pow_le_pow_right (Finset.mem_Ico.1 hk).1) (mem k _)
  choose a ha using fun j ↦ IsPrecomplete.prec (I := Ideal.span {π}) (M := N) inferInstance
    (cauchy j)
  refine ⟨a, funext fun j ↦ sub_eq_zero.1 ?_⟩
  refine IsHausdorff.haus (I := Ideal.span {π}) inferInstance _ fun n ↦ SModEq.zero.2 ?_
  have rec' : s j (n + 1) = b j + π • s (j + 1) n := by
    simp only [s, Finset.sum_range_succ', Finset.smul_sum, ← mul_smul, ← pow_succ', pow_zero,
      one_smul, add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [show j + (k + 1) = j + 1 + k by omega]
  have h1 : s j (n + 1) - a j ∈ (Ideal.span {π} ^ n • ⊤ : Submodule R N) :=
    smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ n)) (SModEq.sub_mem.1 (ha j (n + 1)))
  have h2 : π • (s (j + 1) n - a (j + 1)) ∈ (Ideal.span {π} ^ n • ⊤ : Submodule R N) :=
    Submodule.smul_mem _ _ (SModEq.sub_mem.1 (ha (j + 1) n))
  have e : shiftDiff N π a j - b j =
      π • (s (j + 1) n - a (j + 1)) - (s j (n + 1) - a j) := by
    rw [shiftDiff_apply, rec', smul_sub]; abel
  rw [e]
  exact sub_mem h2 h1

/-- Sum the corrections along the orbit of `x`; the defect solves `w = π' · shift w`, so it is
zero. -/
lemma mem_range_of_approx [s : Fact (shiftDiff N π).Surjective]
    [i : Fact (shiftDiff M π').Injective] (f : N →+ M) (hf : ∀ n : N, f (π • n) = π' • f n)
    {X : Type*} (g : X → M) (h : ∀ x : X, ∃ (n : N) (y : X), g x = f n + π' • g y) (x : X) :
    ∃ n : N, f n = g x := by
  choose d next hd using h
  obtain ⟨u, hu⟩ := s.out fun j ↦ d (next^[j] x)
  let w : ℕ → M := fun j ↦ f (u j) - g (next^[j] x)
  have hw : shiftDiff M π' w = shiftDiff M π' 0 := by
    funext j
    have h1 : u j = d (next^[j] x) + π • u (j + 1) :=
      sub_eq_iff_eq_add.1 (congrFun hu j)
    have h2 : f (u j) = f (d (next^[j] x)) + π' • f (u (j + 1)) := by
      rw [h1, map_add, hf]
    simp only [shiftDiff_apply, w, Pi.zero_apply, smul_zero, sub_zero,
      Function.iterate_succ_apply']
    rw [h2, hd (next^[j] x), smul_sub]
    abel
  exact ⟨u 0, sub_eq_zero.1 (congrFun (i.out hw) 0)⟩

/-- If `π` divided every cofactor `c` in `x = πⁿ c`, then every power of `π` would divide `x`. -/
lemma exists_eq_pow_mul_of_not_forall_dvd (π x : R) (h : ¬∀ n : ℕ, π ^ n ∣ x) :
    ∃ (n : ℕ) (c : R), x = π ^ n * c ∧ ¬π ∣ c := by
  by_contra hcon
  refine h fun n ↦ ?_
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨e, he⟩ : π ∣ c := by_contra fun hn ↦ hcon ⟨n, c, hc, hn⟩
    exact ⟨e, by rw [hc, he, pow_succ, mul_assoc]⟩

end New

end
