import Lib.Base

/-!
# Rings in which every monic polynomial has a root; the Frobenius power

Model: roots of monic polynomials. Stability under quotients, integrally closed subrings and
fractions is shown by moving the polynomial, solving, and moving the root back.
-/

open Polynomial IsLocalization

namespace New.Variety

/-- `x ↦ x^{p^f}` when `p = 0`: all inner binomial coefficients of `(x+y)^{p^f}` vanish mod `p`. -/
@[simps! -fullyApplied]
def frobPow {p : ℕ} {B : Type*} [Fact (Nat.Prime p)] [CommRing B] (h : (p : B) = 0) (f : ℕ) :
    B →+* B :=
  RingHom.mk' (powMonoidHom (p ^ f)) (fun x y ↦ by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) x y f
    simp [hr, h])

/-- Every monic polynomial of positive degree has a root. -/
class IsAbsIntegrallyClosed (A : Type*) [CommRing A] : Prop where
  exists_root (P : A[X]) : Monic P → 0 < P.natDegree → ∃ x : A, P.IsRoot x

variable {A B K : Type*} [CommRing A] [CommRing B] [Field K]

instance [IsAlgClosed K] : IsAbsIntegrallyClosed K where
  exists_root P _ h := IsAlgClosed.exists_root P (natDegree_pos_iff_degree_pos.1 h).ne'

namespace IsAbsIntegrallyClosed

lemma isAlgClosed (hK : IsAbsIntegrallyClosed K) : IsAlgClosed K :=
  .of_exists_root K fun P hP h ↦ hK.exists_root P hP h.natDegree_pos

lemma exists_eval₂_eq_zero [hA : IsAbsIntegrallyClosed A] (f : B →+* A) {P : B[X]} (hP : Monic P)
    (h_deg : 0 < P.natDegree) : ∃ x : A, P.eval₂ f x = 0 := by
  nontriviality A
  obtain ⟨x, hx⟩ := hA.exists_root (P.map f) (hP.map f) (by rwa [hP.natDegree_map f])
  exact ⟨x, by rwa [← eval_map]⟩

variable (A) in
lemma of_isIntegrallyClosedIn [hA : IsAbsIntegrallyClosed A] [Algebra B A]
    [h_closed : IsIntegrallyClosedIn B A] : IsAbsIntegrallyClosed B := by
  refine ⟨fun P hP h_deg ↦ ?_⟩
  obtain ⟨h_inj, h_range⟩ := isIntegrallyClosedIn_iff.1 h_closed
  obtain ⟨x, hx⟩ := hA.exists_eval₂_eq_zero (algebraMap B A) hP h_deg
  obtain ⟨b, hb⟩ := h_range (x := x) ⟨P, hP, hx⟩
  refine ⟨b, h_inj ?_⟩
  rw [map_zero, ← eval₂_at_apply, hb, hx]

lemma exists_root_of_coeffs_subset_range [hA : IsAbsIntegrallyClosed A] {f : A →+* B} {P : B[X]}
    (h_coeffs : (P.coeffs : Set B) ⊆ Set.range f) (hP : P.Monic) (h_deg : 0 < P.natDegree) :
    ∃ x : B, P.IsRoot x := by
  obtain ⟨Q, rfl, hQd, hQ⟩ :=
    lifts_and_natDegree_eq_and_monic ((lifts_iff_coeffs_subset_range P).2 h_coeffs) hP
  obtain ⟨x, hx⟩ := hA.exists_root Q hQ (by omega)
  exact ⟨f x, hx.map⟩

lemma exists_pow_eq [hA : IsAbsIntegrallyClosed A] (n : ℕ) [hn : NeZero n] (a : A) :
    ∃ x : A, x ^ n = a := by
  nontriviality A
  obtain ⟨x, hx⟩ := hA.exists_root (X ^ n - C a) (monic_X_pow_sub_C a hn.ne)
    (by rw [natDegree_X_pow_sub_C]; exact Nat.pos_of_ne_zero hn.ne)
  exact ⟨x, by simpa [sub_eq_zero] using hx⟩

lemma exists_pow_sub_mul_eq [hA : IsAbsIntegrallyClosed A] [Nontrivial A] (n : ℕ)
    [hn : Fact (1 < n)] (c b : A) : ∃ x : A, x ^ n - c * x = b := by
  have hlt : (C c * X + C b).degree < (n : WithBot ℕ) :=
    degree_linear_le.trans_lt (by exact_mod_cast hn.out)
  have hm : (X ^ n - (C c * X + C b)).Monic := monic_X_pow_sub hlt
  have hd : (X ^ n - (C c * X + C b)).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]; exact natDegree_linear_le.trans_lt hn.out
  obtain ⟨x, hx⟩ := hA.exists_root _ hm (by rw [hd]; exact zero_lt_one.trans hn.out)
  exact ⟨x, by simpa [← sub_sub, sub_eq_zero] using hx⟩

lemma of_surjective [hA : IsAbsIntegrallyClosed A] {f : A →+* B} (hf : Function.Surjective f) :
    IsAbsIntegrallyClosed B :=
  ⟨fun _ ↦ hA.exists_root_of_coeffs_subset_range fun b _ ↦ hf b⟩

/-- Fractions: rescale the variable by a common denominator `d`, solve, divide by `d`. -/
lemma of_isLocalization [hA : IsAbsIntegrallyClosed A] (S : Submonoid A) [Algebra A B]
    [IsLocalization S B] : IsAbsIntegrallyClosed B := by
  refine ⟨fun P hP h_deg ↦ ?_⟩
  let d : B := algebraMap A B (commonDenom S P.support P.coeff)
  have hd : IsUnit d := map_units B _
  obtain ⟨x, hx⟩ := hA.exists_root_of_coeffs_subset_range
    ((lifts_iff_coeffs_subset_range _).1
      (scaleRoots_commonDenom_mem_lifts S P ⟨1, by simp [hP.leadingCoeff]⟩))
    ((monic_scaleRoots_iff d).2 hP) (by simpa)
  obtain ⟨y, rfl⟩ := hd.dvd (a := x)
  have h : d ^ P.natDegree * P.eval y = 0 := by rwa [← scaleRoots_eval_mul]
  exact ⟨y, (hd.pow _).mul_right_eq_zero.1 h⟩

/-- A monic polynomial over `A` splits completely into linear factors (peel off one root at a time). -/
lemma exists_eq_prod [hA : IsAbsIntegrallyClosed A] [Nontrivial A] :
    ∀ (n : ℕ) (P : A[X]), Monic P → P.natDegree = n →
      ∃ a : Fin n → A, P = ∏ i, (X - C (a i)) := by
  intro n
  induction n with
  | zero => exact fun P hP h ↦ ⟨Fin.elim0, by simp [hP.natDegree_eq_zero.1 h, Fin.prod_univ_zero]⟩
  | succ n ih =>
    intro P hP h
    obtain ⟨b, hb⟩ := hA.exists_root P hP (by omega)
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.2 hb
    have hQ : Q.Monic := (monic_X_sub_C b).of_mul_monic_left hP
    rw [(monic_X_sub_C b).natDegree_mul hQ, natDegree_X_sub_C] at h
    obtain ⟨a, ha⟩ := ih Q hQ (by omega)
    exact ⟨Fin.cons b a, by simp [Fin.prod_univ_succ, ← ha]⟩

/-- In a domain the root `x` must kill one of the factors `x - f(aᵢ)`. -/
lemma exists_root_map_eq [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    {P : A[X]} (hP : Monic P) (hx : P.eval₂ f x = 0) : ∃ a : A, P.IsRoot a ∧ f a = x := by
  have : Nontrivial A := f.domain_nontrivial
  obtain ⟨a, ha⟩ := exists_eq_prod _ P hP rfl
  have h : ∏ i, (x - f (a i)) = 0 := by
    rw [ha] at hx; simpa [eval₂_finsetProd] using hx
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
  refine ⟨a i, ?_, (sub_eq_zero.1 hi).symm⟩
  rw [IsRoot, ha, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

lemma mem_range_of_isIntegralElem [hA : IsAbsIntegrallyClosed A] {f : A →+* B} [IsDomain B] {x : B}
    (hx : f.IsIntegralElem x) : x ∈ f.range := by
  obtain ⟨P, hP, hPx⟩ := hx
  obtain ⟨a, -, rfl⟩ := hA.exists_root_map_eq hP hPx
  exact ⟨a, rfl⟩

end IsAbsIntegrallyClosed

end New.Variety
