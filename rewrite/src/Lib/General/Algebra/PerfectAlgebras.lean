import Lib.General.Algebra.AbsIntegrallyClosed
import Lib.General.Algebra.AdicCompletion

/-!
# Perfect algebras in characteristic `p`: the Frobenius on polynomials, Laurent splittings

Model: `x ↦ x^p` acts on polynomials coefficient by coefficient (`(∑ aᵢXⁱ)^p = ∑ aᵢ^p X^{ip}`);
the two charts of a blow-up are `B[X]` and `B[1/X]`, glued in Laurent polynomials, and all statements
about them are comparisons of coefficients.
-/

open Polynomial LaurentPolynomial

/-- A polynomial in `T` which is also a polynomial in `T⁻¹` is constant. -/
lemma New.Variety.eq_C_of_toLaurent_eq {k : Type} [CommRing k] (P Q : k[X])
    (hPQ : P.toLaurent = invert Q.toLaurent) :
    ∃ c : k, P = Polynomial.C c ∧ Q = Polynomial.C c := by
  sorry -- coefficient of T^n is P_n on the left and Q_{-n} on the right; both vanish for n ≠ 0

namespace New.Variety

open Function TensorProduct

variable {p : ℕ}

/-- A perfect `S`-algebra. -/
structure PerfectAlg (p : ℕ) (S : Type) [CommRing S] where
  obj : Type
  [commRing : CommRing obj]
  [algebra : Algebra S obj]
  [perfect : PerfectRing obj p]

attribute [instance] PerfectAlg.commRing PerfectAlg.algebra PerfectAlg.perfect

variable {S : Type} [CommRing S] [ThePrime p]

lemma coe_frobPow_one (hp : (p : S) = 0) : ⇑(frobPow hp 1) = fun x : S ↦ x ^ p := by
  funext x; simp [frobPow]; rfl

lemma bijective_frobPow_one (hp : (p : S) = 0) [PerfectRing S p] : Bijective (frobPow hp 1) := by
  simpa only [coe_frobPow_one] using PerfectRing.bijective_frobenius

lemma perfectRing_of_bijective_frobPow (hp : (p : S) = 0) (h_bij : Bijective (frobPow hp 1)) :
    PerfectRing S p := ⟨by rwa [coe_frobPow_one] at h_bij⟩

/-- `p`-th roots of monomials: divide the exponent by `p`, take the root of the coefficient. -/
lemma perfectRing_monoidAlgebra (R : Type) [CommRing R] [PerfectRing R p] (hp : (p : R) = 0)
    (G : Type) [AddCommMonoid G] [Module ℚ≥0 G] : PerfectRing (AddMonoidAlgebra R G) p := by
  sorry -- (∑ a_g [g])^p = ∑ a_g^p [p g], with g ↦ p g bijective

lemma isReduced_of_perfectRing (h_perf : PerfectRing S p) : IsReduced S := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  refine (isReduced_iff_pow_one_lt p hp1).2 fun x hx ↦ ?_
  refine h_perf.bijective_frobenius.injective ?_
  simp [hx, zero_pow (Fact.out : p.Prime).ne_zero]

/-- `H¹(ℙ¹, O) = 0`: split a Laurent polynomial into nonnegative and negative exponents. -/
lemma surjective_toLaurent_add_invert :
    Surjective fun ((P, Q) : S[X] × S[X]) ↦ P.toLaurent + invert (Polynomial.X * Q).toLaurent := by
  sorry -- induction on monomials: T^n comes from P if n ≥ 0 and from Q if n < 0

omit [ThePrime p] in
lemma natCast_eq_zero_of_algebra (hp : (p : S) = 0) (B : Type) [CommRing B] [Algebra S B] :
    (p : B) = 0 := by
  rw [← map_natCast (algebraMap S B), hp, map_zero]

lemma perfectRing_of_pow_surjective (hp : (p : S) = 0) [IsReduced S]
    (h_surj : Surjective fun x : S ↦ x ^ p) : PerfectRing S p := by
  have h_inj : Injective (frobPow hp 1) := (injective_iff_map_eq_zero _).2 fun x hx ↦
    eq_zero_of_pow_eq_zero (n := p) (by simpa [coe_frobPow_one] using hx)
  exact ⟨by rwa [coe_frobPow_one] at h_inj, h_surj⟩

/-- The perfection of `B / t`: adjoin all `p^n`-th roots and kill those of `t`. -/
lemma exists_perfection_quotient (hp : (p : S) = 0) (B : Type) [CommRing B] [Algebra S B] (t : B) :
    ∃ (c : PerfectAlg p S) (e : B →ₐ[S] c.obj),
      (∀ {d : PerfectAlg p S} (φ : B →ₐ[S] d.obj), φ t = 0 → ∃ ψ : c.obj →ₐ[S] d.obj, ψ.comp e = φ) ∧
      (∀ r s : B, e r = e s → ∃ n : ℕ, t ∣ r ^ p ^ n - s ^ p ^ n) ∧
      e t = 0 ∧
      ∀ y : c.obj, ∃ (n : ℕ) (r : B), e r = y ^ p ^ n := by
  sorry -- sequences of residues: direct limit of B/t along x ↦ x^p, modulo nilpotents

lemma perfectRing_tensor (hp : (p : S) = 0) [PerfectRing S p] (B D : PerfectAlg p S) :
    PerfectRing (B.obj ⊗[S] D.obj) p := by
  sorry -- x^p acts on pure tensors by Frobenius on each factor, inverse likewise

lemma bijective_pow_prime_pow (A : PerfectAlg p S) (n : ℕ) :
    Bijective fun x : A.obj ↦ x ^ p ^ n := by
  have h : (fun x : A.obj ↦ x ^ p ^ n) = (fun x : A.obj ↦ x ^ p)^[n] := by
    induction n with
    | zero => funext x; simp
    | succ n ih =>
      funext x
      rw [Function.iterate_succ_apply', ← congrFun ih x, pow_succ, pow_mul]
  rw [h]
  exact (PerfectRing.bijective_frobenius (R := A.obj) (p := p)).iterate n

lemma exists_injective_algHom_perfect (hp : (p : S) = 0) (k : Type) [Field k] [Algebra S k] :
    ∃ (K : PerfectAlg p S) (η : k →ₐ[S] K.obj), Injective η := by
  sorry -- K = perfect closure of k (all p^n-th roots)

/-! ### The two charts of the blow-up -/

lemma invert_toLaurent_C_sub_C_mul_X {R : Type} [CommRing R] (f g : R) :
    invert (Polynomial.C g - Polynomial.C f * Polynomial.X).toLaurent
      = -(Polynomial.C f - Polynomial.C g * Polynomial.X).toLaurent * T (-1) := by
  have h : (T 1 : R[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  simp only [map_sub, map_mul, toLaurent_C, toLaurent_X, invert_C, invert_T]
  linear_combination (-(LaurentPolynomial.C g : R[T;T⁻¹])) * h

/-- Čech cocycles on the blow-up come from constants. -/
lemma exists_C_of_toLaurent_sub_invert_eq {R : Type} [CommRing R] (f g : R) (P Q U V : R[X])
    (h_eq : P.toLaurent - invert Q.toLaurent =
      (Polynomial.C f - Polynomial.C g * Polynomial.X).toLaurent *
        (U.toLaurent + invert V.toLaurent * T (-1))) :
    ∃ c : R, P - (Polynomial.C f - Polynomial.C g * Polynomial.X) * U = Polynomial.C c ∧
      Q - (Polynomial.C g - Polynomial.C f * Polynomial.X) * V = Polynomial.C c := by
  refine eq_C_of_toLaurent_eq _ _ ?_
  have hi := invert_toLaurent_C_sub_C_mul_X f g
  simp only [map_sub, map_mul] at h_eq hi ⊢
  rw [hi]
  linear_combination h_eq

lemma exists_blowup_gluing_maps {B B₁ B₂ B₀ : PerfectAlg p S} (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj)
    (h_rel : E₀ (Polynomial.C f - Polynomial.C g * Polynomial.X).toLaurent = 0)
    (h_lift₁ : ∀ φ : B.obj[X] →ₐ[S] B₀.obj, φ (Polynomial.C f - Polynomial.C g * Polynomial.X) = 0 →
      ∃ ψ : B₁.obj →ₐ[S] B₀.obj, ψ.comp E₁ = φ)
    (h_lift₂ : ∀ φ : B.obj[X] →ₐ[S] B₀.obj, φ (Polynomial.C g - Polynomial.C f * Polynomial.X) = 0 →
      ∃ ψ : B₂.obj →ₐ[S] B₀.obj, ψ.comp E₂ = φ) :
    ∃ (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj),
      (∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent) ∧
      ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent) := by
  sorry -- lift P ↦ E₀(P(T)) through chart 1 and P ↦ E₀(P(T⁻¹)) through chart 2, by the invert identity

lemma surjective_blowup_difference (hp : (p : S) = 0) {B B₁ B₂ B₀ : PerfectAlg p S}
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_root : ∀ w : B₀.obj, ∃ (n : ℕ) (r : B.obj[T;T⁻¹]), E₀ r = w ^ p ^ n) :
    Surjective (j₁.toLinearMap.coprod (-j₂.toLinearMap)) := by
  sorry -- split a p^n-th power by exponent sign, then take p^n-th roots in the charts

lemma exists_eq_of_blowup_glue_eq {B B₁ B₂ B₀ : PerfectAlg p S} (f g : B.obj)
    (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (E₀ : B.obj[T;T⁻¹] →ₐ[S] B₀.obj) (j₁ : B₁.obj →ₐ[S] B₀.obj) (j₂ : B₂.obj →ₐ[S] B₀.obj)
    (hj₁ : ∀ P : B.obj[X], j₁ (E₁ P) = E₀ P.toLaurent)
    (hj₂ : ∀ P : B.obj[X], j₂ (E₂ P) = E₀ (invert P.toLaurent))
    (h_rel₁ : E₁ (Polynomial.C f - Polynomial.C g * Polynomial.X) = 0)
    (h_rel₂ : E₂ (Polynomial.C g - Polynomial.C f * Polynomial.X) = 0)
    (h_root₁ : ∀ y : B₁.obj, ∃ (n : ℕ) (P : B.obj[X]), E₁ P = y ^ p ^ n)
    (h_root₂ : ∀ z : B₂.obj, ∃ (n : ℕ) (Q : B.obj[X]), E₂ Q = z ^ p ^ n)
    (h_ker₀ : ∀ r s : B.obj[T;T⁻¹], E₀ r = E₀ s →
      ∃ n : ℕ, (Polynomial.C f - Polynomial.C g * Polynomial.X).toLaurent ∣ r ^ p ^ n - s ^ p ^ n)
    {y : B₁.obj} {z : B₂.obj} (hyz : j₁ y = j₂ z) :
    ∃ r : B.obj, E₁ (Polynomial.C r) = y ∧ E₂ (Polynomial.C r) = z := by
  sorry -- after p^n-th powers apply exists_C_of_toLaurent_sub_invert_eq, then take the root of the constant

lemma exists_factor_through_blowup_charts (hp : (p : S) = 0) {B B₁ B₂ : PerfectAlg p S}
    (f g : B.obj) (E₁ : B.obj[X] →ₐ[S] B₁.obj) (E₂ : B.obj[X] →ₐ[S] B₂.obj)
    (h_lift₁ : ∀ {K : PerfectAlg p S} (φ : B.obj[X] →ₐ[S] K.obj),
      φ (Polynomial.C f - Polynomial.C g * Polynomial.X) = 0 →
      ∃ ψ : B₁.obj →ₐ[S] K.obj, ψ.comp E₁ = φ)
    (h_lift₂ : ∀ {K : PerfectAlg p S} (φ : B.obj[X] →ₐ[S] K.obj),
      φ (Polynomial.C g - Polynomial.C f * Polynomial.X) = 0 →
      ∃ ψ : B₂.obj →ₐ[S] K.obj, ψ.comp E₂ = φ)
    (k : Type) [Field k] [Algebra S k] (a : B.obj →ₐ[S] k) :
    ∃ (K : PerfectAlg p S) (η : k →ₐ[S] K.obj) (ψ : (B₁.obj × B₂.obj) →ₐ[S] K.obj),
      Injective η ∧
        ψ.comp ((E₁.comp (IsScalarTower.toAlgHom S B.obj B.obj[X])).prod
          (E₂.comp (IsScalarTower.toAlgHom S B.obj B.obj[X]))) = η.comp a := by
  sorry -- in a field one of f/g, g/f is defined: evaluate X there

/-- The blow-up of `(f, g)` in perfect algebras: two charts and an exact Čech sequence. -/
lemma exists_perfect_blowup_charts (hp : (p : S) = 0) [PerfectRing S p] (B : PerfectAlg p S)
    (f g : B.obj) :
    ∃ (B₁ B₂ B₀ : PerfectAlg p S) (i₁ : B.obj →ₐ[S] B₁.obj) (i₂ : B.obj →ₐ[S] B₂.obj)
        (j : (B₁.obj × B₂.obj) →ₗ[S] B₀.obj),
      i₁ g ∣ i₁ f ∧ i₂ f ∣ i₂ g ∧
      Surjective j ∧ Exact (i₁.prod i₂) j ∧
      ∀ D : PerfectAlg p S, Injective ((i₁.prod i₂).toLinearMap.rTensor D.obj) := by
  sorry -- charts = exists_perfection_quotient of f - gX, g - fX and its Laurent version; combine the lemmas above

/-! ### Étale extensions -/

section Etale

variable (C D : Type) [CommRing C] [CommRing D] [Algebra C D]

/-- An invertible Jacobian system over a quotient lifts to one over `C`. -/
lemma exists_etale_lift (B : Type) [CommRing B] [Algebra D B] [Algebra.Etale D B]
    (h_surj : Surjective (algebraMap C D)) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra C E),
      Algebra.Etale C E ∧ Nonempty (D ⊗[C] E ≃ₐ[D] B) := by
  sorry -- lift the equations and invert the Jacobian determinant

lemma bijective_of_etale_of_inverse_up_to_pow [Algebra.Etale C D] {E : Type} [CommRing E]
    (f : D →+* E) (hf : (f.comp (algebraMap C D)).Etale) (hp : (p : D) = 0) (s : E →+* D)
    (hsf : ∀ x : D, s (f x) = x ^ p) (hfs : ∀ x : E, f (s x) = x ^ p) : Bijective f := by
  sorry -- f is étale and a universal homeomorphism

/-- Étale over perfect is perfect: Newton's method with derivative invertible. -/
lemma perfectRing_of_etale [Algebra.Etale C D] [PerfectRing C p] (hp : (p : C) = 0) :
    PerfectRing D p := by
  sorry -- relative Frobenius D ⊗_{C,Frob} C → D is bijective

end Etale

end New.Variety
