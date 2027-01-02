import Lib.General.Algebra.AbsIntegrallyClosed

/-!
# Polynomials in several variables: interpolation, high-order zeros, tangent vectors

Model: a polynomial is its coefficient table; order of vanishing is read from Taylor coefficients;
interpolation uses explicit Lagrange products; tangent spaces are cut out by the matrix of
relations among the generators of the ideal of a point.
-/

open MvPolynomial

/-- Mixed partial derivatives commute. -/
lemma New.pderiv_comm {σ A : Type*} [CommRing A] (a b : σ) (p : MvPolynomial σ A) :
    (p.pderiv b).pderiv a = (p.pderiv a).pderiv b := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    classical
    simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, apply_ite]
    split_ifs <;> ring

section PolynomialSpan

open Set

/-- Each new variable `X i` joins the factor whose variable set contains `i`. -/
lemma New.mem_rename_range_mul {ι κ κ' : Type*} (p : κ → ι) (q : κ' → ι)
    (h_cover : ∀ i : ι, i ∈ range p ∪ range q) (P : MvPolynomial ι ℂ) :
    P ∈ (rename p).range.toSubmodule * (rename (R := ℂ) q).range.toSubmodule := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : (C c : MvPolynomial ι ℂ) * 1 ∈
        (rename p).range.toSubmodule * (rename (R := ℂ) q).range.toSubmodule :=
      Submodule.mul_mem_mul ⟨C c, by simp⟩ ⟨1, map_one _⟩
    rwa [mul_one] at h
  | add P Q hP hQ => exact add_mem hP hQ
  | mul_X P i hP =>
    refine Submodule.mul_induction_on
      (C := fun x ↦ x * X i ∈ (rename p).range.toSubmodule * (rename (R := ℂ) q).range.toSubmodule)
      hP (fun a ha b hb ↦ ?_) fun x y hx hy ↦ by rw [add_mul]; exact add_mem hx hy
    rcases h_cover i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [mul_right_comm]
      exact Submodule.mul_mem_mul (Subalgebra.mul_mem _ ha ⟨X k, rename_X _ _⟩) hb
    · rw [mul_assoc]
      exact Submodule.mul_mem_mul ha (Subalgebra.mul_mem _ hb ⟨X k, rename_X _ _⟩)

end PolynomialSpan

section ZerosCostDegree

open Finset Finsupp Submodule Ideal

/-- Vanishing to order `d` kills all Taylor coefficients of degree `< d`. -/
lemma New.coeff_translate_eq_zero_of_mem_vanishingIdeal_pow {K ι : Type} [Field K] [Fintype ι]
    {w : ι → K} {d : ℕ} {p : MvPolynomial ι K} (hp : p ∈ vanishingIdeal K {w} ^ d) {γ : ι →₀ ℕ}
    (hγ : γ.degree < d) : (bind₁ (X + C ∘ w) p).coeff γ = 0 := by
  have value (q : MvPolynomial ι K) : constantCoeff (bind₁ (X + C ∘ w) q) = eval w q := by
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a i ha => simp [ha]
  have first : (vanishingIdeal K {w}).map (bind₁ (X + C ∘ w)) ≤ idealOfVars ι K := by
    refine Ideal.map_le_iff_le_comap.2 fun q hq ↦ ?_
    have h0 : eval w q = 0 := by
      simpa using (mem_vanishingIdeal_iff.1 hq) w (Set.mem_singleton w)
    rw [Ideal.mem_comap, ← pow_one (idealOfVars ι K), mem_pow_idealOfVars_iff']
    intro x hx
    have hx0 : x = 0 := (degree_eq_zero_iff x).1 (by omega)
    rw [hx0, ← constantCoeff_eq, value, h0]
  have h := Ideal.mem_map_of_mem (bind₁ (X + C ∘ w)) hp
  rw [Ideal.map_pow] at h
  exact (mem_pow_idealOfVars_iff' d _).1 (Ideal.pow_right_mono first d h) γ hγ

lemma New.bind₁_monomial_mem_vanishingIdeal_pow {K ι : Type} [Field K] [Fintype ι] {w : ι → K}
    {φ : ι → MvPolynomial ι K} (hφ : ∀ u : ι, eval w (φ u) = 0) {d : ℕ} {γ : ι →₀ ℕ}
    (hγ : d ≤ γ.degree) : bind₁ φ (monomial γ 1) ∈ vanishingIdeal K {w} ^ d := by
  have h1 : ∀ u, φ u ∈ vanishingIdeal K {w} := fun u ↦
    (mem_vanishingIdeal_iff).2 fun x hx ↦ by
      rw [Set.mem_singleton_iff.1 hx]; exact hφ u
  rw [bind₁_monomial, map_one, one_mul]
  refine Ideal.pow_le_pow_right (show d ≤ ∑ u ∈ γ.support, γ u from
    hγ.trans_eq (Finsupp.degree_apply γ)) ?_
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun u _ ↦ Ideal.pow_mem_pow (h1 u) _

/-- Hermite interpolation. With the Lagrange product `L_t` (value `1` at `z t`, order `d` at the
other points), `E_t = 1 - (1 - L_t)^d` is `1` to order `d` at `z t` and `0` to order `d` elsewhere. -/
lemma New.exists_forall_coeff_translate_eq {K ι S : Type} [Field K] [Fintype ι] [Fintype S]
    {z : S → ι → K} (hz_inj : z.Injective) {d : ℕ} {Γ : Finset (ι →₀ ℕ)}
    (hΓ : ∀ γ ∈ Γ, γ.degree < d) (y : S × Γ → K) :
    ∃ p : MvPolynomial ι K, ∀ (t : S) (γ : Γ), (bind₁ (X + C ∘ z t) p).coeff γ = y (t, γ) := by
  classical
  have sep (t : S) (s : {s : S // s ≠ t}) : ∃ u, z t u ≠ z s.1 u :=
    Function.ne_iff.1 (hz_inj.ne s.2.symm)
  choose u hu using sep
  have memv (s : S) (a : MvPolynomial ι K) (ha : eval (z s) a = 0) :
      a ∈ vanishingIdeal K {z s} :=
    mem_vanishingIdeal_iff.2 fun x hx ↦ by
      rw [Set.mem_singleton_iff.1 hx]; simpa using ha
  let ℓ (t : S) (s : {s : S // s ≠ t}) : MvPolynomial ι K :=
    C (z t (u t s) - z s.1 (u t s))⁻¹ * (X (u t s) - C (z s.1 (u t s)))
  let L (t : S) : MvPolynomial ι K := ∏ s, ℓ t s ^ d
  let E (t : S) : MvPolynomial ι K := 1 - (1 - L t) ^ d
  have at_self (t : S) : eval (z t) (1 - L t) = 0 := by
    have h (s : {s : S // s ≠ t}) : eval (z t) (ℓ t s) = 1 := by
      simp [ℓ, inv_mul_cancel₀ (sub_ne_zero.2 (hu t s))]
    simp [L, map_prod, h]
  have one_self (t : S) : E t - 1 ∈ vanishingIdeal K {z t} ^ d := by
    have e : E t - 1 = -(1 - L t) ^ d := by simp only [E]; ring
    rw [e]
    exact neg_mem (Ideal.pow_mem_pow (memv t _ (at_self t)) d)
  have zero_other (t s : S) (h : s ≠ t) : E t ∈ vanishingIdeal K {z s} ^ d := by
    have hdvd : L t ∣ E t := by
      have := sub_dvd_pow_sub_pow 1 (1 - L t) d
      rwa [one_pow, sub_sub_cancel] at this
    refine Ideal.mem_of_dvd _ hdvd (Ideal.mem_of_dvd _
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨s, h⟩)) (Ideal.pow_mem_pow (memv s _ ?_) d))
    simp [ℓ]
  let q (t : S) : MvPolynomial ι K := bind₁ (X + C ∘ (-z t)) (∑ γ : Γ, monomial γ.1 (y (t, γ)))
  have back (t : S) (r : MvPolynomial ι K) :
      bind₁ (X + C ∘ z t) (bind₁ (X + C ∘ (-z t)) r) = r := by
    have h : (fun i ↦ bind₁ (X + C ∘ z t) ((X + C ∘ (-z t) : ι → MvPolynomial ι K) i)) = X := by
      funext i; simp
    rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]
  refine ⟨∑ s, E s * q s, fun t γ ↦ ?_⟩
  have hsub : (∑ s, E s * q s) - q t ∈ vanishingIdeal K {z t} ^ d := by
    have e : (∑ s, E s * q s) - q t = ∑ s, (E s - if s = t then 1 else 0) * q s := by
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
    rw [e]
    refine sum_mem fun s _ ↦ Ideal.mul_mem_right _ _ ?_
    split_ifs with h
    · subst h; exact one_self s
    · rw [sub_zero]; exact zero_other s t (Ne.symm h)
  have h := New.coeff_translate_eq_zero_of_mem_vanishingIdeal_pow hsub (hΓ γ.1 γ.2)
  rw [map_sub, coeff_sub, sub_eq_zero] at h
  rw [h]
  simp only [q, back, coeff_sum, coeff_monomial]
  rw [Finset.sum_eq_single γ (fun b _ hb ↦ if_neg fun e ↦ hb (Subtype.ext e))
    fun hn ↦ absurd (Finset.mem_univ γ) hn, if_pos rfl]

lemma New.mem_of_forall_monomial_mem {K ι : Type} [Field K] {N : Submodule K (MvPolynomial ι K)}
    {p : MvPolynomial ι K} (h_monomial : ∀ α ∈ p.support, monomial α 1 ∈ N) : p ∈ N := by
  rw [p.as_sum]
  refine N.sum_mem fun α hα ↦ ?_
  have : monomial α (p.coeff α) = p.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this]; exact N.smul_mem _ (h_monomial α hα)

/-- Induction on weighted degree is legitimate: a descending chain would contradict Dickson. -/
lemma New.wellFounded_lt_of_monotone_finsupp {ι : Type} [Fintype ι] {c : (ι →₀ ℕ) → ℝ}
    (hc : Monotone c) : WellFounded fun α β : ι →₀ ℕ ↦ c α < c β := by
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ ↦ ?_⟩
  have anti : StrictAnti fun n ↦ c (f n) := strictAnti_nat_of_succ_lt hf
  obtain ⟨m, n, hmn, hle⟩ := (wellQuasiOrdered_le : WellQuasiOrdered
    ((· ≤ ·) : (ι →₀ ℕ) → (ι →₀ ℕ) → Prop)) f
  exact absurd (hc hle) (not_le.2 (anti hmn))

/-- Division by the leading powers `X_u^{κ_u}`: replace one such power by `ψ_u + g_u`, where
`ψ_u = X_u^{κ_u} - g_u`; both new terms have smaller weight in `α`. -/
lemma New.monomial_mul_bind₁_mem_of_weight_le {K ι : Type} [Field K] [Fintype ι] {κ : ι → ℕ}
    (hκ : ∀ u : ι, 0 < κ u) {g : ι → MvPolynomial ι K}
    (hg : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    {N : Submodule K (MvPolynomial ι K)} {r : ℝ}
    (hN : ∀ α γ : ι →₀ ℕ, (∀ u : ι, α u < κ u) →
      γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r →
      monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1) ∈ N)
    (α γ : ι →₀ ℕ) (h_le : γ.degree + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α ≤ r) :
    monomial α 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1) ∈ N := by
  classical
  have mono : Monotone fun α : ι →₀ ℕ ↦ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α := by
    intro a b hab
    have e : b = a + (b - a) := (add_tsub_cancel_of_le hab).symm
    change weight _ a ≤ weight _ b
    rw [e, map_add]
    refine le_add_of_nonneg_right ?_
    rw [weight_apply]
    exact Finset.sum_nonneg fun u _ ↦ nsmul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
  induction α using (New.wellFounded_lt_of_monotone_finsupp mono).induction generalizing γ with
  | _ α ih =>
    by_cases hα : ∀ u : ι, α u < κ u
    · exact hN α γ hα h_le
    push Not at hα
    obtain ⟨u, hu⟩ := hα
    obtain ⟨β, rfl⟩ : ∃ β, α = single u (κ u) + β :=
      ⟨α - single u (κ u), (add_tsub_cancel_of_le (single_le_iff.2 hu)).symm⟩
    have hw : weight (fun u : ι ↦ (κ u : ℝ))⁻¹ (single u (κ u) + β)
        = 1 + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ β := by
      rw [map_add, weight_single, Pi.inv_apply, nsmul_eq_mul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.2 (hκ u).ne')]
    rw [hw] at h_le
    have split : monomial (single u (κ u) + β) (1 : K)
          * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1)
        = monomial β 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial (single u 1 + γ) 1)
          + g u * (monomial β 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1)) := by
      simp only [monomial_single_add, map_mul, pow_one, bind₁_X_right]
      ring
    rw [split]
    refine add_mem (ih β (by rw [hw]; linarith) _ ?_) ?_
    · rw [map_add, degree_single]
      push_cast
      linarith
    rw [(g u).as_sum, Finset.sum_mul]
    refine sum_mem fun δ hδ ↦ ?_
    have e : monomial δ ((g u).coeff δ)
          * (monomial β 1 * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1))
        = (g u).coeff δ • (monomial (δ + β) 1
          * bind₁ (fun u : ι ↦ X u ^ κ u - g u) (monomial γ 1)) := by
      rw [← smul_mul_assoc, smul_monomial, ← mul_assoc, monomial_mul, smul_eq_mul, mul_one]
    rw [e]
    have hlt : weight (fun u : ι ↦ (κ u : ℝ))⁻¹ (δ + β)
        < 1 + weight (fun u : ι ↦ (κ u : ℝ))⁻¹ β := by
      rw [map_add]; linarith [hg u δ hδ]
    exact N.smul_mem _ (ih _ (by rw [hw]; exact hlt) γ (by linarith))

/-- Schwarz-type lemma: a nonzero polynomial with `d`-fold zeros at enough points has weighted
degree `≥ d`. The square matrix "Taylor coefficients of `X^α ψ^γ` at the points" is surjective,
hence invertible. -/
theorem New.exists_le_weight_of_mem_vanishingIdeal_pow {K ι S : Type} [Field K] [Fintype ι]
    [Fintype S] (κ : ι → ℕ) (hκ : ∀ u : ι, 0 < κ u) (z : S → ι → K) (hz_inj : z.Injective)
    (h_card : ∏ u : ι, κ u ≤ Fintype.card S) (g : ι → MvPolynomial ι K)
    (hg_cost : ∀ u : ι, ∀ α ∈ (g u).support, weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α < 1)
    (hg_eval : ∀ (u : ι) (t : S), eval (z t) (g u) = z t u ^ κ u)
    (d : ℕ) (f : MvPolynomial ι K) (hf_ne : f ≠ 0) (hf : ∀ t : S, f ∈ vanishingIdeal K {z t} ^ d) :
    ∃ α ∈ f.support, (d : ℝ) ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α := by
  classical
  by_contra! low
  let ψ : ι → MvPolynomial ι K := fun u ↦ X u ^ κ u - g u
  let Γ : Finset (ι →₀ ℕ) := (finite_of_degree_lt (σ := ι) d).toFinset
  have memΓ (γ : ι →₀ ℕ) : γ ∈ Γ ↔ γ.degree < d := Set.Finite.mem_toFinset _
  let Box : Finset (ι →₀ ℕ) := Finset.univ.finsupp fun u ↦ Finset.range (κ u)
  have memBox (α : ι →₀ ℕ) : α ∈ Box ↔ ∀ u, α u < κ u := by
    simp [Box, Finset.mem_finsupp_iff]
  let v : Box × Γ → MvPolynomial ι K := fun i ↦ monomial i.1.1 1 * bind₁ ψ (monomial i.2.1 1)
  let V := Fintype.linearCombination K v
  -- the jet map: all Taylor coefficients of order `< d` at all points
  let J : MvPolynomial ι K →ₗ[K] (S × Γ → K) :=
    LinearMap.pi fun i ↦ lcoeff K i.2.1 ∘ₗ (bind₁ (X + C ∘ z i.1)).toLinearMap
  have jet_zero {q : MvPolynomial ι K} (hq : ∀ t, q ∈ vanishingIdeal K {z t} ^ d) : J q = 0 :=
    funext fun i ↦ New.coeff_translate_eq_zero_of_mem_vanishingIdeal_pow (hq i.1)
      ((memΓ _).1 i.2.2)
  have high (α γ : ι →₀ ℕ) (hγ : d ≤ γ.degree) :
      J (monomial α 1 * bind₁ ψ (monomial γ 1)) = 0 :=
    jet_zero fun t ↦ Ideal.mul_mem_left _ _
      (New.bind₁_monomial_mem_vanishingIdeal_pow (fun u ↦ by simp [ψ, hg_eval]) hγ)
  have vmem (α γ : ι →₀ ℕ) (hα : ∀ u, α u < κ u) (hγ : γ.degree < d) :
      monomial α 1 * bind₁ ψ (monomial γ 1) ∈ LinearMap.range V :=
    ⟨Pi.single (⟨α, (memBox α).2 hα⟩, ⟨γ, (memΓ γ).2 hγ⟩) 1, by
      simp [V, v, Fintype.linearCombination_apply_single]⟩
  have surj : Function.Surjective (J ∘ₗ V) := by
    intro w
    obtain ⟨p, hp⟩ := New.exists_forall_coeff_translate_eq hz_inj (d := d) (Γ := Γ)
      (fun γ h ↦ (memΓ γ).1 h) w
    have hp' : J p = w := funext fun i ↦ hp i.1 i.2
    have all : p ∈ Submodule.comap J (LinearMap.range (J ∘ₗ V)) := by
      refine New.mem_of_forall_monomial_mem fun α _ ↦ ?_
      have key := New.monomial_mul_bind₁_mem_of_weight_le hκ hg_cost
        (N := Submodule.comap J (LinearMap.range (J ∘ₗ V)))
        (r := weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α) (fun β γ hβ _ ↦ ?_) α 0 (by simp)
      · simpa using key
      change J (monomial β 1 * bind₁ ψ (monomial γ 1)) ∈ LinearMap.range (J ∘ₗ V)
      rcases lt_or_ge γ.degree d with hγ | hγ
      · obtain ⟨c, hc⟩ := vmem β γ hβ hγ
        exact ⟨c, by rw [LinearMap.comp_apply, hc]⟩
      · rw [high β γ hγ]; exact zero_mem _
    obtain ⟨c, hc⟩ := all
    exact ⟨c, hc.trans hp'⟩
  have inj : Function.Injective (J ∘ₗ V) := by
    have hcard : Fintype.card Box = ∏ u, κ u := by
      rw [Fintype.card_coe]
      simp [Box, Finset.card_finsupp]
    have h1 := LinearMap.finrank_le_finrank_of_surjective surj
    have h2 : Module.finrank K (Box × Γ → K) = Module.finrank K (S × Γ → K) := by
      refine le_antisymm ?_ h1
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, hcard]
      exact Nat.mul_le_mul_right _ h_card
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h2).2 surj
  -- a polynomial of low weight is a combination of the `v i`, and its jets vanish
  have fV : f ∈ LinearMap.range V := by
    refine New.mem_of_forall_monomial_mem fun α hα ↦ ?_
    have key := New.monomial_mul_bind₁_mem_of_weight_le hκ hg_cost (N := LinearMap.range V)
      (r := weight (fun u : ι ↦ (κ u : ℝ))⁻¹ α) (fun β γ hβ hle ↦ ?_) α 0 (by simp)
    · simpa using key
    have h0 : 0 ≤ weight (fun u : ι ↦ (κ u : ℝ))⁻¹ β := by
      rw [weight_apply]
      exact Finset.sum_nonneg fun u _ ↦ nsmul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) _
    have : (γ.degree : ℝ) < d := by linarith [low α hα]
    exact vmem β γ hβ (by exact_mod_cast this)
  obtain ⟨c, hc⟩ := fV
  have hc0 : c = 0 := inj (by rw [LinearMap.comp_apply, hc, map_zero, jet_zero hf])
  exact hf_ne (by rw [← hc, hc0, map_zero])

end ZerosCostDegree

section Homogenization

/-- Pad each homogeneous piece with a power of the linear form `F`, which is `1` mod `F - 1`. -/
lemma New.exists_isHomogeneous_sub_one_dvd_sub {ι R : Type*} {N : ℕ} [CommRing R]
    {F : MvPolynomial ι R} (hF : F.IsHomogeneous 1) (P : MvPolynomial ι R)
    (hP : P.totalDegree ≤ N) :
    ∃ G : MvPolynomial ι R, G.IsHomogeneous N ∧ F - 1 ∣ G - P := by
  refine ⟨∑ k ∈ Finset.range (P.totalDegree + 1), homogeneousComponent k P * F ^ (N - k),
    IsHomogeneous.sum _ _ _ fun k hk ↦ ?_, ?_⟩
  · have hk' : k ≤ N := (Finset.mem_range_succ_iff.1 hk).trans hP
    have := (homogeneousComponent_isHomogeneous k P).mul (hF.pow (N - k))
    rwa [one_mul, Nat.add_sub_cancel' hk'] at this
  · conv_rhs => arg 2; rw [← sum_homogeneousComponent P]
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun k _ ↦ ?_
    have h := sub_dvd_pow_sub_pow F 1 (N - k)
    rw [one_pow] at h
    rw [← mul_sub_one]
    exact h.mul_left _

lemma New.exists_homogenization {ι R : Type*} {N : ℕ} [CommRing R] {F : MvPolynomial ι R}
    (hF : F.IsHomogeneous 1) (P : MvPolynomial ι R) (hP : P.totalDegree ≤ N) :
    ∃ G : MvPolynomial ι R, G.IsHomogeneous N ∧
      ∀ {A : Type} [CommRing A] [Algebra R A] (φ : MvPolynomial ι R →ₐ[R] A),
        φ F = 1 → φ G = φ P := by
  obtain ⟨G, hG, c, hc⟩ := New.exists_isHomogeneous_sub_one_dvd_sub hF P hP
  refine ⟨G, hG, fun φ h ↦ sub_eq_zero.1 ?_⟩
  rw [← map_sub, hc, map_mul, map_sub, h, map_one, sub_self, zero_mul]

end Homogenization

section Nullstellensatz

/-- Weak Nullstellensatz: modulo a maximal ideal the residue field is finite over `k`, hence equal
to `k`; the classes of the coordinates are a solution. -/
lemma New.nullstellensatz_exists_le_ker {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] {J : Ideal A} (hJ : J ≠ ⊤) :
    ∃ φ : A →ₐ[k] k, J ≤ RingHom.ker φ := by
  obtain ⟨m, hm, hJm⟩ := J.exists_le_maximal hJ
  have := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let e : k ≃ₐ[k] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ m))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  refine ⟨e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k m), fun a ha ↦ ?_⟩
  change e.symm (Ideal.Quotient.mk m a) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (hJm ha), map_zero]

end Nullstellensatz

section TangentNakayama

open DualNumber

/-- If the only first-order deformation of a solution `x` inside `V(I)` is trivial, then `I` agrees
with the ideal of the point near it. With generators `g_j` of `ker x`, look at the rows `c(o)` of
the relations `∑ c_j g_j ∈ I`: if they span `kⁿ`, Cramer's rule finishes; if not, a functional
vanishing on them is a nonzero tangent vector. -/
lemma New.exists_mem_colon_of_tangent {V S k : Type*} [CommRing V] [CommRing S] [Algebra V S]
    [Algebra.FiniteType V S] [Field k] [Algebra V k] {x : S →ₐ[V] V} {o : S →ₐ[V] k}
    (ho : (Algebra.ofId V k).comp x = o) {I : Ideal S} (hI : I ≤ RingHom.ker x)
    (h_tan : ∀ w : S →ₐ[V] k[ε], (∀ s : S, (w s).fst = o s) → I ≤ RingHom.ker w →
      ∀ s : S, (w s).snd = 0) :
    ∃ b ∈ I.colon (RingHom.ker x), o b ≠ 0 := by
  classical
  have o_eq (s : S) : o s = algebraMap V k (x s) := by rw [← ho]; rfl
  obtain ⟨G, hG⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra V S).FG)
  let g : G → S := fun j ↦ (j : S) - algebraMap V S (x j)
  have gen (s : S) : s - algebraMap V S (x s) ∈ Ideal.span (Set.range g) := by
    have hs : s ∈ Algebra.adjoin V (G : Set S) := by rw [hG]; exact Algebra.mem_top
    induction hs using Algebra.adjoin_induction with
    | mem a ha => exact Ideal.subset_span ⟨⟨a, ha⟩, rfl⟩
    | algebraMap r => simp
    | add a b _ _ ha hb =>
      rw [map_add, map_add, add_sub_add_comm]; exact add_mem ha hb
    | mul a b _ _ ha hb =>
      have e : a * b - algebraMap V S (x (a * b))
          = a * (b - algebraMap V S (x b)) + algebraMap V S (x b) * (a - algebraMap V S (x a)) := by
        rw [map_mul, map_mul]; ring
      rw [e]
      exact add_mem (Ideal.mul_mem_left _ _ hb) (Ideal.mul_mem_left _ _ ha)
  let Rel : Set (G → S) := {c | ∑ j, c j * g j ∈ I}
  let ev : (G → S) → (G → k) := fun c j ↦ o (c j)
  by_cases htop : Submodule.span k (ev '' Rel) = ⊤
  · obtain ⟨B, hB, hspan, hind⟩ := exists_linearIndependent k (ev '' Rel)
    let basis : Module.Basis B k (G → k) :=
      Module.Basis.mk hind (by rw [Subtype.range_coe, hspan, htop])
    let idx : G ≃ B := (Pi.basisFun k G).indexEquiv basis
    choose c hc hcev using fun j : G ↦ hB (idx j).2
    let M : Matrix G G S := Matrix.of c
    have det_ne : o M.det ≠ 0 := by
      have rows : LinearIndependent k (M.map o).row := by
        have e : (M.map o).row = (Subtype.val : B → G → k) ∘ idx := funext fun j ↦ hcev j
        rw [e]; exact hind.comp _ idx.injective
      have hu := (Matrix.isUnit_iff_isUnit_det _).1
        (Matrix.linearIndependent_rows_iff_isUnit.1 rows)
      have e : (M.map o).det = o M.det := (RingHom.map_det o.toRingHom M).symm
      exact e ▸ hu.ne_zero
    have cramer (i : G) : M.det * g i ∈ I := by
      have e : M.adjugate.mulVec (M.mulVec g) = M.det • g := by
        rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h : M.adjugate.mulVec (M.mulVec g) i ∈ I :=
        sum_mem fun j _ ↦ Ideal.mul_mem_left _ _ (hc j)
      rwa [e] at h
    refine ⟨M.det, Submodule.mem_colon.2 fun r hr ↦ ?_, det_ne⟩
    have hle : Ideal.span (Set.range g) ≤ Submodule.comap (LinearMap.mulLeft S M.det) I :=
      Ideal.span_le.2 (Set.range_subset_iff.2 cramer)
    have hr' : r ∈ Ideal.span (Set.range g) := by
      have h0 : x r = 0 := hr
      simpa [h0] using gen r
    exact hle hr'
  · exfalso
    obtain ⟨lam, hlam, hker⟩ :=
      Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 htop)
    have vanish (c : G → S) (hc : c ∈ Rel) : lam (ev c) = 0 :=
      hker (Submodule.subset_span ⟨c, hc, rfl⟩)
    choose c hc using fun s ↦ Ideal.mem_span_range_iff_exists_fun.1 (gen s)
    let D : S → k := fun s ↦ lam (ev (c s))
    -- `D s` does not depend on the chosen coefficients
    have Deq (s : S) (a : G → S) (ha : ∑ j, a j * g j = s - algebraMap V S (x s)) :
        D s = lam (ev a) := by
      have h : a - c s ∈ Rel := by
        change ∑ j, (a - c s) j * g j ∈ I
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, ha, hc, sub_self, zero_mem]
      have e : ev (a - c s) = ev a - ev (c s) := funext fun j ↦ map_sub o _ _
      have := vanish _ h
      rw [e, map_sub, sub_eq_zero] at this
      exact this.symm
    have Dadd (s t : S) : D (s + t) = D s + D t := by
      have e : ev (c s + c t) = ev (c s) + ev (c t) := funext fun j ↦ map_add o _ _
      rw [Deq (s + t) (c s + c t) (by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hc, map_add, add_sub_add_comm]),
        e, map_add]
    have Dconst (r : V) : D (algebraMap V S r) = 0 := by
      have e : ev (0 : G → S) = 0 := funext fun j ↦ map_zero o
      rw [Deq _ 0 (by simp), e, map_zero]
    have Dmul (s t : S) : D (s * t) = o s * D t + o t * D s := by
      have e : ev (s • c t + algebraMap V S (x t) • c s)
          = o s • ev (c t) + o t • ev (c s) := by
        funext j
        simp [ev, o_eq, Algebra.smul_def]
      have h : ∑ j, (s • c t + algebraMap V S (x t) • c s) j * g j
          = s * t - algebraMap V S (x (s * t)) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
          Finset.sum_add_distrib, ← Finset.mul_sum, hc, map_mul]
        ring
      rw [Deq _ _ h, e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    let w : S →ₐ[V] k[ε] :=
      { toFun := fun s ↦ TrivSqZeroExt.inl (o s) + TrivSqZeroExt.inr (D s)
        map_one' := by
          have h : D 1 = 0 := by rw [← map_one (algebraMap V S)]; exact Dconst 1
          ext <;> simp [h]
        map_mul' := fun s t ↦ by
          ext <;> simp [Dmul, mul_comm (o t)]
        map_zero' := by
          have h : D 0 = 0 := by rw [← map_zero (algebraMap V S)]; exact Dconst 0
          ext <;> simp [h]
        map_add' := fun s t ↦ by ext <;> simp [Dadd]
        commutes' := fun r ↦ by
          rw [Dconst, o.commutes, TrivSqZeroExt.inr_zero, add_zero,
            TrivSqZeroExt.algebraMap_eq_inl'] }
    have w_fst (s : S) : (w s).fst = o s := by simp [w]
    have w_snd (s : S) : (w s).snd = D s := by simp [w]
    have w_ker : I ≤ RingHom.ker w := fun s hs ↦ by
      have hx : x s = 0 := hI hs
      have hD : D s = 0 := by
        refine vanish (c s) ?_
        change ∑ j, c s j * g j ∈ I
        rwa [hc, hx, map_zero, sub_zero]
      rw [RingHom.mem_ker]
      refine TrivSqZeroExt.ext ?_ ?_
      · rw [w_fst, o_eq, hx, map_zero, TrivSqZeroExt.fst_zero]
      · rw [w_snd, hD, TrivSqZeroExt.snd_zero]
    have D0 (s : S) : D s = 0 := by rw [← w_snd]; exact h_tan w w_fst w_ker s
    refine hlam (LinearMap.pi_ext fun j a ↦ ?_)
    have h1 : lam (Pi.single j 1) = 0 := by
      have e : ev (Pi.single j 1) = Pi.single j 1 := funext fun i ↦ by
        simp [ev, Pi.single_apply, apply_ite o]
      rw [← e, ← Deq (j : S) (Pi.single j 1) (by simp [Pi.single_apply, g]), D0]
    have e : (Pi.single j a : G → k) = a • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [e, map_smul, h1, smul_zero, LinearMap.zero_apply]

end TangentNakayama

section MultivariateHensel

open IsLocalRing

/-- One-variable case. With `x = c₀/w` the equation `x = P(x)` becomes the monic equation
`wⁿ + (c₁ - 1) wⁿ⁻¹ + ∑_{k≥2} c_k c₀^{k-1} wⁿ⁻ᵏ = 0`; its roots sum to `1 - c₁`, a unit, so one
of them is a unit. -/
lemma New.Variety.IsAbsIntegrallyClosedLocal.univariate_hensel {A : Type*} [CommRing A]
    [IsDomain A] [IsLocalRing A] [New.Variety.IsAbsIntegrallyClosed A] (P : Polynomial A)
    (hP : ∀ k, P.coeff k ∈ maximalIdeal A) : ∃ x : A, x = P.eval x := by
  classical
  set n := P.natDegree + 1 with hn
  let Low : Polynomial A := Polynomial.C (P.coeff 1 - 1) * Polynomial.X ^ (n - 1)
    + ∑ k ∈ Finset.Ico 2 (n + 1),
        Polynomial.C (P.coeff k * P.coeff 0 ^ (k - 1)) * Polynomial.X ^ (n - k)
  set Q : Polynomial A := Polynomial.X ^ n + Low with hQ
  have hLow : Low.degree < n := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast (by omega : n - 1 < n))
    · refine (Polynomial.degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun k hk ↦ ?_)
      have := Finset.mem_Ico.1 hk
      exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.2 (show n - k < n by omega))
  have Qmonic : Q.Monic := Polynomial.monic_X_pow_add hLow
  have Qdeg : Q.natDegree = n := by
    refine Polynomial.natDegree_eq_of_degree_eq_some ?_
    rw [hQ, Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow]
  obtain ⟨a, ha⟩ := New.Variety.IsAbsIntegrallyClosed.exists_eq_prod n Q Qmonic Qdeg
  have unit_root : ∃ i, a i ∉ maximalIdeal A := by
    by_contra! h
    have h1 : Q.map (residue A) = Polynomial.X ^ n := by
      rw [ha, Polynomial.map_prod]
      have e (i : Fin n) : (Polynomial.X - Polynomial.C (a i)).map (residue A) = Polynomial.X := by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          (residue_eq_zero_iff _).2 (h i), Polynomial.C_0, sub_zero]
      simp [e]
    have h2 : Q.coeff (n - 1) = P.coeff 1 - 1 := by
      have hsum : ∑ k ∈ Finset.Ico 2 (n + 1), (Polynomial.C (P.coeff k * P.coeff 0 ^ (k - 1))
          * Polynomial.X ^ (n - k)).coeff (n - 1) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have := Finset.mem_Ico.1 hk
        rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
      rw [hQ, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
        Polynomial.coeff_add, Polynomial.finsetSum_coeff, hsum, add_zero,
        Polynomial.coeff_C_mul_X_pow, if_pos rfl]
    have h3 := congrArg (fun R ↦ R.coeff (n - 1)) h1
    simp only [Polynomial.coeff_map, h2, Polynomial.coeff_X_pow, if_neg (by omega : n - 1 ≠ n),
      map_sub, map_one, (residue_eq_zero_iff _).2 (hP 1), zero_sub, neg_eq_zero] at h3
    exact one_ne_zero h3
  obtain ⟨i, hi⟩ := unit_root
  obtain ⟨w, hw⟩ : IsUnit (a i) := by
    by_contra h
    exact hi ((mem_maximalIdeal _).2 h)
  have root : Q.eval (w : A) = 0 := by
    rw [ha, Polynomial.eval_prod, hw]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  set y : A := ↑w⁻¹ with hy
  have wy : (w : A) * y = 1 := w.mul_inv
  have pw (k : ℕ) (hk : k ≤ n) : (w : A) ^ (n - k) * y ^ n = y ^ k := by
    calc (w : A) ^ (n - k) * y ^ n = ((w : A) * y) ^ (n - k) * y ^ k := by
          rw [mul_pow, mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
      _ = y ^ k := by rw [wy, one_pow, one_mul]
  refine ⟨P.coeff 0 * y, ?_⟩
  have expand : P.eval (P.coeff 0 * y) = P.coeff 0 + P.coeff 1 * (P.coeff 0 * y)
      + ∑ k ∈ Finset.Ico 2 (n + 1), P.coeff k * (P.coeff 0 * y) ^ k := by
    rw [Polynomial.eval_eq_sum_range' (n := n + 1) (by omega),
      ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ n + 1),
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one, pow_one]
  have scaled : P.coeff 0 * y ^ n * Q.eval (w : A)
      = P.coeff 0 + (P.coeff 1 - 1) * (P.coeff 0 * y)
        + ∑ k ∈ Finset.Ico 2 (n + 1), P.coeff k * (P.coeff 0 * y) ^ k := by
    have t0 : P.coeff 0 * y ^ n * (w : A) ^ n = P.coeff 0 := by
      rw [mul_assoc, ← mul_pow, mul_comm y, wy, one_pow, mul_one]
    have t1 : P.coeff 0 * y ^ n * ((P.coeff 1 - 1) * (w : A) ^ (n - 1))
        = (P.coeff 1 - 1) * (P.coeff 0 * y) := by
      have h := pw 1 (by omega)
      rw [pow_one] at h
      linear_combination (P.coeff 0 * (P.coeff 1 - 1)) * h
    have t2 : P.coeff 0 * y ^ n * (∑ k ∈ Finset.Ico 2 (n + 1),
          P.coeff k * P.coeff 0 ^ (k - 1) * (w : A) ^ (n - k))
        = ∑ k ∈ Finset.Ico 2 (n + 1), P.coeff k * (P.coeff 0 * y) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' := Finset.mem_Ico.1 hk
      have hc : P.coeff 0 ^ (k - 1) * P.coeff 0 = P.coeff 0 ^ k :=
        pow_sub_one_mul (by omega) _
      rw [mul_pow, ← hc, ← pw k (by omega)]
      ring
    have ev : Q.eval (w : A) = (w : A) ^ n + ((P.coeff 1 - 1) * (w : A) ^ (n - 1)
        + ∑ k ∈ Finset.Ico 2 (n + 1),
            P.coeff k * P.coeff 0 ^ (k - 1) * (w : A) ^ (n - k)) := by
      simp [hQ, Low, Polynomial.eval_finsetSum]
    rw [ev, mul_add, mul_add, t0, t1, t2]
    ring
  rw [root, mul_zero] at scaled
  rw [expand]
  linear_combination scaled

/-- Simultaneous fixed points `x = p(x)` for `p` with small coefficients. Proved for at most one
variable. -/
lemma New.Variety.IsAbsIntegrallyClosedLocal.multivariate_hensel {A : Type*} [CommRing A]
    [IsDomain A] [IsLocalRing A] [New.Variety.IsAbsIntegrallyClosed A] {ι : Type} [Fintype ι]
    {p : ι → MvPolynomial ι A} (hp : ∀ (i : ι) (m : ι →₀ ℕ), (p i).coeff m ∈ maximalIdeal A) :
    ∃ x : ι → A, ∀ i : ι, x i = aeval x (p i) := by
  classical
  rcases subsingleton_or_nontrivial ι with h | h
  swap
  · sorry -- two or more variables: needs the Hensel property for finite systems with Jacobian 1 mod m
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨isEmptyElim, isEmptyElim⟩
  set P : Polynomial A := aeval (fun _ : ι ↦ Polynomial.X) (p i₀) with hPdef
  have coeffs (k : ℕ) : P.coeff k ∈ maximalIdeal A := by
    rw [hPdef, (p i₀).as_sum, map_sum, Polynomial.finsetSum_coeff]
    refine sum_mem fun d _ ↦ ?_
    rw [aeval_monomial, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Polynomial.C_eq_algebraMap,
      Polynomial.coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (hp i₀ d)
  obtain ⟨x, hx⟩ := New.Variety.IsAbsIntegrallyClosedLocal.univariate_hensel P coeffs
  have ev : (Polynomial.aeval x).comp (aeval fun _ : ι ↦ (Polynomial.X : Polynomial A))
      = aeval fun _ : ι ↦ x :=
    MvPolynomial.algHom_ext fun _ ↦ by simp
  refine ⟨fun _ ↦ x, fun i ↦ ?_⟩
  rw [Subsingleton.elim i i₀]
  exact hx.trans (DFunLike.congr_fun ev (p i₀))

end MultivariateHensel
