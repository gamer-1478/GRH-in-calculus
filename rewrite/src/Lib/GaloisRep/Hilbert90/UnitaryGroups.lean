import Lib.GaloisRep.Hilbert90.TameActions

/-!
# Hilbert 90 for unitary groups over profinite rings and for finite ideles

Model.
* Square roots are found among polynomials: in `O[X]/Q`, `Q` a characteristic polynomial, the two
  symmetries "apply `τ` to coefficients" and "apply `star`, send `X ↦ X (-w)^k`" commute. A norm
  equation for the second, then one for the first, is solved by the tame theorems.
* Unitary Hilbert 90: split the cocycle in `GL n`, then correct by a fixed orthonormal frame, which
  is such a polynomial in the hermitian matrix.
* Finite ideles: orbit averages are fixed adeles with `r = ∑ b j · A j`; solutions are glued one
  place at a time by taking the larger component.

## Relation to the literature

See `Lib.GaloisRep.Hilbert90.TameActions`. Orthonormal bases of unimodular hermitian lattices in
unramified extensions: Jacobowitz, Amer. J. Math. 84 (1962).
-/

/-!
## Hilbert 90 for unitary groups over profinite rings
-/

section UnitaryHilbert90

open Matrix Polynomial Finset Ideal New.U

namespace New

variable {O n : Type*} [CommRing O] [Fintype n] [DecidableEq n] [StarRing O] {τ : O →+* O} {p : ℕ}

omit [StarRing O] in
/-- A substitution `q ↦ (q.map g).comp s` that preserves `Q` acts on `O[X]/Q`: send the root to
`s` and the constants through `g`. -/
lemma exists_adjoinRoot_map_comp {Q : O[X]} (g : O →+* O) (s : O[X]) (hs : Q ∣ (Q.map g).comp s) :
    ∃ θ : AdjoinRoot Q →+* AdjoinRoot Q, ∀ q : O[X],
      θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q ((q.map g).comp s) := by
  have h_eval (q : O[X]) : q.eval₂ ((AdjoinRoot.of Q).comp g) (AdjoinRoot.mk Q s) =
      AdjoinRoot.mk Q ((q.map g).comp s) := by
    rw [Polynomial.comp, hom_eval₂, eval₂_map]
    rfl
  have h_root : Q.eval₂ ((AdjoinRoot.of Q).comp g) (AdjoinRoot.mk Q s) = 0 := by
    rw [h_eval]
    exact AdjoinRoot.mk_eq_zero.2 hs
  exact ⟨AdjoinRoot.lift _ _ h_root, fun q ↦ (AdjoinRoot.lift_mk h_root q).trans (h_eval q)⟩

omit [StarRing O] in
/-- Homomorphisms out of `O[X]/Q` are determined by the constants and the root. -/
private lemma adjoinRoot_hom_ext {S : Type*} [Semiring S] {Q : O[X]} {f g : AdjoinRoot Q →+* S}
    (h_C : ∀ a : O, f (AdjoinRoot.mk Q (C a)) = g (AdjoinRoot.mk Q (C a)))
    (h_X : f (AdjoinRoot.mk Q X) = g (AdjoinRoot.mk Q X)) : f = g := by
  have h : f.comp (AdjoinRoot.mk Q) = g.comp (AdjoinRoot.mk Q) := Polynomial.ringHom_ext h_C h_X
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  exact RingHom.congr_fun h q

omit [StarRing O] in
/-- At a root `B` of `Q`, the value of `X * (-w) ^ k` is the solution `C` of
`C (1 + m B) ^ k = (-1) ^ k B`. -/
private lemma aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq {A : Type*} [Ring A] [Algebra O A]
    {m : O} {Q a w : O[X]} (hw₀ : a * Q + w * (1 + m • X) = 1) {k : ℕ} (hk : k ≤ 1) {B C : A}
    (hB : Q.aeval B = 0) (hC : C * (1 + m • B) ^ k = (-1) ^ k * B) :
    (X * (-w) ^ k).aeval B = C := by
  have h_inv : (1 + m • B) * aeval B w = 1 := by
    have h := congrArg (aeval B) (show a * Q + (1 + m • X) * w = 1 by rw [mul_comm _ w]; exact hw₀)
    simpa [hB] using h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
  · simpa using hC.symm
  · have hC' : C * (1 + m • B) = -B := by simpa using hC
    rw [map_mul, map_pow, aeval_X, map_neg, pow_one, mul_neg, ← neg_mul, ← hC', mul_assoc, h_inv,
      mul_one]

omit [StarRing O] in
private lemma iterate_mk_eq_mk_map_pow {Q : O[X]} {θ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q (q.map τ)) (i : ℕ) (q : O[X]) :
    θ^[i] (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q (q.map (τ ^ i)) := by
  induction i with
  | zero => simp [RingHom.one_def]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, hθ, Polynomial.map_map, pow_succ', RingHom.mul_def]

omit [StarRing O] in
/-- Tameness passes from `O` to `O[X]/Q` with `τ` acting on the coefficients. -/
private lemma isTameAtLevel_adjoinRoot_of_forall_mk_eq_mk_map {Q : O[X]}
    {θ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q (q.map τ)) {x : O}
    (h_tame : IsTameAtLevel τ p x) : IsTameAtLevel θ p (AdjoinRoot.of Q x) := by
  refine h_tame.of_semiconj (AdjoinRoot.of Q) (fun a ↦ ?_) (RingHom.ext fun z ↦ ?_)
  · rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_C, hθ, Polynomial.map_C]
  · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
    rw [RingHom.coe_pow, iterate_mk_eq_mk_map_pow hθ, h_tame.pow_eq_one, RingHom.one_def,
      Polynomial.map_id]
    rfl

/-- Cayley–Hamilton: `Y⋆ = (X (-w)^k)(Y)` has characteristic polynomial `Q̄`, so `Q` divides
`Q̄ ∘ (X (-w)^k)`. -/
private lemma dvd_map_comp_X_mul_neg_pow_of_charpoly_eq {Y : Matrix n n O} {m : O} {Q a w : O[X]}
    (hQ : Y.charpoly = Q) (hw₀ : a * Q + w * (1 + m • X) = 1) {k : ℕ} (hk : k ≤ 1)
    (hY_rel : Yᴴ * (1 + m • Y) ^ k = (-1) ^ k * Y) :
    Q ∣ (Q.map (starRingEnd O)).comp (X * (-w) ^ k) := by
  have hY : Q.aeval Y = 0 := by rw [← hQ]; exact Y.aeval_self_charpoly
  have h_val : (X * (-w) ^ k).aeval Y = Yᴴ :=
    aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq hw₀ hk hY hY_rel
  have h_char : Yᴴ.charpoly = Q.map (starRingEnd O) := by
    rw [show Yᴴ = (Y.map (starRingEnd O))ᵀ from rfl, charpoly_transpose, charpoly_map, hQ]
  have h := charpoly_dvd_charpoly_aeval_comp (Y := Y) (X * (-w) ^ k)
  rwa [h_val, h_char, hQ] at h

omit [StarRing O] in
/-- `τ` fixes `1 + m X` in `O[X]/Q`, hence also its inverse `w`. -/
private lemma map_inverse_eq {Q w : O[X]} {m : O} (hm : τ m = m)
    {θ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q (q.map τ))
    (hw : AdjoinRoot.mk Q w * (1 + AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X) = 1) :
    θ (AdjoinRoot.mk Q w) = AdjoinRoot.mk Q w := by
  have h := congrArg θ hw
  rw [map_mul, map_add, map_one, map_mul, hθ (C m), hθ X, Polynomial.map_C, Polynomial.map_X,
    hm] at h
  exact left_inv_eq_right_inv h (by rw [mul_comm]; exact hw)

/-- The two symmetries of `O[X]/Q` commute. -/
private lemma commute_of_forall_mk_eq {Q w : O[X]} {m : O} {k : ℕ} (hm : τ m = m)
    (hτ : ∀ x : O, τ (star x) = star (τ x)) {θ ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q (q.map τ))
    (hρ : ∀ q : O[X], ρ (AdjoinRoot.mk Q q) =
      AdjoinRoot.mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : AdjoinRoot.mk Q w * (1 + AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X) = 1) :
    Commute θ ρ := by
  have hθw := map_inverse_eq hm hθ hw
  have hθ_C (a : O) : θ (AdjoinRoot.mk Q (C a)) = AdjoinRoot.mk Q (C (τ a)) := by
    rw [hθ, Polynomial.map_C]
  have hθ_X : θ (AdjoinRoot.mk Q X) = AdjoinRoot.mk Q X := by rw [hθ, Polynomial.map_X]
  have hρ_C (a : O) : ρ (AdjoinRoot.mk Q (C a)) = AdjoinRoot.mk Q (C (star a)) := by
    rw [hρ, Polynomial.map_C, C_comp, starRingEnd_apply]
  have hρ_X : ρ (AdjoinRoot.mk Q X) = AdjoinRoot.mk Q X * (-AdjoinRoot.mk Q w) ^ k := by
    rw [hρ, Polynomial.map_X, X_comp, map_mul, map_pow, map_neg]
  have h : θ.comp ρ = ρ.comp θ := by
    refine adjoinRoot_hom_ext (fun a ↦ ?_) ?_
    · change θ (ρ _) = ρ (θ _)
      rw [hρ_C, hθ_C, hθ_C, hρ_C, hτ]
    · change θ (ρ _) = ρ (θ _)
      rw [hρ_X, hθ_X, map_mul, map_pow, map_neg, hθ_X, hθw, hρ_X]
  exact h

/-- The substitution `X ↦ X (-w)^k` with `star` on coefficients is an involution. -/
private lemma sq_eq_one_of_forall_mk_eq {Q w : O[X]} {m : O} {k : ℕ} (hk : k ≤ 1)
    (hm_star : star m = m) {ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hρ : ∀ q : O[X], ρ (AdjoinRoot.mk Q q) =
      AdjoinRoot.mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : AdjoinRoot.mk Q w * (1 + AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X) = 1) :
    ρ ^ 2 = 1 := by
  have hρ_C (a : O) : ρ (AdjoinRoot.mk Q (C a)) = AdjoinRoot.mk Q (C (star a)) := by
    rw [hρ, Polynomial.map_C, C_comp, starRingEnd_apply]
  have hρ_X : ρ (AdjoinRoot.mk Q X) = AdjoinRoot.mk Q X * (-AdjoinRoot.mk Q w) ^ k := by
    rw [hρ, Polynomial.map_X, X_comp, map_mul, map_pow, map_neg]
  have h : ρ.comp ρ = RingHom.id _ := by
    refine adjoinRoot_hom_ext (fun a ↦ ?_) ?_
    · change ρ (ρ _) = _
      rw [hρ_C, hρ_C, star_star, RingHom.id_apply]
    · change ρ (ρ _) = AdjoinRoot.mk Q X
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
      · rw [hρ_X, pow_zero, mul_one, hρ_X, pow_zero, mul_one]
      · have h1 := congrArg ρ hw
        rw [map_mul, map_add, map_one, map_mul, hρ_C, hm_star, hρ_X, pow_one] at h1
        have h2 : 1 + AdjoinRoot.mk Q (C m) * (AdjoinRoot.mk Q X * -AdjoinRoot.mk Q w) =
            AdjoinRoot.mk Q w := by
          linear_combination (-1 : AdjoinRoot Q) * hw
        rw [h2] at h1
        rw [hρ_X, pow_one, map_mul, map_neg, hρ_X, pow_one]
        linear_combination AdjoinRoot.mk Q X * h1
  rw [sq]
  exact h

/-- In the `θ`-fixed ring `F` of `O[X]/Q` the involution `ρ` is tame at level `m X^(1-k)`, so the
equation `g^(1-k) (1 + m X) ρ g = g^k` is a norm equation (`k = 0`) or Hilbert 90 (`k = 1`). -/
private lemma exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hm_star : star m = m) (hm : τ m = m) {Q w : O[X]} (h_prof : IsProfiniteRing (AdjoinRoot Q))
    {k : ℕ} (hk : k ≤ 1) {θ ρ : AdjoinRoot Q →+* AdjoinRoot Q}
    (hθ : ∀ q : O[X], θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q (q.map τ))
    (hρ : ∀ q : O[X], ρ (AdjoinRoot.mk Q q) =
      AdjoinRoot.mk Q ((q.map (starRingEnd O)).comp (X * (-w) ^ k)))
    (hw : AdjoinRoot.mk Q w * (1 + AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X) = 1)
    (h_comm : Commute θ ρ) (hρ_sq : ρ ^ 2 = 1) :
    ∃ (y : O[X]) (g : AdjoinRoot Q), AdjoinRoot.mk Q (y.map τ) = AdjoinRoot.mk Q y ∧
      g = AdjoinRoot.mk Q (1 + m • (X ^ (1 - k) * y)) ∧ θ g = g ∧ IsUnit g ∧
      g ^ (1 - k) * (1 + AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X) * ρ g = g ^ k := by
  let F : Subring (AdjoinRoot Q) := θ.eqLocus 1
  have h_mem (q : O[X]) (hq : q.map τ = q) : AdjoinRoot.mk Q q ∈ F :=
    (hθ q).trans (congrArg _ hq)
  have h_stable (z : AdjoinRoot Q) (hz : z ∈ F) : ρ z ∈ F :=
    (RingHom.congr_fun h_comm.eq z).trans (congrArg ρ hz)
  let r : F →+* F := ρ.restrict F F h_stable
  -- the constants and the root, as elements of `F`
  let x : F := ⟨AdjoinRoot.mk Q X, h_mem X (Polynomial.map_X τ)⟩
  let μ : F := ⟨AdjoinRoot.mk Q (C m), h_mem (C m) (by rw [Polynomial.map_C, hm])⟩
  let v : F := ⟨AdjoinRoot.mk Q w, map_inverse_eq hm hθ hw⟩
  have hv : v * (1 + μ * x) = 1 := Subtype.ext hw
  have hρ_C (a : O) : ρ (AdjoinRoot.mk Q (C a)) = AdjoinRoot.mk Q (C (star a)) := by
    rw [hρ, Polynomial.map_C, C_comp, starRingEnd_apply]
  have hr_μ : r μ = μ := Subtype.ext <| by
    change ρ (AdjoinRoot.mk Q (C m)) = AdjoinRoot.mk Q (C m)
    rw [hρ_C, hm_star]
  have hr_x : r x = x * (-v) ^ k := Subtype.ext <| by
    change ρ (AdjoinRoot.mk Q X) = AdjoinRoot.mk Q X * (-AdjoinRoot.mk Q w) ^ k
    rw [hρ, Polynomial.map_X, X_comp, map_mul, map_pow, map_neg]
  have hθ_tame : IsTameAtLevel θ p 0 := by
    have h := isTameAtLevel_adjoinRoot_of_forall_mk_eq_mk_map hθ h_tame_zero
    rwa [map_zero] at h
  have hF_prof : IsProfiniteRing F := h_prof.eqLocus hθ_tame
  have hr_tame : IsTameAtLevel r 2 (μ * x ^ (1 - k)) := by
    have hγ_mem : AdjoinRoot.mk Q (C c) ∈ F := h_mem (C c) (by rw [Polynomial.map_C, hc])
    let γ : F := ⟨AdjoinRoot.mk Q (C c), hγ_mem⟩
    have hr_sq : r ^ 2 = 1 := RingHom.ext fun z ↦ Subtype.ext (RingHom.congr_fun hρ_sq z.1)
    have h_val : F.subtype (γ - r γ) = AdjoinRoot.of Q (c - star c) := by
      change AdjoinRoot.mk Q (C c) - ρ (AdjoinRoot.mk Q (C c)) = _
      rw [hρ_C, AdjoinRoot.mk_C, AdjoinRoot.mk_C, ← map_sub]
    have hγ_unit : IsUnit (γ - r γ) :=
      .of_map F.subtype _ (by rw [h_val]; exact hc_unit.map _)
    refine .of_sq_eq_one_of_isUnit_sub hr_sq hγ_unit ?_
    rw [map_mul, map_pow, hr_μ, hr_x]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · rw [pow_zero, mul_one]
    · rw [Nat.sub_self, pow_zero, pow_zero]
  have hu : IsUnit (1 + μ * x) := isUnit_iff_exists_inv'.2 ⟨v, hv⟩
  obtain ⟨g, hg_dvd, hg⟩ : ∃ g : Fˣ, μ * x ^ (1 - k) ∣ (g : F) - 1 ∧
      (g : F) ^ (1 - k) * (1 + μ * x) * r g = (g : F) ^ k := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · have hr_u : r (1 + μ * x) = 1 + μ * x := by
        rw [map_add, map_one, map_mul, hr_μ, hr_x, pow_zero, mul_one]
      obtain ⟨z, -, hz_lev, hz⟩ := hr_tame.exists_prod_range_pow_apply_eq (.inr hF_prof) hu hr_u
        (by simp)
      have hz' : (z : F) * r z = 1 + μ * x := by
        rw [prod_range_succ, prod_range_one, pow_zero, pow_one] at hz
        exact hz
      have h_cancel : ((z⁻¹ : Fˣ) : F) * z = 1 := z.inv_mul
      refine ⟨z⁻¹, hz_lev, ?_⟩
      have h_r : r z * r ((z⁻¹ : Fˣ) : F) = 1 := by
        rw [← map_mul, z.mul_inv, map_one]
      rw [Nat.sub_zero, pow_one, pow_zero, ← hz', ← mul_assoc, h_cancel, one_mul, h_r]
    · have h_norm : (1 + μ * x) * r (1 + μ * x) = 1 := by
        rw [map_add, map_one, map_mul, hr_μ, hr_x, pow_one]
        linear_combination (-(μ * x)) * hv
      have h_lev : μ * x ^ (1 - 1) ∣ (1 + μ * x) - 1 := ⟨x, by simp⟩
      have h_prod : ∏ i ∈ range 2, (r ^ i) (1 + μ * x) = 1 := by
        rw [prod_range_succ, prod_range_one, pow_zero, pow_one]
        exact h_norm
      obtain ⟨g, hg_lev, hg⟩ := hr_tame.hilbert90_unit (.inr hF_prof) hu h_lev h_prod
      refine ⟨g, hg_lev, ?_⟩
      rw [Nat.sub_self, pow_zero, one_mul, pow_one]
      exact hg
  obtain ⟨y₀, hy₀⟩ := hg_dvd
  obtain ⟨y, hy⟩ := AdjoinRoot.mk_surjective (y₀ : AdjoinRoot Q)
  have hg_val : (g : F).1 - 1 =
      AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X ^ (1 - k) * AdjoinRoot.mk Q y := by
    have h := congrArg F.subtype hy₀
    rw [map_sub, map_one, map_mul, map_mul, map_pow] at h
    rw [hy]
    exact h
  have hg_mk : (g : F).1 = AdjoinRoot.mk Q (1 + m • (X ^ (1 - k) * y)) := by
    rw [smul_eq_C_mul, map_add, map_one, map_mul, map_mul, map_pow]
    linear_combination hg_val
  refine ⟨y, (g : F).1, ?_, hg_mk, (g : F).2, g.isUnit.map F.subtype, ?_⟩
  · rw [← hθ, hy]
    exact y₀.2
  · have h := congrArg F.subtype hg
    rw [map_mul, map_mul, map_pow, map_pow] at h
    exact h

universe w in
/-- The polynomials `y`, `z`, `z'` over `O` solve the norm equations of
`New.exists_isTwistedRoot_of_charpoly_eq` at an element `B` of an `O`-algebra `A` with `star`. Write
`T` for the value of `1 + m X ^ (1 - k) y` at `B`. -/
structure IsTwistedRoot (τ : O →+* O) (p : ℕ) (m : O) (k : ℕ) {A : Type w} [Ring A] [StarRing A]
    [Algebra O A] (B : A) (y z z' : O[X]) : Prop where
  /-- `y` and `τ y` have the same value at `B`. -/
  aeval_map_eq : (y.map τ).aeval B = y.aeval B
  /-- If `τ` is tame at level `m`, then `1 + m z'` is a left inverse of `1 + m z` at `B`. -/
  aeval_mul_eq_one : IsTameAtLevel τ p m → aeval B ((1 + m • z') * (1 + m • z)) = 1
  /-- If `τ` is tame at level `m`, then `T` is the value of the twisted norm of `1 + m z`. -/
  aeval_twistedNorm_eq : IsTameAtLevel τ p m →
    aeval B (twistedNorm (Polynomial.map τ) p (1 + m • z)) = aeval B (1 + m • (X ^ (1 - k) * y))
  /-- If `B⋆ (1 + m B) ^ k = (-1) ^ k B`, then `T ^ (1 - k) (1 + m B) T⋆ = T ^ k`. -/
  pow_mul_star_eq_pow : star B * (1 + m • B) ^ k = (-1) ^ k * B →
    aeval B (1 + m • (X ^ (1 - k) * y)) ^ (1 - k) * (1 + m • B) *
      star (aeval B (1 + m • (X ^ (1 - k) * y))) = aeval B (1 + m • (X ^ (1 - k) * y)) ^ k

universe w in
/-- Solve in the universal ring `O[X]/Q`, `Q` the characteristic polynomial, and evaluate at any
root `B`. -/
lemma exists_isTwistedRoot_of_charpoly_eq (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) {Y : Matrix n n O} (hm_star : star m = m)
    (hm : τ m = m) {Q : O[X]} (hQ : Y.charpoly = Q) (hQτ : Q.map τ = Q) {k : ℕ} (hk : k ≤ 1)
    (hY_rel : Yᴴ * (1 + m • Y) ^ k = (-1) ^ k * Y) (hY_unit : IsUnit (1 + m • Y)) :
    ∃ y z z' : O[X], ∀ ⦃A : Type w⦄ [Ring A] [StarRing A] [Algebra O A] [StarModule O A] ⦃B : A⦄,
      Q.aeval B = 0 → IsTwistedRoot τ p m k B y z z' := by
  obtain ⟨a, w, hw₀⟩ : IsCoprime Q (1 + m • X) := by
    rw [← hQ, ← isUnit_aeval_iff_isCoprime]
    simpa using hY_unit
  have hQ_monic : Q.Monic := hQ ▸ Y.charpoly_monic
  obtain ⟨θ, hθ'⟩ := exists_adjoinRoot_map_comp (Q := Q) τ X (by rw [comp_X, hQτ])
  have hθ (q : O[X]) : θ (AdjoinRoot.mk Q q) = AdjoinRoot.mk Q (q.map τ) := by
    rw [hθ', comp_X]
  obtain ⟨ρ, hρ⟩ := exists_adjoinRoot_map_comp (starRingEnd O) (X * (-w) ^ k)
    (dvd_map_comp_X_mul_neg_pow_of_charpoly_eq hQ hw₀ hk hY_rel)
  have hw : AdjoinRoot.mk Q w * (1 + AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X) = 1 := by
    have h := congrArg (AdjoinRoot.mk Q) hw₀
    rwa [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_add, map_one,
      smul_eq_C_mul, map_mul] at h
  have h_prof : IsProfiniteRing (AdjoinRoot Q) :=
    hO.of_addEquiv_pi (AdjoinRoot.powerBasisAux' hQ_monic).equivFun.toAddEquiv
  obtain ⟨y, g, hy_fix, hg_mk, hθg, hg_unit, hg_rel⟩ :=
    exists_fixed_isUnit_pow_mul_one_add_mul_eq_pow h_tame_zero hc hc_unit hm_star hm h_prof hk hθ
      hρ hw (commute_of_forall_mk_eq hm hτ hθ hρ hw) (sq_eq_one_of_forall_mk_eq hk hm_star hρ hw)
  -- at tame level `m`, `g` is the `θ`-norm of the class of some `1 + m z`
  have h_norm : ∃ z z' : O[X], IsTameAtLevel τ p m →
      AdjoinRoot.mk Q (1 + m • z') * AdjoinRoot.mk Q (1 + m • z) = 1 ∧
      AdjoinRoot.mk Q (twistedNorm (Polynomial.map τ) p (1 + m • z)) = g := by
    by_cases ht : IsTameAtLevel τ p m
    swap
    · exact ⟨0, 0, fun h ↦ absurd h ht⟩
    have hg_lev : AdjoinRoot.of Q m ∣ g - 1 := by
      refine ⟨AdjoinRoot.mk Q (X ^ (1 - k) * y), ?_⟩
      rw [hg_mk, smul_eq_C_mul, map_add, map_one, add_sub_cancel_left, map_mul, AdjoinRoot.mk_C]
    obtain ⟨u, h_lev, h_lev_inv, hu⟩ :=
      (isTameAtLevel_adjoinRoot_of_forall_mk_eq_mk_map hθ ht).exists_prod_range_pow_apply_eq
        (.inr h_prof) hg_unit hθg hg_lev
    have h_lift (t : AdjoinRoot Q) (h : AdjoinRoot.of Q m ∣ t - 1) :
        ∃ z : O[X], AdjoinRoot.mk Q (1 + m • z) = t := by
      obtain ⟨d, hd⟩ := h
      obtain ⟨z, rfl⟩ := AdjoinRoot.mk_surjective d
      refine ⟨z, ?_⟩
      rw [smul_eq_C_mul, map_add, map_one, map_mul, AdjoinRoot.mk_C, ← hd, add_sub_cancel]
    obtain ⟨z, hz⟩ := h_lift _ h_lev
    obtain ⟨z', hz'⟩ := h_lift _ h_lev_inv
    refine ⟨z, z', fun _ ↦ ⟨by rw [hz, hz', u.inv_mul], ?_⟩⟩
    rw [twistedNorm_map_eq_prod, map_prod, ← hu]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [← iterate_mk_eq_mk_map_pow hθ, hz, RingHom.coe_pow]
  obtain ⟨z, z', h_z⟩ := h_norm
  refine ⟨y, z, z', fun A _ _ _ _ B hB ↦ ?_⟩
  have h_kill : ∀ q ∈ span {Q}, (aeval B : O[X] →ₐ[O] A).toRingHom q = 0 := by
    intro q hq
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hq
    change aeval B (d * Q) = 0
    rw [map_mul, hB, mul_zero]
  let f : AdjoinRoot Q →+* A := Ideal.Quotient.lift (span {Q}) _ h_kill
  have hf (q : O[X]) : f (AdjoinRoot.mk Q q) = q.aeval B := rfl
  refine ⟨?_, fun ht ↦ ?_, fun ht ↦ ?_, fun h_rel ↦ ?_⟩
  · rw [← hf, ← hf, hy_fix]
  · rw [map_mul, ← hf, ← hf, ← map_mul, (h_z ht).1, map_one]
  · rw [← hf, ← hf, (h_z ht).2, hg_mk]
  · have h_star : (X * (-w) ^ k).aeval B = star B :=
      aeval_X_mul_neg_pow_eq_of_mul_one_add_smul_pow_eq hw₀ hk hB h_rel
    have hfρ (q : O[X]) : f (ρ (AdjoinRoot.mk Q q)) = star (q.aeval B) := by
      rw [hρ, hf, aeval_comp, h_star, star_aeval]
    have h1 : f (AdjoinRoot.mk Q (C m) * AdjoinRoot.mk Q X) = m • B := by
      rw [map_mul, hf, hf, aeval_C, aeval_X, Algebra.smul_def]
    have h := congrArg f hg_rel
    rw [map_mul, map_mul, map_pow, map_pow, map_add, map_one, h1, hg_mk, hfρ, hf] at h
    exact h

/-- Orthonormal frame: `g = T⋆` where `T`, a polynomial in `h - 1`, satisfies `T h T⋆ = 1`. -/
lemma exists_fixed_orthonormal_frame (hO : IsProfiniteRing O) {c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x))
    {h : Matrix n n O} (hh_unit : IsUnit h) (h_herm : hᴴ = h) (h_fixed : h.map τ = h) :
    ∃ g W : Matrix n n O, g = 1 + W * (h - 1) ∧ g.map τ = g ∧ gᴴ * h * g = 1 := by
  have h_sub : (h - 1).map τ = h - 1 := by
    change τ.mapMatrix (h - 1) = h - 1
    rw [map_sub, map_one]
    exact congrArg (· - 1) h_fixed
  have h_charpoly : (h - 1).charpoly.map τ = (h - 1).charpoly := by
    rw [← charpoly_map, h_sub]
  have h_adj : (h - 1)ᴴ = h - 1 := by rw [conjTranspose_sub, h_herm, conjTranspose_one]
  have h_rel : (h - 1)ᴴ * (1 + (1 : O) • (h - 1)) ^ 0 = (-1) ^ 0 * (h - 1) := by
    rw [pow_zero, pow_zero, mul_one, one_mul, h_adj]
  obtain ⟨y, _z, _z', hy⟩ := exists_isTwistedRoot_of_charpoly_eq hO h_tame_zero hc hc_unit hτ
    (star_one _) τ.map_one (Y := h - 1) rfl h_charpoly (k := 0) bot_le h_rel
    (by rwa [one_smul, add_sub_cancel])
  have h_root := hy (h - 1).aeval_self_charpoly
  set V := aeval (h - 1) y with hV
  have hV_fix : V.map τ = V := by
    rw [hV, map_aeval_matrix τ, h_sub]
    exact h_root.aeval_map_eq
  have hT : aeval (h - 1) (1 + (1 : O) • (X ^ (1 - 0) * y)) = 1 + (h - 1) * V := by
    rw [one_smul, Nat.sub_zero, pow_one, map_add, map_one, map_mul, aeval_X]
  have h_polar : (1 + (h - 1) * V) * h * (1 + (h - 1) * V)ᴴ = 1 := by
    have h' := h_root.pow_mul_star_eq_pow h_rel
    rw [hT, Nat.sub_zero, pow_one, pow_zero, one_smul, add_sub_cancel] at h'
    exact h'
  have h_g : (1 + (h - 1) * V)ᴴ = 1 + Vᴴ * (h - 1) := by
    rw [conjTranspose_add, conjTranspose_one, conjTranspose_mul, h_adj]
  refine ⟨(1 + (h - 1) * V)ᴴ, Vᴴ, h_g, ?_, ?_⟩
  · rw [h_g]
    change τ.mapMatrix (1 + Vᴴ * (h - 1)) = _
    rw [map_add, map_one, map_mul]
    change 1 + Vᴴ.map τ * (h - 1).map τ = _
    rw [conjTranspose_map τ hτ, hV_fix, h_sub]
  · rw [conjTranspose_conjTranspose]
    exact h_polar

/-- Hilbert 90 for the unitary group `U 1` at level `m`: split in `GL n`, then make the splitting
matrix unitary by a fixed frame for its Gram matrix. -/
lemma unitary_hilbert90_at_level (hO : IsProfiniteRing O) {m c : O}
    (h_tame_zero : IsTameAtLevel τ p 0) (hc : τ c = c) (hc_unit : IsUnit (c - star c))
    (hτ : ∀ x : O, τ (star x) = star (τ x)) (s : U (1 : Matrix n n O)) {Y : Matrix n n O}
    (hm_star : star m = m) (h_tame : IsTameAtLevel τ p m) (hs : (s : Matrix n n O) = 1 + m • Y)
    (hs_norm : ((twistedNorm (mapEnd hτ) p s : U (1 : Matrix n n O)) : Matrix n n O) = 1) :
    ∃ (g : U (1 : Matrix n n O)) (W : Matrix n n O),
      s * mapEnd hτ g = g ∧ (g : Matrix n n O) = 1 + m • W := by
  have h_norm : twistedNorm (GeneralLinearGroup.map τ) p (s : GL n O) = 1 := by
    have h := map_twistedNorm (σ := GeneralLinearGroup.map τ) (τ := mapEnd hτ) (U 1).subtype
      (fun _ ↦ rfl) p s
    exact h.symm.trans (Units.ext hs_norm)
  obtain ⟨k, W, hk_split, hk⟩ := h_tame.hilbert90_gl (.inr hO) (s : GL n O) hs h_norm
  have hs_unitary : (s : Matrix n n O)ᴴ * (s : Matrix n n O) = 1 := by
    have h := mem_U.mp s.prop
    rwa [Matrix.mul_one] at h
  -- the Gram matrix of `k` is fixed by `τ`, as `s` is unitary
  have h_fix : (k.valᴴ * k.val).map τ = k.valᴴ * k.val := by
    calc (k.valᴴ * k.val).map τ = (k.val.map τ)ᴴ * k.val.map τ := by
          rw [Matrix.map_mul, conjTranspose_map τ hτ]
      _ = (k.val.map τ)ᴴ * ((s : Matrix n n O)ᴴ * (s : Matrix n n O)) * k.val.map τ := by
          rw [hs_unitary, Matrix.mul_one]
      _ = ((s : Matrix n n O) * k.val.map τ)ᴴ * ((s : Matrix n n O) * k.val.map τ) := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = k.valᴴ * k.val := by rw [hk_split]
  have h_unit : IsUnit (k.valᴴ * k.val) := (star k * k).isUnit
  have h_herm : (k.valᴴ * k.val)ᴴ = k.valᴴ * k.val := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose]
  obtain ⟨g, V, hg, hg_fix, hg_frame⟩ :=
    exists_fixed_orthonormal_frame hO h_tame_zero hc hc_unit hτ h_unit h_herm h_fix
  have h_unitary : (k.val * g)ᴴ * 1 * (k.val * g) = 1 := by
    rw [Matrix.mul_one, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (k.valᴴ),
      ← Matrix.mul_assoc]
    exact hg_frame
  have h_lev : k.valᴴ * k.val - 1 = m • (W + Wᴴ * k.val) := by
    have h_adj : k.valᴴ = 1 + m • Wᴴ := by
      rw [hk, conjTranspose_add, conjTranspose_one, conjTranspose_smul, hm_star]
    have h_one : k.val - 1 = m • W := by rw [hk, add_sub_cancel_left]
    calc k.valᴴ * k.val - 1 = (k.val - 1) + m • (Wᴴ * k.val) := by
          rw [h_adj, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul]
          abel
      _ = m • (W + Wᴴ * k.val) := by rw [h_one, smul_add]
  refine ⟨U.of isUnit_one (k.val * g) h_unitary, W + k.val * V * (W + Wᴴ * k.val), ?_, ?_⟩
  · refine Subtype.ext (Units.ext ?_)
    change (s : Matrix n n O) * (k.val * g).map τ = k.val * g
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hk_split, hg_fix]
  · change k.val * g = 1 + m • (W + k.val * V * (W + Wᴴ * k.val))
    have h_expand : k.val * g = k.val + m • (k.val * V * (W + Wᴴ * k.val)) := by
      rw [hg, h_lev, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul,
        ← Matrix.mul_assoc]
    rw [h_expand, smul_add, ← add_assoc, ← hk]

end New

end UnitaryHilbert90

/-!
## Hilbert 90 for finite ideles

Orbit averages are fixed adeles, and finitely many of them combine to a nonzero element of `L`. A
fixed adele dividing all of them, chosen place by place, is therefore a unit.
-/

section IdeleHilbert90

open AlgEquiv Valued Finset

namespace New

variable {K L : Type*} [Field K] [Field L] [NumberField L] [Algebra K L] {σ : Gal(L/K)} {u : 𝔸f L}

/-- The `i`-th iterate of the action of `σ` on finite adeles is the action of `σ ^ i`: both are
continuous and agree on the dense subfield `L`. -/
lemma adeleMap_gal_pow (i : ℕ) :
    adeleMap (σ : L →+* L) ^ i = adeleMap (↑(σ ^ i) : L →+* L) := by
  have h_semi : Function.Semiconj (algebraMap L (𝔸f L)) σ (adeleMap (σ : L →+* L)) :=
    fun z ↦ (adeleMap_algebraMap (σ : L →+* L) z).symm
  refine RingHom.ext fun x ↦ ?_
  rw [RingHom.coe_pow]
  refine denseRange_algebraMap_finAdele.eq (f := (adeleMap (σ : L →+* L))^[i])
    (g := adeleMap (↑(σ ^ i) : L →+* L)) (fun y ↦ ?_)
    ((continuous_adeleMap _).iterate i) (continuous_adeleMap _) x
  change _ = adeleMap (↑(σ ^ i) : L →+* L) (algebraMap L (𝔸f L) y)
  rw [adeleMap_algebraMap]
  change (adeleMap (σ : L →+* L))^[i] (algebraMap L (𝔸f L) y) = algebraMap L (𝔸f L) _
  refine (h_semi.iterate_right i y).symm.trans (congrArg _ ?_)
  change σ^[i] y = (σ ^ i) y
  rw [AlgEquiv.coe_pow]

/-- Two solutions of `u * σ x = x` have a common divisor that is a solution: take at each place the
component of larger valuation. The chosen set of places is `σ`-stable off the zeros of `u`. -/
lemma exists_dvd_dvd_mul_adeleMap_eq {a b : 𝔸f L} (ha : u * adeleMap (σ : L →+* L) a = a)
    (hb : u * adeleMap (σ : L →+* L) b = b) :
    ∃ c : 𝔸f L, c ∣ a ∧ c ∣ b ∧ u * adeleMap (σ : L →+* L) c = c := by
  classical
  let S : Set (FinPlace L) := {w | v (b w) ≤ v (a w)}
  let c : 𝔸f L := idem S * a + (1 - idem S) * b
  have c_apply (w : FinPlace L) : c w = if w ∈ S then a w else b w := by
    change idem S w * a w + (1 - idem S w) * b w = _
    by_cases h : w ∈ S
    · rw [idem_of_mem h, if_pos h]
      ring
    · rw [idem_of_notMem h, if_neg h]
      ring
  have h_dvd (x : 𝔸f L) (hx : ∀ w : FinPlace L, v (x w) ≤ v (c w)) : c ∣ x := by
    obtain ⟨y, -, hy⟩ := exists_eq_mul_iff_v_le.mpr hx
    exact ⟨y, hy⟩
  refine ⟨c, h_dvd a fun w ↦ ?_, h_dvd b fun w ↦ ?_, RestrictedProduct.ext _ _ fun w ↦ ?_⟩
  · rw [c_apply]
    split_ifs with h
    · exact le_rfl
    · exact (not_le.1 h).le
  · rw [c_apply]
    split_ifs with h
    · exact h
    · exact le_rfl
  have h_loc (x : 𝔸f L) : adeleMap (σ : L →+* L) x w =
      locMap (σ : L →+* L) rfl (x (FinPlace.comap (σ : L →+* L) w)) :=
    adeleMap_apply (σ : L →+* L) rfl x
  have haw : u w * adeleMap (σ : L →+* L) a w = a w := congrArg (fun z : 𝔸f L ↦ z w) ha
  have hbw : u w * adeleMap (σ : L →+* L) b w = b w := congrArg (fun z : 𝔸f L ↦ z w) hb
  change u w * adeleMap (σ : L →+* L) c w = c w
  have h_c : adeleMap (σ : L →+* L) c w =
      if FinPlace.comap (σ : L →+* L) w ∈ S then adeleMap (σ : L →+* L) a w
      else adeleMap (σ : L →+* L) b w := by
    rw [h_loc, h_loc, h_loc, c_apply]
    split_ifs <;> rfl
  rw [h_c]
  by_cases hw : u w = 0
  · have ha0 : a w = 0 := by rw [← haw, hw, zero_mul]
    have hb0 : b w = 0 := by rw [← hbw, hw, zero_mul]
    rw [hw, zero_mul, c_apply, ha0, hb0, ite_self]
  · have h_v (x : 𝔸f L) (hx : u w * adeleMap (σ : L →+* L) x w = x w) :
        v (x w) = v (u w) * v (x (FinPlace.comap (σ : L →+* L) w)) := by
      conv_lhs => rw [← hx]
      rw [map_mul, h_loc, v_locMap_eq_of_surjective (σ : L →+* L) rfl σ.surjective]
    have h_iff : FinPlace.comap (σ : L →+* L) w ∈ S ↔ w ∈ S := by
      change v (b (FinPlace.comap (σ : L →+* L) w)) ≤ v (a (FinPlace.comap (σ : L →+* L) w)) ↔
        v (b w) ≤ v (a w)
      rw [h_v a haw, h_v b hbw,
        mul_le_mul_iff_right₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hw))]
    rw [c_apply]
    by_cases h : w ∈ S
    · rw [if_pos (h_iff.2 h), if_pos h]
      exact haw
    · rw [if_neg (mt h_iff.1 h), if_neg h]
      exact hbw

/-- Hilbert's Theorem 90 for finite ideles. -/
lemma hilbert90_finite_idele [NumberField K]
    (hu : ∏ i ∈ Finset.range (orderOf σ), adeleMap (↑(σ ^ i) : L →+* L) u = 1) :
    ∃ c : 𝔸f L, IsUnit c ∧ u * adeleMap (σ : L →+* L) c = c := by
  let τ : 𝔸f L →ₛₗ[(σ : L →+* L)] 𝔸f L :=
    { toFun x := u * adeleMap σ x
      map_add' x y := by rw [map_add, mul_add]
      map_smul' r x := by
        change u * adeleMap (σ : L →+* L) (r • x) = σ r • (u * adeleMap (σ : L →+* L) x)
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, adeleMap_algebraMap]
        exact mul_left_comm _ _ _ }
  have τ_order (x : 𝔸f L) : τ^[orderOf σ] x = x := by
    change (fun y ↦ u * adeleMap (σ : L →+* L) y)^[orderOf σ] x = x
    rw [iterate_mul_apply, adeleMap_gal_pow (orderOf σ), pow_orderOf_eq_one]
    simp only [adeleMap_gal_pow, hu, one_mul]
    exact adeleMap_id x
  have h_tame := isTameAtLevel_gal σ
  obtain ⟨r, hr, a, b, hab⟩ := h_tame.exists_sum_mul_pow_apply (⊥ : Ideal L) (by simp)
  have h_sum := smul_eq_sum_average h_tame.pos hab τ (1 : 𝔸f L)
  let A (j : Fin (orderOf σ)) : 𝔸f L := ∑ i ∈ range (orderOf σ), τ^[i] (a j • 1)
  have h_fixed (j : Fin (orderOf σ)) : u * adeleMap (σ : L →+* L) (A j) = A j :=
    apply_sum_range_iterate τ _ (τ_order _)
  have h_common (s : Finset (Fin (orderOf σ))) :
      ∃ c : 𝔸f L, u * adeleMap (σ : L →+* L) c = c ∧ ∀ j ∈ s, c ∣ A j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | insert j s _ ih =>
      obtain ⟨c, hc, h_dvd⟩ := ih
      obtain ⟨c', hc'c, hc'j, hc'⟩ := exists_dvd_dvd_mul_adeleMap_eq hc (h_fixed j)
      exact ⟨c', hc', (Finset.forall_mem_insert _ _ _).2
        ⟨hc'j, fun i hi ↦ hc'c.trans (h_dvd i hi)⟩⟩
  obtain ⟨c, hc, h_dvd⟩ := h_common univ
  have h_r : c ∣ r • (1 : 𝔸f L) := by
    rw [h_sum]
    refine Finset.dvd_sum fun j _ ↦ ?_
    rw [Algebra.smul_def]
    exact (h_dvd j (mem_univ j)).mul_left _
  have h_unit : IsUnit (r • (1 : 𝔸f L)) := by
    rw [Algebra.smul_def, mul_one]
    exact (IsUnit.mk0 r fun h ↦ hr (by rw [h]; exact Submodule.zero_mem _)).map _
  exact ⟨c, isUnit_of_dvd_unit h_r h_unit, hc⟩

end New

end IdeleHilbert90
