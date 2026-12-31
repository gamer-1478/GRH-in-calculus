import Mathlib
import Lib.Analytic.Primes
import New.Reduction.Data.AdmissibleData
import New.Reduction.Data.Magnitudes

/-!
# Admissible data exist at every large `x`

Construction of `New.Data` for every large integer `x`, in the concrete model:

* ranks: least power of `2` above `√x`, least power of `3` above `x⁵` (real analysis of `q^e`);
* sparse `b`-places: **Behrend's construction**. Integer points on a sphere in `{0,…,H-1}ⁿ ⊂ ℝⁿ`
  (strict convexity of the Euclidean sphere, pigeonhole on the radius `k` of the sphere with
  `∑ vₗ² = k`) are mapped by base-`(L H)` digit expansion `v ↦ ∑ vₗ (L H)ˡ` to integers mod `o`,
  where a congruence `(α+α') e₂ ≡ α e₁ + α' e₃` between three of them is an equality of digit vectors,
  i.e. `v₂` is a weighted mean of `v₁, v₃`, so equal. The places are `-gᵉ ∈ (ℤ/q₁)ˣ`, `g = 1 + 3 l₀ q₀`,
  `e` in this set (exponents of one cyclic group of residues);
* primes: windows `[U, U+W]` containing `log p`, `p ≡ 1 mod (q₀ d)ᵏ` (Siegel–Walfisz, from
  `Lib.Analytic.Primes`), the integer point `(A,B)` with `A² + dB² = 4 p₀ p₁` by composition of
  binary quadratic forms and a pigeonhole on the `h` reduced forms, and `N = a² + b²`.
-/

noncomputable section

open Finset Real Filter Nat.ModEq Behrend

namespace New

/-! ### Strict convexity of the sphere and Behrend's sets -/

/-- Three integer vectors on one sphere with `(α+α') v = α u + α' w` are equal:
`αα'|u-w|² = (α+α')(α|u|²+α'|w|²) - |αu+α'w|² = 0`. -/
lemma eq_of_add_mul_eq_of_sum_sq_eq {ι : Type*} [Fintype ι] {α α' : ℕ} {u v w : ι → ℕ}
    (hα : 0 < α) (hα' : 0 < α') (h_coord : ∀ l : ι, ((α : ℤ) + α') * v l = α * u l + α' * w l)
    (huv_sq : ∑ l : ι, u l ^ 2 = ∑ l : ι, v l ^ 2)
    (hvw_sq : ∑ l : ι, v l ^ 2 = ∑ l : ι, w l ^ 2) : u = v ∧ v = w := by
  have hterm : ∀ l, ((α : ℤ) * α') * ((u l : ℤ) - w l) ^ 2 =
      (α + α') * (α * (u l : ℤ) ^ 2 + α' * (w l : ℤ) ^ 2) - ((α : ℤ) + α') ^ 2 * (v l : ℤ) ^ 2 := by
    intro l
    have := h_coord l
    nlinarith [this]
  have hu : ∑ l, (u l : ℤ) ^ 2 = ∑ l, (v l : ℤ) ^ 2 := by exact_mod_cast huv_sq
  have hw : ∑ l, (w l : ℤ) ^ 2 = ∑ l, (v l : ℤ) ^ 2 := by exact_mod_cast hvw_sq.symm
  have hsum : ∑ l, ((α : ℤ) * α') * ((u l : ℤ) - w l) ^ 2 = 0 := by
    simp only [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hu, hw]
    ring
  have hzero : ∀ l, (u l : ℤ) - w l = 0 := by
    intro l
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by positivity)).1 hsum l (mem_univ l)
    have hαα : ((α : ℤ) * α') ≠ 0 := by positivity
    simpa [hαα] using this
  have huw : u = w := funext fun l => by have := hzero l; omega
  subst huw
  have : u = v := funext fun l => by nlinarith [h_coord l]
  exact ⟨this, this.symm⟩

/-- **Behrend's sets.** If `0 < L` and `(L H)ⁿ ≤ o`, there is `S ⊂ [0, o)` with `#S ≥ Hⁿ/(n H²)` and
`(α+α') e₂ ≡ α e₁ + α' e₃ (mod o)`, `e_i ∈ S`, `α, α' > 0`, `α+α' ≤ L` forcing `e₁ = e₂ = e₃`. -/
lemma exists_three_term_free {n H L o : ℕ} (hL : 0 < L) (ho : (L * H) ^ n ≤ o) :
    ∃ S : Finset ℕ, (∀ e ∈ S, e < o) ∧ (H ^ n / (n * H ^ 2) : ℝ) ≤ #S ∧
      ∀ e₁ ∈ S, ∀ e₂ ∈ S, ∀ e₃ ∈ S, ∀ α α' : ℕ, 0 < α → 0 < α' → α + α' ≤ L →
        (α + α') * e₂ ≡ α * e₁ + α' * e₃ [MOD o] → e₁ = e₂ ∧ e₂ = e₃ := by
  obtain ⟨k, hk⟩ := exists_large_sphere n H
  have h_lt (v : Fin n → ℕ) (hv : ∀ l, v l < L * H) : map (L * H) v < o :=
    calc ∑ l : Fin n, v l * (L * H) ^ (l : ℕ) < (L * H) ^ n :=
          (finFunctionFinEquiv fun l : Fin n => ⟨v l, hv l⟩).isLt
      _ ≤ o := ho
  have h_sphere {v : Fin n → ℕ} :
      v ∈ sphere n H k ↔ (∀ l, v l < H) ∧ ∑ l, v l ^ 2 = k := by
    simp [sphere, Behrend.mem_box]
  have h_digit (v : Fin n → ℕ) (hv : v ∈ sphere n H k) (l : Fin n) : v l < L * H :=
    ((h_sphere.1 hv).1 l).trans_le (Nat.le_mul_of_pos_left H hL)
  refine ⟨(sphere n H k).image (map (L * H)), forall_mem_image.2 fun v hv => h_lt v (h_digit v hv),
    by simpa [card_image_of_injOn (map_injOn.mono h_digit)] using hk, ?_⟩
  simp only [forall_mem_image, h_sphere]
  rintro u ⟨hu, hu_sq⟩ v ⟨hv, hv_sq⟩ w ⟨hw, hw_sq⟩ α α' hα hα' h_sum h_cong
  have h_left (l : Fin n) : ((α + α') • v) l < L * H := show (α + α') * v l < L * H by nlinarith [hv l]
  have h_right (l : Fin n) : (α • u + α' • w) l < L * H :=
    show α * u l + α' * w l < L * H by nlinarith [hu l, hw l]
  have h_mean : (α + α') • v = α • u + α' • w := by
    refine map_injOn h_left h_right (Nat.ModEq.eq_of_lt_of_lt ?_ (h_lt _ h_left) (h_lt _ h_right))
    simpa only [map_add, map_nsmul, smul_eq_mul] using h_cong
  exact (eq_of_add_mul_eq_of_sum_sq_eq hα hα' (fun l => mod_cast congrFun h_mean l)
    (hu_sq.trans hv_sq.symm) (hv_sq.trans hw_sq.symm)).imp (congrArg _) (congrArg _)

/-! ### Sparse sets of places in `(ℤ/q₁)ˣ` -/

/-- The class of `g = 1 + 3 l₀ q₀` has order `2^s` modulo a power `2^(s+v) ∣ q₁`. -/
lemma Parameters.exists_orderOf_placeClass_eq (P : Parameters) (s : ℕ) :
    ∃ (v : ℕ) (hv : 2 ^ (s + v) ∣ P.q₁ s),
      orderOf (P.placeClass hv (P.placeOfInt s (3 * l₀ s * P.q₀ + 1 : ℕ))) = 2 ^ s := by
  sorry -- `q₀ = 2^v u`, `g = 1 + 2^v (3 l₀ u)` with odd cofactor: lifting-the-exponent for `1 + 2^v a`

/-- A place whose class mod the `ℓ`-free part of `q₁` is `± ℓⁱ` has square class `ℓ^(2i)` mod every
divisor `q ∣ q₁` prime to `ℓ`. -/
lemma Parameters.placeClass_sq_eq (P : Parameters) {s ℓ i q : ℕ} (hℓ : ℓ.Prime) {y : P.Φ s} {ε : ℤˣ}
    (hy : ((P.placeClass (Nat.ordCompl_dvd (P.q₁ s) ℓ) y : (ZMod (ordCompl[ℓ] (P.q₁ s)))ˣ) : ZMod _) =
      (ε : ℤ) * (ℓ : ZMod _) ^ i) (hq : q ∣ P.q₁ s) (h_coprime : ℓ.Coprime q) :
    ((P.placeClass hq y : (ZMod q)ˣ) : ZMod q) ^ 2 = (ℓ : ZMod q) ^ (2 * i) := by
  sorry -- reduce `hy` mod `q ∣ ℓ`-free part (`ZMod.castHom`), and `ε² = 1`

/-- `(g^e₂ / g^e₁)^(a+b) = (g^e₃ / g^e₁)^b` forces `(a+b) e₂ ≡ a e₁ + b e₃` mod `orderOf g`. -/
lemma modEq_orderOf_of_div_pow_eq {G : Type*} [CommGroup G] {g : G} {e₁ e₂ e₃ a b : ℕ}
    (h_eq : (g ^ e₂ / g ^ e₁) ^ (a + b) = (g ^ e₃ / g ^ e₁) ^ b) :
    (a + b) * e₂ ≡ a * e₁ + b * e₃ [MOD orderOf g] := by
  refine Nat.ModEq.add_right_cancel' (e₁ * b) (pow_eq_pow_iff_modEq.1 ?_)
  rw [div_pow, div_pow, div_eq_div_iff_mul_eq_mul] at h_eq
  calc g ^ ((a + b) * e₂ + e₁ * b) = g ^ (e₃ * b + e₁ * (a + b)) := by
        simpa only [← pow_mul, ← pow_add, mul_comm e₂] using h_eq
    _ = g ^ (a * e₁ + b * e₃ + e₁ * b) := by ring_nf

/-- If `(2 l₀ H)ⁿ ≤ 2^s` and `2 l₀ (L+1) < 2^s`: at least `Hⁿ/(n H²)` places `-gᵉ` of class `-1`
mod `q₀`, sparse for the primes `ℓ ≤ L`. -/
lemma Parameters.exists_large_isSparse (P : Parameters) {s n H L : ℕ}
    (h_room : (2 * l₀ s * H) ^ n ≤ 2 ^ s) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (H ^ n / (n * H ^ 2) : ℝ) ≤ #T ∧ P.IsSparse s L T := by
  -- Take `T = {-gᵉ : e ∈ S}`, `S` Behrend's set for weights `≤ 2 l₀` mod `orderOf g`.
  -- `ℓ = 2`: the ratio is `1` mod `3 l₀`, so `4ⁱ ≡ 1`, but `4` has order `l₀ > i`.
  -- `ℓ` odd: `(τ/σ)^{2j} = (ρ/σ)^{2i}` is a congruence `(2a+2i) e₂ ≡ 2a e₁ + 2i e₃ mod ord g`
  -- (`modEq_orderOf_of_div_pow_eq`); Behrend forces `e₁ = e₂ = e₃`, hence `ℓ^{2i} ≡ 1 mod 2^{s+1}`,
  -- impossible since the order of `ℓ` mod `2^{s+1}` exceeds `(ℓ+1) 2i`.
  sorry

/-- A large sparse set: at least `towerDeg s / W⁶` places of class `-1` mod `q₀`. -/
lemma Parameters.exists_isSparse (P : Parameters) {s n L : ℕ} {W : ℝ} (hn : 0 < n) (hW : 1 ≤ W)
    (h_lower : W ≤ 2 ^ s) (h_upper : 2 ^ s ≤ W ^ n) (h_room : (2 * l₀ s) ^ n ≤ W)
    (h_count : 3 * l₀ s * n * 2 ^ n ≤ W ^ 3) (hL : 2 * l₀ s * (L + 1) < 2 ^ s) :
    ∃ T : Finset (P.Φ s),
      (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (towerDeg s : ℝ) ≤ #T * W ^ 6 ∧ P.IsSparse s L T := by
  sorry -- choose `H = 2ᵏ` with `Hⁿ ≤ 2^s/W < (2H)ⁿ` (pigeonhole on the radius), apply `exists_large_isSparse`

lemma mul_rank_lt_two_pow {y : ℝ} {m r s : ℕ} (hy : 0 < y) (h_large : 1e6 * y ≤ exp y)
    (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hl : l₀ s ≤ 2592 * y) : 2 * l₀ s * ((r + 1 - m) * (5 * r) + 1) < 2 ^ s := by
  sorry -- `(r+1-m)(5r)+1 ≤ 46 e^{10y}`, so LHS ≤ 2·2592 y · 46 e^{10 y} < 10⁶ y e^{10y} ≤ e^{11 y} = (e^{y/2})²² ≤ m²²

lemma Parameters.exists_isSparse_of_ranks (P : Parameters) {m r s n : ℕ} {y W : ℝ} (hy : 2 ≤ y)
    (hn : 0 < n) (hm : exp (y / 2) ≤ m) (hr : r ≤ 3 * exp (5 * y)) (h_pow : 2 ^ s = m ^ 22)
    (hs : s ≤ 32 * y) (hW : W ≤ exp (y / 2)) (h_upper : 2 ^ s ≤ W ^ n) (h_large : 1e6 * y ≤ W)
    (h_room : (5184 * y) ^ n ≤ W) (h_count : 7776 * y * n * 2 ^ n ≤ W) :
    ∃ T : Finset (P.Φ s), (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1) ∧
      (towerDeg s : ℝ) ≤ #T * W ^ 6 ∧ P.IsSparse s ((r + 1 - m) * (5 * r)) T := by
  sorry -- `l₀ s ≤ 81 s ≤ 2592 y`, then `exists_isSparse` with `L = (r+1-m)(5r)` and `mul_rank_lt_two_pow`

/-! ### Primes and the elements of norm `p₀ p₁`, `N` -/

/-- Conditions on each of the two primes of the principal level. -/
structure Parameters.IsPrincipalLevelPrime (P : Parameters) (s : ℕ) (L : ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  modEq_one : p ≡ 1 [MOD P.q₂ s ^ 2]
  mem_Icc : (p : ℝ) ∈ Set.Icc (exp L ^ 10) (exp L ^ 11)

lemma Parameters.IsPrincipalLevelPrime.mul_mem_Icc {P : Parameters} {s p₀ p₁ : ℕ} {L : ℝ}
    (hp₀ : P.IsPrincipalLevelPrime s L p₀) (hp₁ : P.IsPrincipalLevelPrime s L p₁) :
    ((p₀ * p₁ : ℕ) : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22) := by
  rw [Nat.cast_mul]
  constructor
  · calc exp L ^ 20 = exp L ^ 10 * exp L ^ 10 := by ring
      _ ≤ _ := mul_le_mul hp₀.mem_Icc.1 hp₁.mem_Icc.1 (by positivity) (by positivity)
  · calc _ ≤ exp L ^ 11 * exp L ^ 11 := mul_le_mul hp₀.mem_Icc.2 hp₁.mem_Icc.2 (by positivity) (by positivity)
      _ = exp L ^ 22 := by ring

/-- **Gauss composition + pigeonhole.** Among `h + 1` primes `p` with `(p/d) = 1` (so `p` is
represented by a reduced form of discriminant `-d`), `h = classNumberK d`, two distinct ones lie in
the same class, and then `4 pᵢ pⱼ = A² + d B²` with `A ≡ B (2)` (the principal form represents `pᵢ pⱼ`). -/
lemma exists_ne_norm_form {d : ℕ} [Fact d.Prime] {p : Fin (classNumberK d + 1) → ℕ}
    (hp : ∀ i, (p i).Prime) (hsplit : ∀ i, chiK d (p i) = 1) :
    ∃ i j : Fin (classNumberK d + 1), i ≠ j ∧ ∃ A B : ℤ, A ≡ B [ZMOD 2] ∧
      A ^ 2 + d * B ^ 2 = 4 * (p i * p j : ℕ) := by
  sorry -- each `p i` is the first coefficient of a reduced form; pigeonhole on `reducedForms d`; compose `f_i` with the inverse class of `f_j`

/-- The primes `p₀ ≠ p₁` of the principal level with `4 p₀ p₁ = A² + d B²`. -/
lemma Parameters.exists_prime_pair_norm (P : Parameters) (s : ℕ) {W L : ℝ} (hW : 0 < W)
    (h_classNumber_le : (2 * classNumberK P.d + 2) * W ≤ L)
    (h_window : ∀ U ∈ Set.Icc (10 * L) (11 * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ Real.log p ∈ Set.Icc U (U + W)) :
    ∃ (p₀ p₁ : ℕ) (A B : ℤ), p₀ ≠ p₁ ∧ P.IsPrincipalLevelPrime s L p₀ ∧
      P.IsPrincipalLevelPrime s L p₁ ∧ A ≡ B [ZMOD 2] ∧ A ^ 2 + P.d * B ^ 2 = 4 * (p₀ * p₁ : ℕ) := by
  -- one prime from each of the `h+1` disjoint windows `[10 L + 2iW, 10 L + 2iW + W]`
  sorry

/-- A prime `N ≡ 1 (4)` is `a² + b²`, hence `|π|² = N` for `π = a + b·ζ^(q₁/4) ∈ E ⊂ ℂ` (`i = ζ^{q₁/4}`). -/
lemma Parameters.exists_mul_star_eq_prime (P : Parameters) (s : ℕ) {N : ℕ} (hN : N.Prime)
    (h_mod : N ≡ 1 [MOD 4]) :
    ∃ y : ℂ, y ∈ P.E s ∧ IsIntegral ℤ y ∧ y * (starRingEnd ℂ) y = N := by
  haveI : Fact N.Prime := ⟨hN⟩
  have hN4 : N % 4 ≠ 3 := by
    have := h_mod; unfold Nat.ModEq at this; omega
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hN4
  -- `i = ζ^(q₁/4) ∈ E` (`4 ∣ q₀ ∣ q₁`), `y = a + b i`, `y ȳ = a² + b²` since `conj i = -i`
  sorry

lemma exists_isLeast_pow {q : ℕ} {z : ℝ} (hq : 1 < q) (hz : 1 < z) :
    ∃ e : ℕ, IsLeast {n : ℕ | (∃ j : ℕ, n = q ^ j) ∧ z ≤ n} (q ^ (e + 1)) ∧ (q : ℝ) ^ e < z := by
  have h_ex : ∃ j : ℕ, z ≤ (q : ℝ) ^ j :=
    (pow_unbounded_of_one_lt z (by exact_mod_cast hq)).imp fun _ h => h.le
  classical
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find h_ex) (by
    intro h0; have := Nat.find_spec h_ex; rw [h0] at this; simp at this; linarith)
  have h_le : z ≤ (q : ℝ) ^ (e + 1) := by simpa [he] using Nat.find_spec h_ex
  refine ⟨e, ⟨⟨⟨_, rfl⟩, by exact_mod_cast h_le⟩, ?_⟩, not_le.1 (Nat.find_min h_ex (by omega))⟩
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  exact Nat.pow_le_pow_right (by omega) (he.ge.trans (Nat.find_min' h_ex (by exact_mod_cast hj)))

lemma exists_isLeast_two_pow_three_pow {y : ℝ} (hy : 2 ≤ y) :
    ∃ m r s : ℕ,
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ exp (y / 2) ≤ n} m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ exp (5 * y) ≤ n} r ∧
      m ≤ 2 * exp (y / 2) ∧ r ≤ 3 * exp (5 * y) ∧
      (∃ e : ℕ, m = 2 ^ (e + 1) ∧ s = (e + 1) * 22) ∧ (∃ e : ℕ, r = 3 ^ (e + 1)) ∧
      (s : ℝ) ≤ 32 * y := by
  obtain ⟨a, hm, hm'⟩ := exists_isLeast_pow (q := 2) (z := exp (y / 2)) one_lt_two
    (by have := Real.add_one_le_exp (y / 2); linarith)
  obtain ⟨c, hr, hr'⟩ := exists_isLeast_pow (q := 3) (z := exp (5 * y)) (by norm_num)
    (by have := Real.add_one_le_exp (5 * y); linarith)
  refine ⟨2 ^ (a + 1), 3 ^ (c + 1), (a + 1) * 22, hm, hr, ?_, ?_, ⟨a, rfl, rfl⟩, ⟨c, rfl⟩, ?_⟩
  · push_cast at hm' ⊢; rw [pow_succ]; linarith
  · push_cast at hr' ⊢; rw [pow_succ]; linarith
  · -- `a log 2 < y/2`, so `a < y/(2 log 2) < y` and `22 (a+1) ≤ 32 y` for `y ≥ 2`
    sorry

lemma Parameters.q₂_sq_le (P : Parameters) {s n : ℕ} {y W : ℝ} (hy : 2 ≤ y) (hW : 0 < W)
    (hs : (s : ℝ) ≤ 32 * y) (hn : 99 * P.q₀ * P.d * y ≤ n * Real.log W) :
    ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ W ^ n := by
  have h_prod : (1 : ℝ) ≤ P.q₀ * P.d := by
    have := P.sixty_four_lt_d; have := (NeZero.pos P.q₀); exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)
  rw [Parameters.q₂, ← pow_mul]
  sorry -- `log (q₀ d)^(2(s+6)) = 2 (s+6) log (q₀ d) ≤ 2 (s + 6) q₀ d ≤ n log W`

lemma log_floor_exp_mem_Icc {W : ℝ} (hW : 0 ≤ W) :
    Real.log ⌊exp W⌋₊ ∈ Set.Icc (W - 1) W := by
  have h_one : (1 : ℝ) ≤ ⌊exp W⌋₊ := by exact_mod_cast Nat.floor_pos.2 (Real.one_le_exp hW)
  rw [Set.mem_Icc, Real.le_log_iff_exp_le (by linarith), Real.log_le_iff_le_exp (by linarith),
    Real.exp_sub, div_le_iff₀ (exp_pos 1)]
  exact ⟨by nlinarith [Nat.lt_floor_add_one (exp W), Real.add_one_le_exp 1, exp_one_gt_two],
    Nat.floor_le (exp_pos W).le⟩

lemma exists_isLeast_dvd_and_exp_lt {q : ℕ} {U : ℝ} (hq : 0 < q) (h_le : q ≤ exp U) :
    ∃ b : ℕ, IsLeast {b : ℕ | q ∣ b ∧ exp U < b} b ∧ Real.log b ∈ Set.Icc U (U + 1) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h_lt_iff (c : ℕ) : exp U < (q * c : ℕ) ↔ ⌊exp U / q⌋₊ < c := by
    rw [Nat.floor_lt (by positivity), div_lt_iff₀' hq', Nat.cast_mul]
  have h_lt : exp U < (q * (⌊exp U / q⌋₊ + 1) : ℕ) := (h_lt_iff _).2 (Nat.lt_succ_self _)
  refine ⟨_, ⟨⟨dvd_mul_right .., h_lt⟩, ?_⟩, (Real.le_log_iff_exp_le (by positivity)).2 h_lt.le, ?_⟩
  · rintro _ ⟨⟨c, rfl⟩, hc⟩
    exact Nat.mul_le_mul_left q ((h_lt_iff c).1 hc)
  · have h_floor : q * ⌊exp U / q⌋₊ ≤ exp U := (le_div_iff₀' hq').1 (Nat.floor_le (by positivity))
    rw [Real.log_le_iff_le_exp (by positivity), exp_add, Nat.cast_mul, Nat.cast_succ]
    nlinarith [Real.add_one_le_exp 1, exp_pos U, exp_one_gt_two]

lemma pow_mul_exp_le_exp_pow_six {n : ℕ} {W : ℝ} (hW : 1 ≤ W) (hn : n + 1 ≤ W) :
    W ^ n * exp W ≤ exp (W ^ 6) :=
  calc W ^ n * exp W ≤ exp W ^ n * exp W := by
        gcongr; linarith [Real.add_one_le_exp W]
    _ = exp ((n + 1) * W) := by rw [← exp_nat_mul, ← exp_add]; ring_nf
    _ ≤ exp (W ^ 6) := by
        apply exp_le_exp.2
        calc (n + 1) * W ≤ W * W := by nlinarith
          _ = W ^ 2 := (sq W).symm
          _ ≤ W ^ 6 := pow_le_pow_right₀ hW (by norm_num)

lemma exists_isLeast_dvd_log_log_mem_Icc {q n : ℕ} {W : ℝ} (hq : 0 < q) (hW : 1 ≤ W)
    (hn : n + 1 ≤ W) (hq_le : q ≤ W ^ n) :
    ∃ b : ℕ, IsLeast {b : ℕ | q * ⌊exp W⌋₊ ∣ b ∧ exp (W ^ 6) < b} b ∧
      Real.log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      Real.log (Real.log b) ∈ Set.Icc (6 * Real.log W) (6 * Real.log W + 1) := by
  have hW6 : 1 ≤ W ^ 6 := one_le_pow₀ hW
  have h_step : (q * ⌊exp W⌋₊ : ℕ) ≤ exp (W ^ 6) := by
    calc ((q * ⌊exp W⌋₊ : ℕ) : ℝ) ≤ W ^ n * exp W := by
          push_cast; exact mul_le_mul hq_le (Nat.floor_le (exp_pos W).le) (Nat.cast_nonneg _) (by positivity)
      _ ≤ exp (W ^ 6) := pow_mul_exp_le_exp_pow_six hW hn
  obtain ⟨b, hb, hlog⟩ := exists_isLeast_dvd_and_exp_lt
    (mul_pos hq (Nat.floor_pos.2 (Real.one_le_exp (by linarith)))) h_step
  have hl6 : Real.log (W ^ 6) = 6 * Real.log W := by simp
  refine ⟨b, hb, hlog, ?_, ?_⟩
  · rw [← hl6]; exact Real.log_le_log (by linarith) hlog.1
  · rw [← hl6, Real.log_le_iff_le_exp (by linarith), exp_add, exp_log (by linarith)]
    nlinarith [Real.add_one_le_exp 1, exp_one_gt_two]

lemma ite_mul_div_mem_Icc {x x₁ b : ℕ} (hx : 1 ≤ x) (hx₁ : x ≤ x₁) (hb : x₁ ≤ b) (p : Prop)
    [Decidable p] : (if p then b else x * b / x₁) ∈ Set.Icc 1 b := by
  split_ifs
  exacts [⟨by omega, le_rfl⟩, ⟨Nat.div_pos (hb.trans (Nat.le_mul_of_pos_left b hx)) (by omega),
    Nat.div_le_of_le_mul (Nat.mul_le_mul_right b hx₁)⟩]

lemma exp_five_mul_log {x : ℝ} (hx : 0 < x) : exp (5 * Real.log x) = x ^ 5 := by
  rw [← Real.exp_nat_mul]; simp [exp_log hx]

lemma rpow_div_six_pow_six (x : ℕ) (ε : ℝ) : ((x : ℝ) ^ (ε / 6)) ^ 6 = (x : ℝ) ^ ε := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul x.cast_nonneg]; norm_num

lemma Parameters.exists_prime_log_mem_Icc_mul_star_eq (P : Parameters) {s m M : ℕ} {κ : P.Φ s → ℕ}
    {W L : ℝ} (hm_two : 2 ≤ m) (hL_seven : 7 ≤ L) (hW_sq : W ^ 2 ≤ L)
    (hκ_mem : ∀ τ : P.Φ s, (κ τ : ℝ) ∈ Set.Icc 1 (exp L))
    (hM_mem : (M : ℝ) ∈ Set.Icc (exp L ^ 20) (exp L ^ 22)) (h_cond : (P.q₁ s * P.d : ℕ) ≤ exp L)
    (h_window : ∀ U ∈ Set.Icc (m * L) (24 * m * L), ∃ p : ℕ,
      p.Prime ∧ p ≡ 1 [MOD P.q₂ s ^ 2] ∧ Real.log p ∈ Set.Icc U (U + W)) :
    ∃ (N : ℕ) (y : ℂ), N.Prime ∧ N ≡ 1 [MOD P.q₂ s ^ 2] ∧
      Real.log N ∈ Set.Icc (P.logLevelMin s m κ M L) (P.logLevelMin s m κ M L + √L) ∧
      y ∈ P.E s ∧ IsIntegral ℤ y ∧ y * (starRingEnd ℂ) y = N := by
  obtain ⟨N, hN, h_mod, h_lower, h_upper⟩ :=
    h_window _ (P.logLevelMin_mem_Icc hm_two hL_seven hκ_mem hM_mem h_cond)
  have h_four : 4 ∣ P.q₂ s ^ 2 := by
    sorry -- `4 ∣ q₀ ∣ q₁ d ∣ q₂ ∣ q₂²`
  obtain ⟨y, hy, hint, hyN⟩ := P.exists_mul_star_eq_prime s hN (h_mod.of_dvd h_four)
  refine ⟨N, y, hN, h_mod, ⟨h_lower, ?_⟩, hy, hint, hyN⟩
  have : W ≤ √L := Real.le_sqrt_of_sq_le hW_sq
  linarith

/-! ### Admissible data -/

/-- Admissible data at `x`, `W`: ranks, `s`, `b`, `T`, primes, `(A,B)`, `N`, `π_N`. -/
structure Parameters.IsAdmissibleData (P : Parameters) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (A B : ℤ) (N : ℕ) (β : ℂ) : Prop where
  isLeast_m : IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} m
  isLeast_r : IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} r
  two_pow_eq : 2 ^ s = m ^ 22
  isLeast_b : IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b
  placeClass_eq_neg_one : ∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg s)) σ = -1
  towerDeg_le : (towerDeg s : ℝ) ≤ #T * Real.log b
  sparse : P.IsSparse s ((r + 1 - m) * (5 * r)) T
  levelPrime_prime (i : Fin 2) : (g i).Prime
  levelPrime_modEq_one (i : Fin 2) : g i ≡ 1 [MOD P.q₂ s ^ 2]
  levelPrime_injective : Function.Injective g
  levelPrime_mem (i : Fin 2) : (g i : ℝ) ∈ Set.Icc ((b : ℝ) ^ 10) ((b : ℝ) ^ 11)
  parity : A ≡ B [ZMOD 2]
  norm_eq : A ^ 2 + P.d * B ^ 2 = 4 * (g 0 * g 1 : ℕ)
  N_prime : N.Prime
  N_modEq_one : N ≡ 1 [MOD P.q₂ s ^ 2]
  log_N_mem :
    let κ (τ : P.Φ s) : ℕ := if τ ∈ T then b else x * b / ⌊exp W⌋₊
    Real.log N ∈ Set.Icc (P.logLevelMin s m κ (g 0 * g 1) (Real.log b))
      (P.logLevelMin s m κ (g 0 * g 1) (Real.log b) + √(Real.log b))
  β_mem : β ∈ P.E s
  β_integral : IsIntegral ℤ β
  β_mul_star : β * (starRingEnd ℂ) β = N

/-- The fields of `D` are the given values, with `x₁ = ⌊exp W⌋`. -/
structure Data.HasFields {P : Parameters} (D : Data P) (x : ℕ) (W : ℝ) (m r s b : ℕ)
    (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (A B : ℤ) (N : ℕ) (β : ℂ) : Prop where
  natX_eq : D.natX = x
  natX₁_eq : D.natX₁ = ⌊exp W⌋₊
  natB_eq : D.natB = b
  m_eq : D.m = m
  r_eq : D.r = r
  towerExp_eq : D.towerExp = s
  bPlaces_heq : D.bPlaces ≍ T
  levelPrime_eq : D.levelPrime = g
  piMBarA_eq : D.piMBarA = A
  piMBarB_eq : D.piMBarB = B
  N_eq : D.N = N
  piN_eq : D.piN = β

/-- `W` is a large scale for `y` with exponent `n`. -/
structure Parameters.IsLargeScale (P : Parameters) (n : ℕ) (y W : ℝ) : Prop where
  log_W_le : 100 * (6 * Real.log W + 1) ≤ y
  const_le : 1e12 * P.constantBound ≤ Real.log W
  mul_y_le_W : 2e6 * y ≤ W
  classNumber_le : 2 * classNumberK P.d + 2 ≤ W
  n_pos : 0 < n
  add_one_le : n + 1 ≤ W
  le_mul_log_W : 99 * P.q₀ * P.d * y ≤ n * Real.log W
  pow_le : (5184 * y) ^ n ≤ W
  mul_two_pow_le : 7776 * y * n * 2 ^ n ≤ W

lemma Parameters.exists_eventually_isLargeScale (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∃ n : ℕ, ∀ᶠ x : ℕ in atTop, P.IsLargeScale n (Real.log x) ((x : ℝ) ^ (ε / 6)) := by
  have hε6 : 0 < ε / 6 := by positivity
  obtain ⟨n, hn, hn_pos⟩ : ∃ n : ℕ, 99 * P.q₀ * P.d < n * (ε / 6) ∧ 0 < n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (99 * P.q₀ * P.d / (ε / 6) ⊔ 0)
    refine ⟨n, ?_, ?_⟩
    · have := (le_sup_left.trans_lt hn); rwa [div_lt_iff₀ hε6] at this
    · exact_mod_cast (le_sup_right.trans_lt hn)
  use n
  -- Each requirement is `c · (log x)^j ≤ x^(ε/6)` or `x^(ε/6) → ∞`: polynomial in `log x` vs power of `x`.
  sorry

namespace Parameters.IsLargeScale

variable {P : Parameters} {n s : ℕ} {y W : ℝ}

lemma one_le (h : P.IsLargeScale n y W) : 1 ≤ W := by
  linarith [h.add_one_le, n.cast_nonneg (α := ℝ)]

lemma hundred_le (h : P.IsLargeScale n y W) : 100 ≤ y := by
  linarith [h.log_W_le, Real.log_nonneg h.one_le]

lemma q₂_sq_le (h : P.IsLargeScale n y W) (hs : (s : ℝ) ≤ 32 * y) : ((P.q₂ s ^ 2 : ℕ) : ℝ) ≤ W ^ n :=
  P.q₂_sq_le (by linarith [h.hundred_le]) (one_pos.trans_le h.one_le) hs h.le_mul_log_W

lemma exists_isLeast_dvd_log_log_mem_Icc (h : P.IsLargeScale n y W) (hs : (s : ℝ) ≤ 32 * y) :
    ∃ b : ℕ, IsLeast {c : ℕ | P.q₁ s * ⌊exp W⌋₊ ∣ c ∧ exp (W ^ 6) < c} b ∧
      exp (Real.log b) = b ∧ Real.log b ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) ∧
      Real.log (Real.log b) ∈ Set.Icc (6 * Real.log W) (6 * Real.log W + 1) := by
  have hq₁_le : P.q₁ s ≤ W ^ n := by
    sorry -- `q₁ ∣ q₁ d ∣ q₂ ≤ q₂² ≤ W^n`
  obtain ⟨b, hb, hl⟩ := New.exists_isLeast_dvd_log_log_mem_Icc (NeZero.pos (P.q₁ s)) h.one_le
    h.add_one_le hq₁_le
  exact ⟨b, hb, exp_log ((exp_pos _).trans_lt hb.1.2), hl⟩

end Parameters.IsLargeScale

/-- Admissible data are fields of a `D : Data P`, with `log b ∈ [W⁶, W⁶+1]`. -/
lemma Parameters.IsAdmissibleData.exists_hasFields {P : Parameters} {x n m r s b N : ℕ} {W : ℝ}
    {T : Finset (P.Φ s)} {g : Fin 2 → ℕ} {A B : ℤ} {β : ℂ}
    (h_adm : P.IsAdmissibleData x W m r s b T g A B N β) (h_scale : P.IsLargeScale n (Real.log x) W) :
    ∃ D : Data P, D.HasFields x W m r s b T g A B N β ∧ W - 1 ≤ D.logX₁ ∧
      D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) := by
  -- `logX = log x`, `logX₁ = log ⌊e^W⌋`, `logB = log b`; the ranks agree with the least powers
  -- (`exists_isLeast_two_pow_three_pow`), `b` with the least multiple; the five scale inequalities
  -- follow from `h_scale`; the remaining fields are those of `h_adm`.
  sorry

theorem eventually_exists_data_of_isAdmissibleData (P : Parameters) {ε : ℝ} (hε : 0 < ε)
    (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∀ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (A B : ℤ) (N : ℕ) (β : ℂ),
      P.IsAdmissibleData x ((x : ℝ) ^ (ε / 6)) m r s b T g A B N β →
      ∃ D : Data P, D.HasFields x ((x : ℝ) ^ (ε / 6)) m r s b T g A B N β ∧
        (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧ D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  filter_upwards [h_scale] with x hx m r s b T g A B N β h_adm
  simpa only [rpow_div_six_pow_six] using h_adm.exists_hasFields hx

lemma Parameters.IsLargeScale.exists_isAdmissibleData {P : Parameters} {x n : ℕ} {W : ℝ}
    (h_scale : P.IsLargeScale n (Real.log x) W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ Real.log p ∈ Set.Icc U (U + W)) :
    ∃ (m r s b : ℕ) (T : Finset (P.Φ s)) (g : Fin 2 → ℕ) (A B : ℤ) (N : ℕ) (β : ℂ),
      P.IsAdmissibleData x W m r s b T g A B N β := by
  -- ranks (`exists_isLeast_two_pow_three_pow`), `b` (`exists_isLeast_dvd_log_log_mem_Icc`),
  -- sparse `T` (`exists_isSparse_of_ranks`), primes and `(A,B)` (`exists_prime_pair_norm`),
  -- `N`, `β` (`exists_prime_log_mem_Icc_mul_star_eq`): all windows lie in `[L, 24 m L] ⊂ [W, W^(n+7)]`.
  sorry

/-- **Existence of the data.** For `0 < ε < 1/100` and every large `x` there is `D : Data P` with
`x₁ = ⌊exp (x^(ε/6))⌋`, `b` the least multiple of `q₁ x₁` above `exp (x^ε)`, `m`, `r` least powers. -/
theorem eventually_exists_data (P : Parameters) {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < 1 / 100) :
    ∀ᶠ x : ℕ in atTop, ∃ D : Data P,
      D.natX = x ∧ D.natX₁ = ⌊exp ((x : ℝ) ^ (ε / 6))⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 2 ^ j) ∧ √x ≤ n} D.m ∧
      IsLeast {n : ℕ | (∃ j : ℕ, n = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ n} D.r ∧
      (x : ℝ) ^ (ε / 6) - 1 ≤ D.logX₁ ∧ D.logB ∈ Set.Icc ((x : ℝ) ^ ε) ((x : ℝ) ^ ε + 1) := by
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale hε hε_lt
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ => (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_scale, hW.eventually (exists_prime_modEq_one_log_mem _ (n + 7) h_four),
    eventually_exists_data_of_isAdmissibleData P hε hε_lt] with x hx h_window h_data
  obtain ⟨m, r, s, b, T, g, A, B, N, β, h_adm⟩ := hx.exists_isAdmissibleData h_window
  obtain ⟨D, hf, h_logX₁, h_logB⟩ := h_data m r s b T g A B N β h_adm
  obtain rfl : D.m = m := hf.m_eq
  obtain rfl : D.r = r := hf.r_eq
  obtain rfl : D.natB = b := hf.natB_eq
  obtain rfl : D.towerExp = s := hf.towerExp_eq
  have h_natB : IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp ((x : ℝ) ^ ε) < b} D.natB := by
    simpa only [hf.natX₁_eq, rpow_div_six_pow_six] using h_adm.isLeast_b
  exact ⟨D, hf.natX_eq, hf.natX₁_eq, h_natB, h_adm.isLeast_m, h_adm.isLeast_r, h_logX₁, h_logB⟩

end New
