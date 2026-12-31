import Mathlib
import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.General.NumberTheory.ImaginaryQuadraticField

/-!
# The parameters q₀, d; the field E = K(ζ) ⊂ ℂ, its places and roots of unity (concrete model)

Model. `K = ℚ(i√d)` and `E = K(ζ)`, `ζ = exp(2πi/q₁)`, are *subfields of ℂ* (`IntermediateField ℚ ℂ`).
The infinite places of `E` are the group `(ℤ/q₁ℤ)ˣ` itself: the place `ν` is the embedding
`E → ℂ` that fixes `K` and sends `ζ ↦ exp(2πi ν/q₁)`; it is evaluated on a polynomial
representative `y = ∑ cₖ ζᵏ` (`cₖ ∈ K`) by `∑ cₖ exp(2πi kν/q₁)` (`New.Parameters.phi`).
Complex conjugation is `star`. Counting places is Euler's totient `φ(q₁) = towerDeg s · φ(q₀)`.
The root discriminant is read off the covolume of the Minkowski lattice of integers in `ℂ^Φ`
(`New.Parameters.rootDisc`), and the class number of `K` is the number of reduced binary
quadratic forms of discriminant `-d` (`New.classNumberK`).

Replaced abstract objects: `InfinitePlace E` → `(ZMod q₁)ˣ`; `Gal(E/K)` → same group acting on `ζ` by
`ζ ↦ ζ^ν`; `CyclotomicField` → subfield `ℚ⟮i√d, ζ⟯ ⊂ ℂ`; discriminant → covolume;
class group of `K` → reduced forms.
-/

noncomputable section

open Complex Real Finset
open scoped Real

/-- The fixed parameters: a multiple `q₀` of `18480 = 16 · 3 · 5 · 7 · 11` and a prime `d` with
`d ≡ q₀/2 - 1 mod q₀`, stated as: `q₀ ∣ 2 (d + 1)` but `q₀ ∤ d + 1`. -/
structure New.Parameters where
  /-- The modulus `q₀`. -/
  q₀ : ℕ
  /-- The prime `d` with `K = ℚ(√-d)`. -/
  d : ℕ
  dvd_q₀ : 18480 ∣ q₀
  d_prime : d.Prime
  q₀_dvd_and_not_dvd : q₀ ∣ 2 * (d + 1) ∧ ¬q₀ ∣ d + 1

namespace New.Parameters

variable (P : Parameters) (s : ℕ)

instance : Fact P.d.Prime := ⟨P.d_prime⟩

instance : NeZero P.q₀ := ⟨by
  rintro h; have := P.dvd_q₀; rw [h] at this; norm_num at this⟩

/-- `d ≡ 7 mod 8`: `d + 1` is an odd multiple of `q₀/2` and `16 ∣ q₀`. -/
instance instPrimeSevenModEight : PrimeSevenModEight P.d where
  out := P.d_prime
  mod_eight := by
    -- `16 ∣ q₀ ∣ 2 (d+1)` gives `8 ∣ d + 1`
    have h : 16 ∣ 2 * (P.d + 1) :=
      ((by norm_num : 16 ∣ 18480).trans P.dvd_q₀).trans P.q₀_dvd_and_not_dvd.1
    omega

/-- `l₀ = 3 ^ (⌊log₃ s⌋ + 4)`: for `s ≥ 1` the least power of `3` above `27 s`. -/
def _root_.New.l₀ (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 4)

lemma _root_.New.mul_lt_l₀ (s : ℕ) : 27 * s < l₀ s := by
  have h_log : s < 3 ^ (Nat.log 3 s + 1) := Nat.lt_pow_succ_log_self (by norm_num) s
  rw [l₀, pow_add] at *
  omega

lemma _root_.New.l₀_le_mul {s : ℕ} (hs : s ≠ 0) : l₀ s ≤ 81 * s := by
  have h_log : 3 ^ Nat.log 3 s ≤ s := Nat.pow_log_le_self 3 hs
  rw [l₀, pow_add]
  omega

/-- The ratio `q₁ / q₀ = 3 l₀ 2 ^ s`. -/
def _root_.New.towerDeg (s : ℕ) : ℕ := 3 ^ (Nat.log 3 s + 5) * 2 ^ s

instance (s : ℕ) : NeZero (towerDeg s) := ⟨by unfold towerDeg; positivity⟩

lemma _root_.New.towerDeg_eq (s : ℕ) : towerDeg s = 3 * l₀ s * 2 ^ s := by
  rw [towerDeg, l₀, ← pow_succ']

/-- The order `q₁ = q₀ · towerDeg s` of `ζ`. -/
abbrev q₁ : ℕ := P.q₀ * towerDeg s

instance : NeZero (P.q₁ s) := ⟨by have := P.instNeZeroQ₀; positivity⟩

lemma two_dvd_q₀ : 2 ∣ P.q₀ := (by norm_num : 2 ∣ 18480).trans P.dvd_q₀

lemma three_dvd_q₀ : 3 ∣ P.q₀ := (by norm_num : 3 ∣ 18480).trans P.dvd_q₀

/-- Every prime `p ∣ q₁` divides `(d+1)/4`, the norm of `(1+√-d)/2`. Pure divisibility. -/
lemma dvd_d_add_one_div_four_of_dvd_q₁ {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) :
    p ∣ (P.d + 1) / 4 := by
  have h_dvd_q₀ : p ∣ P.q₀ := by
    obtain h_left | h_three | h_two := (hp.dvd_mul.1 hp_dvd).imp_right hp.dvd_mul.1
    · exact h_left
    · exact (hp.dvd_of_dvd_pow h_three).trans P.three_dvd_q₀
    · exact (hp.dvd_of_dvd_pow h_two).trans P.two_dvd_q₀
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : p ∣ 2 * (P.d + 1) := h_dvd_q₀.trans P.q₀_dvd_and_not_dvd.1
  rw [show 2 * (P.d + 1) = 2 ^ 3 * ((P.d + 1) / 4) by omega] at h_dvd
  obtain h_two | h_quot := hp.dvd_mul.1 h_dvd
  · exact (hp.dvd_of_dvd_pow h_two).trans (by omega)
  · exact h_quot

lemma sixty_four_lt_d : 64 < P.d := by
  have h_le : 18480 ≤ 2 * (P.d + 1) := Nat.le_of_dvd (by omega)
    (P.dvd_q₀.trans P.q₀_dvd_and_not_dvd.1)
  omega

/-- For each prime `p ∣ q₁`, the Legendre symbol `(p/d) = 1` (quadratic reciprocity with
`d ≡ -1 mod 4p`): `p` splits in `K`. -/
lemma chiK_eq_one_of_dvd {p s : ℕ} (hp : p.Prime) (hp_dvd : p ∣ P.q₁ s) : chiK P.d p = 1 := by
  have hp_pos : 0 < p := hp.pos
  have h_mod_eight : P.d % 8 = 7 := PrimeSevenModEight.mod_eight
  have h_dvd : 4 * p ∣ P.d + 1 := Nat.mul_dvd_of_dvd_div (by omega)
    (P.dvd_d_add_one_div_four_of_dvd_q₁ hp hp_dvd)
  have h_mod : P.d % (4 * p) = 4 * p - 1 := (Nat.mod_eq_sub_iff one_pos (by omega)).2 h_dvd
  -- Jacobi symbol `(p / d)` depends on `d mod 4p`; `d ≡ -1`, and `(p / (4p-1)) = (4p/(4p-1)) = 1`.
  sorry

lemma thirteen_le_of_chiK_ne_one {p : ℕ} (hp : p.Prime) (h_ne : chiK P.d p ≠ 1) : 13 ≤ p := by
  by_contra h_lt
  have h_dvd : p ∣ 18480 := by interval_cases p <;> trivial
  exact h_ne (P.chiK_eq_one_of_dvd hp (h_dvd.trans (P.dvd_q₀.mul_right (towerDeg 0))))

/-- The number `q₂ = (q₀ d) ^ (s + 6)`; the three primes of the data are `≡ 1` modulo `q₂²`. -/
def q₂ : ℕ := (P.q₀ * P.d) ^ (s + 6)

instance : NeZero (P.q₂ s) := ⟨by
  unfold q₂; have := P.d_prime.pos; have := P.instNeZeroQ₀.out; positivity⟩

lemma q₁_mul_d_dvd_q₂ {P : Parameters} {s : ℕ} : P.q₁ s * P.d ∣ P.q₂ s := by
  have h_six : 3 * 2 ∣ P.q₀ * P.d := ((by norm_num : 3 * 2 ∣ 18480).trans P.dvd_q₀).mul_right _
  calc P.q₁ s * P.d = P.q₀ * P.d * (3 ^ (Nat.log 3 s + 5) * 2 ^ s) := mul_right_comm ..
    _ ∣ P.q₀ * P.d * (3 ^ (s + 5) * 2 ^ (s + 5)) := by
        gcongr
        · exact Nat.log_le_self 3 s |>.trans (Nat.le_add_right ..) |> fun h => by omega
        · omega
    _ ∣ P.q₀ * P.d * (P.q₀ * P.d) ^ (s + 5) := by grw [← mul_pow, h_six]
    _ = P.q₂ s := (pow_succ' ..).symm

lemma coprime_q₁_d : (P.q₁ s).Coprime P.d := by
  refine (P.d_prime.coprime_iff_not_dvd.2 fun h_dvd ↦ ?_).symm
  simpa [chiK, ZMod.natCast_self] using P.chiK_eq_one_of_dvd P.d_prime h_dvd

/-! ### The fields `K`, `E` inside ℂ -/

/-- `K = ℚ(i√d) ⊂ ℂ`. -/
abbrev K : IntermediateField ℚ ℂ := QuadField P.d

/-- The chosen primitive `q₁`-th root of unity `ζ = exp(2πi/q₁)`. -/
def ζ : ℂ := Complex.exp (2 * π * I / (P.q₁ s : ℂ))

/-- `E = K(ζ) = ℚ(i√d, ζ)`, a subfield of ℂ. -/
def E : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {I * (Real.sqrt P.d : ℂ), P.ζ s}

lemma K_le_E : P.K ≤ P.E s := by sorry -- `i√d ∈ E`, and `K = ℚ⟮i√d⟯` is the smallest such

lemma ζ_mem_E : P.ζ s ∈ P.E s := IntermediateField.subset_adjoin ℚ _ (by simp)

lemma isPrimitiveRoot_zeta : IsPrimitiveRoot (P.ζ s) (P.q₁ s) := by
  simpa [ζ] using Complex.isPrimitiveRoot_exp (P.q₁ s) (NeZero.ne _)

/-- Complex conjugation maps `E` to itself (`E ⊂ ℚ(ζ_{q₁ d})` is abelian over `ℚ`, hence CM). -/
lemma conj_mem_E {y : ℂ} (hy : y ∈ P.E s) : (starRingEnd ℂ) y ∈ P.E s := by
  sorry -- `conj (i√d) = -i√d ∈ K` and `conj ζ = ζ⁻¹ ∈ E` (`star_zeta`), conj is a field map

/-- The set of infinite places of `E` is the group `(ℤ/q₁)ˣ`; the place `ν` is the embedding
`ζ ↦ exp(2πi ν/q₁)` over `K`. -/
protected abbrev Φ : Type := (ZMod (P.q₁ s))ˣ

instance : Fintype (P.Φ s) := inferInstance
instance : CommGroup (P.Φ s) := inferInstance

/-- The identification of the places with `(ℤ/q₁)ˣ` is the identity. -/
def placeMulEquiv : P.Φ s ≃* (ZMod (P.q₁ s))ˣ := MulEquiv.refl _

/-- Every element of `E = K(ζ)` is a polynomial in `ζ` with coefficients in `K`. -/
lemma exists_poly_repr (y : P.E s) :
    ∃ c : ℕ → P.K, (∃ n, ∀ k ≥ n, c k = 0) ∧ (y : ℂ) = ∑ k ∈ range (P.q₁ s), (c k : ℂ) * P.ζ s ^ k := by
  sorry -- `ζ` is algebraic of degree `φ(q₁)` over `K`, so `K(ζ) = K[ζ] = span (ζᵏ)`

/-- The embedding `Φ v : E → ℂ` at the place `v ∈ (ℤ/q₁)ˣ`: on `∑ cₖ ζᵏ` it is `∑ cₖ ζ^{kν}`. -/
def phi (v : P.Φ s) (y : P.E s) : ℂ :=
  let c := Classical.choose (P.exists_poly_repr s y)
  ∑ k ∈ range (P.q₁ s), (c k : ℂ) * P.ζ s ^ (k * ((v : ZMod (P.q₁ s)).val))

/-- `Φ v` is well defined (independent of the polynomial representative), a field homomorphism
fixing `K`. -/
lemma phi_mul_hom (v : P.Φ s) (y z : P.E s) : P.phi s v (y * z) = P.phi s v y * P.phi s v z := by
  sorry -- representatives multiply modulo `Φ_{q₁}`, which has all `ζ^ν` as roots (`v` a unit)

lemma phi_add_hom (v : P.Φ s) (y z : P.E s) : P.phi s v (y + z) = P.phi s v y + P.phi s v z := by
  sorry

@[simp]
lemma phi_algebraMap (v : P.Φ s) (x : P.K) (hx : (x : ℂ) ∈ P.E s) :
    P.phi s v ⟨x, hx⟩ = x := by
  sorry -- representative `c 0 = x`, other `c k = 0`

/-- A place acts on `ζ` by the power that names it: `Φ_ν(ζ) = exp(2πi ν/q₁)`. -/
lemma phi_zeta (v : P.Φ s) :
    P.phi s v ⟨P.ζ s, P.ζ_mem_E s⟩ = P.ζ s ^ ((v : ZMod (P.q₁ s)).val) := by
  sorry -- representative `c 1 = 1`

/-- The Galois action of the place `v`, as a self-map of `E` (conjugates stay in `E`). -/
def galOfPlace (v : P.Φ s) (y : P.E s) : P.E s :=
  ⟨P.phi s v y, by sorry⟩ -- a polynomial in `ζ^ν ∈ E` with coefficients in `K`

lemma phi_mul (v v' : P.Φ s) (x : P.E s) :
    P.phi s (v * v') x = P.phi s v (P.galOfPlace s v' x) := by
  sorry -- `ζ^{k ν ν'}`: compose the substitutions `ζ ↦ ζ^{ν'}` then `ζ ↦ ζ^{ν}`

/-- The number `q₀ = q₁ / towerDeg s` and the totient: `φ(q₁) = towerDeg s · φ(q₀)`. -/
lemma totient_q₁ : (P.q₁ s).totient = towerDeg s * P.q₀.totient := by
  -- `q₁` and `q₀` have the same prime factors (`2, 3 ∣ q₀`), and `φ(n) = n ∏_{p ∣ n} (1 - 1/p)`.
  sorry

/-- The number of infinite places of `E` is `towerDeg s · φ(q₀)`. -/
lemma numInfPlaces_E (s : ℕ) : Fintype.card (P.Φ s) = towerDeg s * P.q₀.totient := by
  rw [ZMod.card_units_eq_totient]; exact P.totient_q₁ s

/-- Exactly `towerDeg s` places have class `1` modulo `q₀`: the kernel of `(ℤ/q₁)ˣ → (ℤ/q₀)ˣ`. -/
def placeClass {s m : ℕ} (d : m ∣ P.q₁ s) : P.Φ s →* (ZMod m)ˣ :=
  ZMod.unitsMap d

lemma card_placeClass_eq_one_eq_towerDeg (h_dvd : P.q₀ ∣ P.q₁ s) :
    #{v : P.Φ s | P.placeClass h_dvd v = 1} = towerDeg s := by
  -- `unitsMap` is onto `(ℤ/q₀)ˣ` (CRT), so the kernel has `φ(q₁)/φ(q₀)` elements.
  have h_index : (P.placeClass h_dvd).ker.index = P.q₀.totient := by
    simp [placeClass, Subgroup.index_ker, ZMod.unitsMap_surjective]
  sorry

/-- The place named by an integer `ν`: its residue class if prime to `q₁`, else the identity. -/
def placeOfInt (ν : ℤ) : P.Φ s :=
  if h : IsUnit (Int.cast ν : ZMod (P.q₁ s)) then h.unit else 1

/-- `star ζ = ζ⁻¹`: complex conjugation inverts `ζ` (`|exp(iθ)| = 1`). -/
@[simp]
lemma star_zeta : (starRingEnd ℂ) (P.ζ s) = (P.ζ s)⁻¹ := by
  have h_norm : ‖P.ζ s‖ = 1 := (P.isPrimitiveRoot_zeta s).norm'_eq_one (NeZero.ne _)
  exact (Complex.inv_eq_conj h_norm).symm

lemma two_pow_dvd_q₁ : 2 ^ (s + 1) ∣ P.q₁ s :=
  (dvd_of_eq (pow_succ' 2 s)).trans (mul_dvd_mul P.two_dvd_q₀ (dvd_mul_left _ _))

lemma placeOfInt_pow {ν : ℤ} (i : ℕ) : P.placeOfInt s ν ^ i = P.placeOfInt s (ν ^ i) := by
  by_cases h_unit : IsUnit (ν : ZMod (P.q₁ s))
  · have h_eq : (h_unit.pow i).unit = h_unit.unit ^ i := Units.ext (by simp)
    simp [placeOfInt, h_unit, h_unit.pow i, h_eq]
  · cases i <;> simp [placeOfInt, h_unit]

lemma placeMulEquiv_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    (P.placeMulEquiv s (P.placeOfInt s ν) : ZMod (P.q₁ s)) = ν := by
  have h_two : IsCoprime 2 ν := h_cop.symm.mono (mod_cast P.two_dvd_q₀) dvd_rfl
  have h_three : IsCoprime 3 ν := h_cop.symm.mono (mod_cast P.three_dvd_q₀) dvd_rfl
  have h_unit : IsUnit (ν : ZMod (P.q₁ s)) := by
    simp [towerDeg, ZMod.isUnit_iff_coprime, ZMod.coe_int_isUnit_iff_isCoprime,
      IsCoprime.mul_left_iff, IsCoprime.pow_left, h_cop.symm, h_two, h_three]
  simp [placeOfInt, placeMulEquiv, h_unit]

lemma placeClass_placeOfInt {ν : ℤ} (h_cop : IsCoprime ν P.q₀) {m : ℕ} {h_dvd : m ∣ P.q₁ s} :
    (P.placeClass h_dvd (P.placeOfInt s ν) : ZMod m) = ν := by
  simp [placeClass, ZMod.unitsMap_val, placeMulEquiv_placeOfInt (s := s) h_cop, h_dvd]
  sorry

/-- The place named by `ν` (prime to `q₀`) sends `ζ ↦ ζ^ν`. -/
lemma galOfPlace_placeOfInt_zeta {ν : ℤ} (h_cop : IsCoprime ν P.q₀) :
    P.phi s (P.placeOfInt s ν) ⟨P.ζ s, P.ζ_mem_E s⟩ = P.ζ s ^ ν := by
  rw [phi_zeta]
  sorry -- exponent `(ν mod q₁).val` and `ζ^{q₁} = 1`

/-- No power of `d` is `≡ -1 mod q₀`: `d² ≡ 1` there, and `d, 1 ≠ -1`. -/
lemma d_pow_ne_neg_one (n : ℕ) : (P.d : ZMod P.q₀) ^ n ≠ -1 := by
  obtain ⟨w, hw⟩ : Odd P.d := P.d_prime.odd_of_ne_two (P.sixty_four_lt_d.trans' (by norm_num)).ne'
  have hd : (P.d : ZMod P.q₀) = 2 * w + 1 := by simp [hw]
  have h_zero : 2 * (P.d + 1 : ZMod P.q₀) = 0 :=
    mod_cast (ZMod.natCast_eq_zero_iff _ _).2 P.q₀_dvd_and_not_dvd.1
  have h_ne : (P.d + 1 : ZMod P.q₀) ≠ 0 :=
    mod_cast (ZMod.natCast_eq_zero_iff _ _).not.2 P.q₀_dvd_and_not_dvd.2
  have h_sq : (P.d : ZMod P.q₀) ^ 2 = 1 := by linear_combination (P.d + 1) * hd + w * h_zero
  induction n using Nat.twoStepInduction with
  | zero => exact fun h_one ↦ h_ne (by linear_combination hd + (w + 1) * h_one)
  | one => exact fun h_one ↦ h_ne (by linear_combination h_one)
  | more n ih _ => simpa [pow_add, h_sq] using ih

@[simp]
lemma placeClass_placeOfInt_eq_neg_one_iff {ν : ℤ} (h_dvd : P.q₀ ∣ P.q₁ s) :
    P.placeClass h_dvd (P.placeOfInt s ν) = -1 ↔ (ν : ZMod P.q₀) = -1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h_val : (if IsUnit (ν : ZMod (P.q₁ s)) then (ν : ZMod P.q₀) else 1) = -1 := by
      simpa [placeOfInt, apply_dite, placeClass, Units.ext_iff, ZMod.unitsMap_val] using h
    split_ifs at h_val
    · exact h_val
    · exact absurd h_val (by simpa using P.d_pow_ne_neg_one 0)
  · have h_cop : IsCoprime ν P.q₀ := ((ZMod.coe_int_isUnit_iff_isCoprime ..).1 (by simp [h])).symm
    simp [Units.ext_iff, placeClass_placeOfInt h_cop, h]

/-! ### Roots of unity and norms -/

/-- Every root of unity of `E` is `ζ^k`, `k < q₁`. Concretely: if `y ∈ E` has `yⁿ = 1`, then the
order of `y` divides `lcm(q₁, 2)·d`-torsion of `ℚ(ζ_{q₁ d})` (size `q₁ d`); if `y^{q₁} ≠ 1`, then `E`
would contain a primitive `d`-th root, forcing `φ(d)φ(q₁) ≤ [E:ℚ] = 2φ(q₁)`, i.e. `d ≤ 3`. -/
lemma exists_zeta_pow_eq {y : ℂ} (hy_mem : y ∈ P.E s) (hy : IsOfFinOrder y) :
    ∃ k < P.q₁ s, P.ζ s ^ k = y := by
  -- degree count `φ(d) φ(q₁) ≤ 2 φ(q₁)` through the Vandermonde/Gram of the embeddings of ℚ(ζ_n)
  sorry

/-- The product of the images of `y` under all places is the relative norm `E → K`, namely the
determinant of the `K`-linear map `z ↦ y z` on the basis `1, ζ, …, ζ^{φ(q₁)-1}`; in particular it
lies in `K`. -/
def normEK (y : P.E s) : ℂ := ∏ v : P.Φ s, P.phi s v y

lemma normEK_mem_K (y : P.E s) : P.normEK s y ∈ P.K := by
  sorry -- symmetric function of the conjugates; invariant under `ζ ↦ ζ^ν`, the Galois group of `E/K`

lemma prod_phi_eq_det (y : P.E s) :
    P.normEK s y = LinearMap.det (LinearMap.mulLeft P.K (⟨y, y.2⟩ : P.E s)) := by
  sorry -- eigenvalues of multiplication by `y` on `E` over `K` are the `phi v y`

lemma norm_zeta_eq_one : P.normEK s ⟨P.ζ s, P.ζ_mem_E s⟩ = 1 := by
  -- ∏_{ν ∈ (ℤ/q₁)ˣ} ζ^ν = ζ^{∑ν} and `∑ ν ≡ 0 mod q₁` (`ν ↔ q₁ - ν`, `q₁ ≥ 3`)
  sorry

/-- Cyclotomic polynomial of order `q₁` is irreducible over `K`: `[E:K] = φ(q₁)`. -/
lemma irreducible_cyclotomic : Irreducible (Polynomial.cyclotomic (P.q₁ s) P.K) := by
  sorry -- `E ⊂ ℚ(ζ_{q₁ d})`, and `gcd(q₁, d) = 1`, `ℚ(√-d) ⊂ ℚ(ζ_d)`: degrees multiply

/-! ### The root discriminant, as a covolume -/

/-- The ring of integers of `E`: algebraic integers lying in `E`. -/
def integersE : Subring ℂ := integralClosure ℤ ℂ ⊓ (P.E s).toSubfield.toSubring

/-- Minkowski embedding `y ↦ (Φ v y)_v ∈ ℂ^Φ`, as an additive map on `E`. -/
def minkowski (y : P.E s) : P.Φ s → ℂ := fun v => P.phi s v y

/-- The Minkowski lattice of integers `{(Φ v y)_v : y ∈ 𝓞_E} ⊂ ℂ^Φ`. -/
def minkowskiLattice : AddSubgroup (P.Φ s → ℂ) :=
  AddSubgroup.map
    { toFun := fun y : {y : P.E s // (y : ℂ) ∈ P.integersE s} => P.minkowski s y.1
      map_zero' := by sorry
      map_add' := fun a b => by sorry } ⊤

/-- The number of infinite places `f = φ(q₁)` of `E`, i.e. half its degree. -/
abbrev f : ℕ := Nat.totient (P.q₁ s)

/-- The root discriminant `rd_E = |disc E|^{1/[E:ℚ]}`, read as `(2^f · covol(Minkowski lattice))^{1/f}`
(the covolume in `ℂ^f ≅ ℝ^{2f}` is `2^{-f} √|disc|`, so `√|disc|^{1/f} = rd_E`). -/
def rootDisc : ℝ :=
  (2 ^ P.f s * ZLattice.covolume (P.minkowskiLattice s).toIntSubmodule MeasureTheory.volume) ^
    ((1 : ℝ) / P.f s)

/-- The real constant `Ω = exp(γ - Re L'/L(1, χ_K)) · 2π / rd_E`; here
`chowlaSelbergConst d = γ - Re L'/L(1, χ_K)`, `χ_K = (· / d)`. -/
def bigOmega : ℝ := Real.exp (chowlaSelbergConst P.d) * (2 * π / P.rootDisc s)

/-! ### Cyclotomic polynomials: counting places by degrees -/

/-- Substituting `X ^ (p ^ k)` in `Φ_N` gives `Φ_{N p^k}` when `p ∣ N`: the roots of `Φ_{N p^k}` are
the `p^k`-th roots of the primitive `N`-th roots of unity. -/
lemma expand_pow_cyclotomic {p N : ℕ} (hp : p.Prime) (hpN : p ∣ N) (k : ℕ) :
    Polynomial.expand ℂ (p ^ k) (Polynomial.cyclotomic N ℂ) = Polynomial.cyclotomic (N * p ^ k) ℂ := by
  sorry -- induct on `k` with `Polynomial.cyclotomic_expand_eq_cyclotomic` (one factor `p` at a time)

lemma expand_towerDeg_cyclotomic :
    Polynomial.expand ℂ (towerDeg s) (Polynomial.cyclotomic P.q₀ ℂ) =
      Polynomial.cyclotomic (P.q₁ s) ℂ := by
  sorry -- `towerDeg s = 3^c 2^s`, apply `expand_pow_cyclotomic` for `3` then `2` (both divide `q₀`)

/-- Place `v` acts on `ζ` by the power `v` (as an integer in `[0, q₁)`): the exponent `(v : ZMod q₁).val`. -/
lemma galOfPlace_zeta (v : P.Φ s) :
    P.phi s v ⟨P.ζ s, P.ζ_mem_E s⟩ = P.ζ s ^ ((v : ZMod (P.q₁ s)).val) := P.phi_zeta s v

/-- The place `-1 ∈ (ℤ/q₁)ˣ` is complex conjugation: `ζ ↦ ζ⁻¹ = conj ζ` and `K` is fixed up to
conjugation; so `phi (-1) y = conj y`. This is the CM structure. -/
lemma phi_neg_one (y : P.E s) : P.phi s (-1) y = (starRingEnd ℂ) y := by
  sorry -- on `∑ cₖ ζᵏ` with `cₖ ∈ K`: `conj` acts on `K = ℚ(i√d)` and sends `ζᵏ ↦ ζ^{-k}`

/-- Reality: `conj (phi v y) = phi (-v) y`, so the places come in conjugate pairs `{v, -v}`. -/
lemma conj_phi (v : P.Φ s) (y : P.E s) : (starRingEnd ℂ) (P.phi s v y) = P.phi s (-v) y := by
  sorry -- from `phi_neg_one` and `phi_mul`

/-- The norm `E → K` as the product of the `φ(q₁)` conjugates, in the original's name. -/
lemma prod_phi_eq_norm (y : P.E s) : ∏ v : P.Φ s, P.phi s v y = P.normEK s y := rfl

/-- `E` sits in the cyclotomic field of conductor `q₁ d` (inside `ℂ`): `i√d` is a Gauss sum of the
quadratic character mod `d`, i.e. a combination of powers of `exp(2πi/d)`. -/
lemma E_le_cyclotomic : P.E s ≤ IntermediateField.adjoin ℚ {Complex.exp (2 * π * I / ((P.q₁ s * P.d : ℕ) : ℂ))} := by
  sorry -- `ζ = ω^d`, and `i√d = ∑_{a mod d} (a/d) exp(2πi a/d)` (Gauss sum, `ω^{q₁}` primitive `d`-th root)

end New.Parameters

/-! ### Class number of `K` as a count of reduced binary quadratic forms -/

namespace New

/-- Reduced primitive positive-definite binary quadratic forms `a x² + b xy + c y²` of discriminant
`-d`: `b² - 4ac = -d`, `|b| ≤ a ≤ c`, and `b ≥ 0` if `|b| = a` or `a = c`. Gauss: these are the
ideal classes of `K = ℚ(√-d)` (for `d ≡ 3 mod 4` prime, every form is primitive). -/
def reducedForms (d : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.Icc (0 : ℤ) d ×ˢ Finset.Icc (-(d : ℤ)) d ×ˢ Finset.Icc (0 : ℤ) d)).filter fun t =>
    t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(d : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
    (0 ≤ t.2.1 ∨ (|t.2.1| < t.1 ∧ t.1 < t.2.2))

/-- The class number `h_K` of `K = ℚ(√-d)`: the number of reduced forms of discriminant `-d`. -/
def classNumberK (d : ℕ) : ℕ := (reducedForms d).card

end New

end
