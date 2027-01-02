import Lib.Analytic.ZeroSymmetry

/-!
# Gauss sums of primitive characters and the Pólya–Vinogradov bound

Model: a character mod `q` is a vector `(χ(a))_a ∈ ℂ^q`; the additive characters `a ↦ e(ab/q)` form
the (unnormalised unitary) Fourier matrix `F`. Then
* **Parseval** `‖F u‖² = q ‖u‖²` (orthogonality of the rows of `F`) together with the eigen-relation
  `F χ = τ(χ) χ̄` for primitive `χ` gives `|τ(χ)|² = q`;
* the inverse relation expresses `χ(v)` as `τ(χ̄)⁻¹ ∑_b χ̄(b) e(bv/q)`, so a partial sum of `χ` is a
  combination of geometric sums `∑_v e(b/q)^v`, each bounded by `1/(2·min(x,1−x))`, `x = b/q`
  (Jordan's inequality `sin(πy) ≥ 2y`), and the combination is `√q` times a harmonic sum.
* a non-primitive `χ` is reduced to its primitive part by the Möbius sieve over `gcd(v, q/M)`.

Exports: `norm_gaussSum_of_isPrimitive`, `norm_sum_stdAddChar_pow_le`, `norm_sum_le_of_isPrimitive`,
`card_divisors_le_two_mul_sqrt`, `sum_eq_sum_divisors_of_changeLevel_eq`, `polya_vinogradov`.

Sources: Pólya 1918, Vinogradov 1918; Davenport, *Multiplicative Number Theory*, ch. 23;
Montgomery–Vaughan, *MNT I*, Thm 9.18 (cited from memory).
-/

open Complex Finset DirichletCharacter Real ZMod ArithmeticFunction Moebius NeZero Nat

namespace New

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-! ### Fourier matrix and Parseval -/

/-- Orthogonality of the rows of the Fourier matrix: `∑_a e(a(x − y)/q) = q·[x = y]`. -/
lemma sum_stdAddChar_mul_sub (x y : ZMod q) :
    ∑ a : ZMod q, stdAddChar (a * (x - y)) = if x = y then (q : ℂ) else 0 := by
  classical
  rw [AddChar.sum_mulShift _ (isPrimitive_stdAddChar q)]
  by_cases h : x = y <;> simp [h, sub_eq_zero, ZMod.card]

/-- **Parseval for `ZMod q`.** `∑_a |∑_x f(x) e(ax/q)|² = q ∑_x |f(x)|²`. -/
lemma sum_norm_sq_fourier (f : ZMod q → ℂ) :
    ∑ a : ZMod q, ‖∑ x : ZMod q, f x * stdAddChar (a * x)‖ ^ 2 = q * ∑ x : ZMod q, ‖f x‖ ^ 2 := by
  classical
  have key (a x y : ZMod q) :
      stdAddChar (a * x) * (starRingEnd ℂ) (stdAddChar (a * y)) = stdAddChar (a * (x - y)) := by
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1; ring
  -- `‖S a‖² = S a · conj (S a)` expanded into a double sum over `x, y`
  have h1 (a : ZMod q) : (((‖∑ x : ZMod q, f x * stdAddChar (a * x)‖ ^ 2 : ℝ)) : ℂ) =
      ∑ x : ZMod q, ∑ y : ZMod q, f x * (starRingEnd ℂ) (f y) * stdAddChar (a * (x - y)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← key a x y, map_mul (starRingEnd ℂ)]
    ring
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [h1]
  have h2 : ∑ a : ZMod q, ∑ x : ZMod q, ∑ y : ZMod q,
        f x * (starRingEnd ℂ) (f y) * stdAddChar (a * (x - y)) =
      ∑ x : ZMod q, ∑ y : ZMod q, f x * (starRingEnd ℂ) (f y) * (if x = y then (q : ℂ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.mul_sum, sum_stdAddChar_mul_sub]
  rw [h2]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Complex.mul_conj']
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  push_cast; ring

/-- For a unit `a` the value `χ(a)` lies on the unit circle; for a non-unit it is `0`. -/
lemma norm_apply_eq_ite (a : ZMod q) : ‖χ a‖ = if IsUnit a then 1 else 0 := by
  split_ifs with ha
  · have h : χ a * χ⁻¹ a = 1 := by rw [← MulChar.mul_apply, mul_inv_cancel, MulChar.one_apply ha]
    have h1 := χ.norm_le_one a
    have h2 := χ⁻¹.norm_le_one a
    have h3 : ‖χ a‖ * ‖χ⁻¹ a‖ = 1 := by rw [← norm_mul, h, norm_one]
    nlinarith [norm_nonneg (χ a), norm_nonneg (χ⁻¹ a)]
  · rw [MulChar.map_nonunit _ ha, norm_zero]

lemma norm_inv_apply (a : ZMod q) : ‖χ⁻¹ a‖ = ‖χ a‖ := by
  rw [norm_apply_eq_ite, norm_apply_eq_ite]

lemma sum_norm_sq_char_pos : 0 < ∑ x : ZMod q, ‖χ x‖ ^ 2 := by
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun x : ZMod q ↦ ‖χ x‖ ^ 2)
    (fun x _ ↦ by positivity) (Finset.mem_univ 1))
  simp

/-- **`|τ(χ)| = √q` for primitive `χ`.** Parseval applied to the vector `(χ(x))_x`, whose Fourier
transform is `a ↦ χ̄(a) τ(χ)` (`gaussSum_mulShift_of_isPrimitive`). -/
lemma norm_gaussSum_of_isPrimitive (hχ : χ.IsPrimitive) : ‖gaussSum χ stdAddChar‖ = √q := by
  have hP := sum_norm_sq_fourier (q := q) (fun x ↦ χ x)
  have hS (a : ZMod q) : ∑ x : ZMod q, χ x * stdAddChar (a * x) =
      χ⁻¹ a * gaussSum χ stdAddChar := by
    rw [← gaussSum_mulShift_of_isPrimitive (e := stdAddChar) hχ a]
    simp [gaussSum, AddChar.mulShift_apply]
  simp_rw [hS, norm_mul, mul_pow, ← Finset.sum_mul, norm_inv_apply] at hP
  have hc := sum_norm_sq_char_pos (χ := χ)
  have h_sq : ‖gaussSum χ stdAddChar‖ ^ 2 = q := by
    refine mul_right_cancel₀ hc.ne' ?_
    linarith [hP]
  rw [← h_sq, Real.sqrt_sq (norm_nonneg _)]

/-! ### Geometric sums over the roots of unity -/

/-- Jordan's inequality in the form: `‖e(k/q) − 1‖ ≥ 4 min(x, 1 − x)` for `x = k/q ∈ [0,1]`. -/
lemma four_mul_min_le_norm_stdAddChar_sub_one {k : ZMod q} {x : ℝ} (hx : (k.val : ℝ) = q * x)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 4 * min x (1 - x) ≤ ‖stdAddChar k - 1‖ := by
  have hq : (q : ℝ) ≠ 0 := NeZero.ne _
  -- `‖e(θ) − 1‖ = 2 |sin (θ / 2)|` with `θ = 2π x`
  have h_norm : ‖stdAddChar k - 1‖ = 2 * Real.sin (π * x) := by
    rw [stdAddChar_apply, toCircle_eq_circleExp, Circle.coe_exp, mul_comm _ I, hx,
      show (2 * π * (q * x / q) : ℝ) = 2 * π * x by field_simp,
      norm_exp_I_mul_ofReal_sub_one, show 2 * π * x / 2 = π * x by ring,
      Real.norm_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg pi_pos.le hx0) (by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.2 hx1)])))]
  -- Jordan: `sin (π y) ≥ 2 y` for `y ∈ [0, 1/2]`; and `sin (π x) = sin (π (1 − x))`.
  have jordan {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : 2 * y ≤ Real.sin (π * y) := by
    have := Real.mul_le_sin (x := π * y) (by positivity) (by nlinarith [pi_pos])
    calc 2 * y = 2 / π * (π * y) := by field_simp
      _ ≤ _ := this
  rw [h_norm]
  rcases le_total x (1 / 2) with h | h
  · have := jordan hx0 h
    rw [min_eq_left (by linarith)]
    linarith
  · have := jordan (y := 1 - x) (by linarith) (by linarith)
    rw [show π * (1 - x) = π - π * x by ring, Real.sin_pi_sub] at this
    rw [min_eq_right (by linarith)]
    linarith

/-- For `k ≠ 0` the powers `1, …, X` of `e(k/q)` sum to at most `q/2 · (1/k + 1/(q − k))`
(with `k` read in `[1, q − 1]`). -/
lemma norm_sum_stdAddChar_pow_le {k : ZMod q} (hk : k ≠ 0) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖ ≤
      q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
  have hq : (0 : ℝ) < q := mod_cast NeZero.pos q
  set x : ℝ := k.val / q with hxdef
  have hx : (k.val : ℝ) = q * x := (mul_div_cancel₀ _ hq.ne').symm
  have hx_pos : 0 < x := div_pos (mod_cast val_pos.mpr hk) hq
  have hx_lt : x < 1 := (div_lt_one hq).mpr (mod_cast k.val_lt)
  have hne : stdAddChar k ≠ 1 := by simpa using injective_stdAddChar.ne hk
  have hsub : 0 < ‖stdAddChar k - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hgeom : ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖ ≤ 2 / ‖stdAddChar k - 1‖ := by
    rw [← Ico_add_one_add_one_eq_Ioc, zero_add, geom_sum_Ico hne (Nat.le_add_left 1 X), norm_div]
    gcongr
    calc ‖stdAddChar k ^ (X + 1) - stdAddChar k ^ 1‖ ≤ ‖stdAddChar k ^ (X + 1)‖ + ‖stdAddChar k ^ 1‖ :=
          norm_sub_le _ _
      _ = 2 := by simp [norm_pow, AddChar.norm_apply]; norm_num
  have hcast : (((q - k.val : ℕ)) : ℝ) = q * (1 - x) := by
    rw [Nat.cast_sub (val_le k), hx]; ring
  have h4 := four_mul_min_le_norm_stdAddChar_sub_one hx hx_pos.le hx_lt.le
  have hmin : 0 < min x (1 - x) := lt_min hx_pos (by linarith)
  calc ‖∑ v ∈ Ioc 0 X, stdAddChar k ^ v‖ ≤ 2 / ‖stdAddChar k - 1‖ := hgeom
    _ ≤ 2 / (4 * min x (1 - x)) := by gcongr
    _ ≤ (x⁻¹ + (1 - x)⁻¹) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        rcases min_choice x (1 - x) with h | h <;> rw [h]
        · have : 0 ≤ (1 - x)⁻¹ := by positivity [sub_pos.2 hx_lt]
          have : x * x⁻¹ = 1 := mul_inv_cancel₀ hx_pos.ne'
          nlinarith
        · have : 0 ≤ x⁻¹ := by positivity
          have : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ (sub_pos.2 hx_lt).ne'
          nlinarith
    _ = q / 2 * ((k.val : ℝ)⁻¹ + ((q - k.val : ℕ) : ℝ)⁻¹) := by
        rw [hcast, hx]
        field_simp [(sub_pos.2 hx_lt).ne', hx_pos.ne']

/-! ### Harmonic sums -/

/-- `∑_{n=1}^m 1/n ≤ 1 + log m`, by `1/(m+1) ≤ log (m+1) − log m` (mean value / `1 − 1/t ≤ log t`). -/
lemma sum_inv_Icc_le_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Icc 1 m, (n : ℝ)⁻¹ ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hlog : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log m := by
      have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / m by positivity)
      rw [Real.log_div (by positivity) hm0.ne'] at h
      have : 1 - (((m : ℝ) + 1) / m)⁻¹ = ((m : ℝ) + 1)⁻¹ := by field_simp; ring
      push_cast at h ⊢
      linarith
    linarith

/-! ### Primitive characters -/

/-- **Pólya–Vinogradov for a primitive character** of modulus `q ≠ 1`:
`|∑_{1 ≤ v ≤ X} χ(v)| ≤ √q (1 + log q)`. -/
lemma norm_sum_le_of_isPrimitive (hχ : χ.IsPrimitive) (hq : q ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ √q * (1 + Real.log q) := by
  have hq0 : (0 : ℝ) < q := mod_cast NeZero.pos q
  have hχ' : χ⁻¹.IsPrimitive := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  set τ : ℂ := gaussSum χ⁻¹ stdAddChar with hτ
  have hτ_norm : ‖τ‖ = √q := norm_gaussSum_of_isPrimitive hχ'
  have hτ_ne : τ ≠ 0 := by
    intro h; rw [h, norm_zero] at hτ_norm
    exact (Real.sqrt_pos.2 hq0).ne' hτ_norm.symm
  -- inverse Fourier relation: `τ · χ(v) = ∑_b χ̄(b) e(bv/q)`
  have h_inv (v : ZMod q) : τ * χ v = ∑ b : ZMod q, χ⁻¹ b * stdAddChar (v * b) := by
    have h := gaussSum_mulShift_of_isPrimitive (e := stdAddChar) hχ' v
    rw [inv_inv] at h
    calc τ * χ v = χ v * τ := mul_comm _ _
      _ = gaussSum χ⁻¹ (stdAddChar.mulShift v) := h.symm
      _ = ∑ b : ZMod q, χ⁻¹ b * stdAddChar (v * b) := by simp [gaussSum, AddChar.mulShift_apply]
  have h_expand : ∑ v ∈ Ioc 0 X, χ v =
      τ⁻¹ * ∑ b : ZMod q, χ⁻¹ b * ∑ v ∈ Ioc 0 X, stdAddChar b ^ v := by
    have h1 (v : ℕ) : χ v = τ⁻¹ * ∑ b : ZMod q, χ⁻¹ b * stdAddChar b ^ v := by
      have h := h_inv (v : ZMod q)
      have hpow (b : ZMod q) : stdAddChar ((v : ZMod q) * b) = stdAddChar b ^ v := by
        rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
      simp_rw [hpow] at h
      rw [← h, inv_mul_cancel_left₀ hτ_ne]
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_comm (s := Ioc 0 X), Finset.mul_sum]
  -- bound each `b ≠ 0`; the term `b = 0` vanishes as `χ̄(0) = 0`
  let f (n : ℕ) : ℝ := q / 2 * ((n : ℝ)⁻¹ + ((q - n : ℕ) : ℝ)⁻¹)
  have h_term (b : ZMod q) (hb : b ∈ univ.erase (0 : ZMod q)) :
      ‖χ⁻¹ b * ∑ v ∈ Ioc 0 X, stdAddChar b ^ v‖ ≤ f b.val := by
    rw [norm_mul]
    calc _ ≤ 1 * f b.val := by
          gcongr
          · exact χ⁻¹.norm_le_one b
          · exact norm_sum_stdAddChar_pow_le (ne_of_mem_erase hb) X
      _ = f b.val := one_mul _
  have h0 : χ⁻¹ 0 * ∑ v ∈ Ioc 0 X, stdAddChar (0 : ZMod q) ^ v = 0 := by
    haveI : Nontrivial (ZMod q) := ZMod.nontrivial_iff.2 hq
    simp [MulChar.map_nonunit (χ⁻¹) not_isUnit_zero]
  have h_img : (univ.erase (0 : ZMod q)).image ZMod.val = Ico 1 q := by
    ext n
    simp only [mem_image, mem_erase, mem_univ, and_true, mem_Ico]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Nat.one_le_iff_ne_zero.2 ((val_ne_zero b).2 hb), b.val_lt⟩
    · rintro ⟨h1, h2⟩
      refine ⟨(n : ZMod q), ?_, val_natCast_of_lt h2⟩
      intro h
      have hv := congrArg ZMod.val h
      rw [val_natCast_of_lt h2, ZMod.val_zero] at hv
      omega
  have h_sum_f : ∑ b ∈ univ.erase (0 : ZMod q), f b.val = q * ∑ n ∈ Ico 1 q, (n : ℝ)⁻¹ := by
    rw [← Finset.sum_image (f := f) (fun a _ b _ h ↦ ZMod.val_injective q h), h_img]
    simp only [f, ← Finset.mul_sum, Finset.sum_add_distrib]
    have hflip : ∑ n ∈ Ico 1 q, ((q - n : ℕ) : ℝ)⁻¹ = ∑ n ∈ Ico 1 q, (n : ℝ)⁻¹ := by
      refine Finset.sum_nbij' (fun n ↦ q - n) (fun n ↦ q - n) ?_ ?_ ?_ ?_ ?_ <;>
        intro n hn <;> simp only [mem_Ico] at * <;> first | omega | (congr 1; omega) | skip
    rw [hflip]; ring
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      = ‖τ⁻¹‖ * ‖∑ b : ZMod q, χ⁻¹ b * ∑ v ∈ Ioc 0 X, stdAddChar b ^ v‖ := by
        rw [h_expand, norm_mul]
    _ ≤ (√q)⁻¹ * ∑ b ∈ univ.erase (0 : ZMod q), f b.val := by
        rw [norm_inv, hτ_norm, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : ZMod q)), h0, add_zero]
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum h_term)
    _ = √q * ∑ n ∈ Ico 1 q, (n : ℝ)⁻¹ := by
        rw [h_sum_f]
        have hs : 0 < √(q : ℝ) := Real.sqrt_pos.2 hq0
        have : (√(q : ℝ))⁻¹ * q = √q := by
          calc (√(q : ℝ))⁻¹ * q = (√(q : ℝ))⁻¹ * (√q * √q) := by rw [Real.mul_self_sqrt hq0.le]
            _ = √q := by field_simp
        rw [← mul_assoc, this]
    _ ≤ √q * (1 + Real.log q) := by
        gcongr
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Ico_subset_Icc_self.trans (le_refl _)) fun _ _ _ ↦ by positivity)
          (sum_inv_Icc_le_one_add_log (Nat.one_le_iff_ne_zero.2 (NeZero.ne q)))

/-! ### Reduction of a general character to its primitive part -/

/-- A natural number `r` has at most `2√r` divisors: pairing `d ↔ r/d`, every divisor or its
complement lies in `[1, √r]`. -/
lemma card_divisors_le_two_mul_sqrt (r : ℕ) : (#r.divisors : ℝ) ≤ 2 * √r := by
  have hsub : r.divisors ⊆ (Ioc 0 r.sqrt) ∪ (Ioc 0 r.sqrt).image (fun d ↦ r / d) := by
    intro d hd
    obtain ⟨⟨e, rfl⟩, hr⟩ := mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ hr (by simp [h])
    have he0 : 0 < e := Nat.pos_of_ne_zero fun h ↦ hr (by simp [h])
    rcases le_sqrt_of_eq_mul (rfl : d * e = d * e) with h | h
    · exact mem_union_left _ (mem_Ioc.2 ⟨hd0, h⟩)
    · exact mem_union_right _ (mem_image.2 ⟨e, mem_Ioc.2 ⟨he0, h⟩, Nat.mul_div_cancel d he0⟩)
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have hc2 : #((Ioc 0 r.sqrt).image (fun d ↦ r / d)) ≤ r.sqrt := by
    simpa using Finset.card_image_le (s := Ioc 0 r.sqrt) (f := fun d ↦ r / d)
  have : (#r.divisors : ℝ) ≤ 2 * r.sqrt := by
    have : #r.divisors ≤ 2 * r.sqrt := by simp at hc; omega
    exact_mod_cast this
  exact this.trans (by gcongr; exact_mod_cast Real.nat_sqrt_le_real_sqrt)

omit [NeZero q] in
/-- Möbius sieve: `∑_{d ∣ n} μ(d) = [n = 1]`. -/
lemma sum_moebius_divisors (n : ℕ) : ∑ d ∈ n.divisors, (μ d : ℤ) = if n = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

omit [NeZero q] in
/-- If `χ` (mod `q = M r`) is induced by `ψ` (mod `M`), then `χ(v) = ψ(v) ∑_{d ∣ gcd(v, r)} μ(d)`. -/
lemma apply_eq_sum_moebius_smul_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    {χ : DirichletCharacter ℂ q} (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (v : ℕ) :
    χ v = ∑ d ∈ (v.gcd r).divisors, μ d • ψ v := by
  rw [← Finset.sum_smul, sum_moebius_divisors]
  have hcop : IsCoprime (v : ℤ) q ↔ IsCoprime (v : ℤ) M ∧ v.gcd r = 1 := by
    simp only [Int.isCoprime_iff_gcd_eq_one, hr, Int.gcd_natCast_natCast, Nat.coprime_mul_iff_right,
      Nat.Coprime]
  by_cases hv : IsCoprime (v : ℤ) q
  · have : χ v = ψ v := by simpa [h_ind] using ψ.changeLevel_eq_cast_of_dvd' ⟨r, hr⟩ hv
    simp [this, (hcop.1 hv).2]
  · have hχ0 : χ v = 0 := by simpa using (χ.apply_eq_zero_iff v).2 hv
    split_ifs with hg
    · have : ψ v = 0 := by simpa using (ψ.apply_eq_zero_iff v).2 fun h ↦ hv (hcop.2 ⟨h, hg⟩)
      simp [hχ0, this]
    · simp [hχ0]

/-- The multiples of `d > 0` in `[1, X]` are `d·e` with `1 ≤ e ≤ X / d`. -/
lemma filter_dvd_Ioc_eq_image_mul {d : ℕ} (hd : 0 < d) (X : ℕ) :
    {v ∈ Ioc 0 X | d ∣ v} = (Ioc 0 (X / d)).image fun e : ℕ ↦ d * e := by
  ext v
  simp only [mem_filter, mem_image, mem_Ioc, Nat.le_div_iff_mul_le hd]
  constructor
  · rintro ⟨⟨h0, hX⟩, e, rfl⟩
    exact ⟨e, ⟨Nat.pos_of_mul_pos_left h0, by linarith [mul_comm d e]⟩, rfl⟩
  · rintro ⟨e, ⟨he, hX⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd he, by linarith [mul_comm d e]⟩, dvd_mul_right d e⟩

/-- A partial sum of `χ` is a combination, over `d ∣ r`, of partial sums of `ψ` with coefficients
`μ(d) ψ(d)`. -/
lemma sum_eq_sum_divisors_of_changeLevel_eq {M r : ℕ} {ψ : DirichletCharacter ℂ M}
    (hr : q = M * r) (h_ind : changeLevel ⟨r, hr⟩ ψ = χ) (X : ℕ) :
    ∑ v ∈ Ioc 0 X, χ v = ∑ d ∈ r.divisors, μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v := by
  have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr.symm.trans_ne (NeZero.ne q))
  have h_gcd (v : ℕ) : (v.gcd r).divisors = {d ∈ r.divisors | d ∣ v} := by
    ext d; simp [Nat.dvd_gcd_iff, hr0, and_comm]
  simp_rw [apply_eq_sum_moebius_smul_of_changeLevel_eq hr h_ind, h_gcd]
  rw [Finset.sum_comm' (t' := r.divisors) (s' := fun d ↦ {v ∈ Ioc 0 X | d ∣ v})
    (by intro v d; simp <;> tauto)]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [filter_dvd_Ioc_eq_image_mul (Nat.pos_of_mem_divisors hd), Finset.sum_image
    (fun a _ b _ h ↦ Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd) h)]
  simp [Finset.mul_sum, mul_assoc, map_mul, zsmul_eq_mul]

/-- **Pólya–Vinogradov**: for non-principal `χ` mod `q`, `|∑_{1≤v≤X} χ(v)| ≤ 2√q (1 + log q)`. -/
theorem polya_vinogradov (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ v ∈ Ioc 0 X, χ v‖ ≤ 2 * √q * (1 + Real.log q) := by
  obtain ⟨M, hMq, ψ, _, hψ, h_ind⟩ := New.exists_isPrimitive_changeLevel_eq χ
  obtain ⟨r, hr⟩ := exists_eq_mul_right_of_dvd hMq
  have hM1 : M ≠ 1 := fun h ↦ hχ (by rw [← h_ind, ψ.level_one' h, map_one])
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  have hMq' : (M : ℝ) ≤ q := mod_cast Nat.le_of_dvd (NeZero.pos q) hMq
  have h_each (d : ℕ) : ‖μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v‖ ≤ √M * (1 + Real.log q) := by
    have hμ : ‖(μ d : ℂ)‖ ≤ 1 := by simpa using mod_cast abs_moebius_le_one (n := d)
    calc _ ≤ 1 * 1 * (√M * (1 + Real.log M)) := by
          rw [norm_mul, norm_mul]
          gcongr
          · exact ψ.norm_le_one _
          · exact norm_sum_le_of_isPrimitive hψ hM1 _
      _ ≤ √M * (1 + Real.log q) := by
          have := Real.log_le_log hM hMq'
          nlinarith [Real.sqrt_nonneg (M : ℝ)]
  calc ‖∑ v ∈ Ioc 0 X, χ v‖
      ≤ ∑ d ∈ r.divisors, ‖μ d * ψ d * ∑ v ∈ Ioc 0 (X / d), ψ v‖ := by
        rw [sum_eq_sum_divisors_of_changeLevel_eq hr h_ind]; exact norm_sum_le _ _
    _ ≤ #r.divisors • (√M * (1 + Real.log q)) := sum_le_card_nsmul _ _ _ fun d _ ↦ h_each d
    _ ≤ 2 * √r * (√M * (1 + Real.log q)) := by
        rw [nsmul_eq_mul]
        gcongr
        exact card_divisors_le_two_mul_sqrt r
    _ = 2 * √q * (1 + Real.log q) := by
        rw [hr, Nat.cast_mul, Real.sqrt_mul hM.le]; ring

end New
