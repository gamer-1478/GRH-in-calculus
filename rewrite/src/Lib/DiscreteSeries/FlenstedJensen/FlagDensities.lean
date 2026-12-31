import Lib.DiscreteSeries.Holomorphic.HighestVectorExtension

/-!
# Densities on frames: the open orbit of U(p,q) and its change of variables

Model: a flag is a frame up to triangular column operations. `New.openOrbit ε o` is the set of frames
`g * b` with `g` of Gram matrix `diag ε` and `b` triangular; a density scales by `|∏ bᵢᵢ^{2ρᵢ}|²`.
The map "shear `x * g` back to a frame of the other signature" has an explicit Jacobian, computed
from the matrix of conjugation by `b` in entry coordinates, ordered by distance from the diagonal.
The change of variables formula then gives the invariance of the integral over `U(n)` under
`GL n ℂ`, and Fubini gives it for the block diagonal group.
-/

namespace New

/-! ## The open orbit and the change of variables -/

section OpenFlagOrbit

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ} {b c : Matrix n n ℂ}

/-- The set `G B` of matrices `g * b` with `g` in `U(diag ε)` and `b` invertible and upper
triangular for the order `o`. -/
def openOrbit (ε : n → ℤˣ) (o : n → ℤ) : Set (Matrix n n ℂ) :=
  {y : Matrix n n ℂ | ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ y = g * b}

/-- `F (y * b) = |∏ i, b i i ^ (2ρ) i| ^ 2 • F y` for invertible `y` and triangular `b`. -/
def IsFlagDensity {E : Type*} [SMul ℝ E] (o : n → ℤ) (F : Matrix n n ℂ → E) : Prop :=
  ∀ (y : GL n ℂ) (b : Matrix n n ℂ), IsBorelMatrix o b →
    F (y * b) = ‖diagChar (twoRho o ⊤) b‖ ^ 2 • F y

/-- Uniqueness of the factorisation when the ratios of the diagonals are positive. -/
lemma IsBorelMatrix.unitary_eq_of_mul_eq (ho : o.Injective) (ε : n → ℤˣ) {g g' : USign ε}
    (hb : IsBorelMatrix o b) (hc : IsBorelMatrix o c) (h_eq : g * b = g' * c)
    (h_pos : ∀ i : n, 0 < c i i / b i i) : g = g' := by
  set t : USign ε := g'⁻¹ * g with ht
  have split : g = g' * t := by rw [ht, mul_inv_cancel_left]
  have tb : (t : Matrix n n ℂ) * b = c := by
    refine g'.val.isUnit.mul_left_cancel ?_
    rw [← h_eq, split, ← Matrix.mul_assoc]
    rfl
  have t_borel : IsBorelMatrix o (t : Matrix n n ℂ) := by
    have e : (t : Matrix n n ℂ) = c * b⁻¹ := by
      rw [← tb, mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hb.2)]
    rw [e]
    exact hc.mul hb.inv
  obtain ⟨θ, hθ⟩ := t_borel.exists_eq_diagonal_exp ho
  have phase (i : n) : cexp (θ i * I) = 1 := by
    have ratio : c i i / b i i = cexp (θ i * I) := by
      rw [← tb, hθ, diagonal_mul, mul_div_cancel_right₀ _ (hb.diag_ne_zero ho i)]
    have pos := h_pos i
    rw [ratio] at pos
    have h := eq_coe_norm_of_nonneg pos.le
    rwa [norm_exp_ofReal_mul_I, ofReal_one] at h
  have t_one : t = 1 := by
    refine Subtype.ext (Units.ext ?_)
    change (t : Matrix n n ℂ) = 1
    rw [hθ, ← diagonal_one]
    exact congrArg diagonal (funext phase)
  rw [split, t_one, mul_one]

/-- If `y` vanishes further below the diagonal than `(i, j)`, conjugation by `b` only rescales the
entry `(i, j)`. -/
lemma IsBorelMatrix.mul_mul_inv_apply (ho : o.Injective) (hb : IsBorelMatrix o b)
    {y : Matrix n n ℂ} {i j : n} (hy : ∀ k l : n, o i - o j < o k - o l → y k l = 0) :
    (b * y * b⁻¹) i j = b i i * y i j * b⁻¹ j j := by
  have left (k : n) (h : o k < o i) : b i k = 0 := hb.1 h
  have right (l : n) (h : o j < o l) : b⁻¹ l j = 0 := hb.inv.1 h
  have column (l : n) (hl : l ≠ j) : (b * y) i l * b⁻¹ l j = 0 := by
    rcases lt_or_gt_of_ne (ho.ne hl) with below | above
    · have zero : (b * y) i l = 0 := by
        rw [Matrix.mul_apply]
        refine sum_eq_zero fun k _ ↦ ?_
        rcases lt_or_ge (o k) (o i) with h | h
        · rw [left k h, zero_mul]
        · rw [hy k l (by omega), mul_zero]
      rw [zero, zero_mul]
    · rw [right l above, mul_zero]
  have row (k : n) (hk : k ≠ i) : b i k * y k j = 0 := by
    rcases lt_or_gt_of_ne (ho.ne hk) with below | above
    · rw [left k below, zero_mul]
    · rw [hy k j (by omega), mul_zero]
  rw [Matrix.mul_apply, Fintype.sum_eq_single j column, Matrix.mul_apply,
    Fintype.sum_eq_single i row]

/-- The entries of `J * (N - J Nᴴ J) = J N - Nᴴ J`. -/
private lemma signMatrix_mul_lowerLiePart_apply (ε : n → ℤˣ) (Z : Matrix n n ℂ) (i j : n) :
    (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j =
      (ε i : ℂ) * ((lowerMask 1 o Z + (2⁻¹ : ℂ) • entryMask Eq Z) i j)
        - star ((lowerMask 1 o Z + (2⁻¹ : ℂ) • entryMask Eq Z) j i) * (ε j : ℂ) := by
  set N : Matrix n n ℂ := lowerMask 1 o Z + (2⁻¹ : ℂ) • entryMask Eq Z with hN
  have e : lowerLiePart ε 1 o 2⁻¹ Z = N - signMatrix ε * Nᴴ * signMatrix ε := rfl
  have sq : (ε i : ℂ) * (ε i : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self (ε i)
  rw [e, signMatrix, diagonal_mul, Matrix.sub_apply, mul_diagonal, diagonal_mul,
    conjTranspose_apply]
  linear_combination (-(star (N j i)) * (ε j : ℂ)) * sq

/-- Real coordinates of `J * (N - J Nᴴ J)` in terms of the entries of `Z` on and below the
diagonal. -/
lemma skewCoords_signMatrix_mul_lowerLiePart_apply (ho : o.Injective) (ε : n → ℤˣ)
    (Z : Matrix n n ℂ) (i j : n) :
    skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ Z) i j =
      if o j < o i then ε i * ((Z i j).re + (Z i j).im) / √2
      else if o i < o j then ε j * ((Z j i).im - (Z j i).re) / √2
      else ε i * (Z i i).im := by
  set N : Matrix n n ℂ := lowerMask 1 o Z + (2⁻¹ : ℂ) • entryMask Eq Z with hN
  have low (k l : n) (h : o l < o k) : N k l = Z k l := by
    have ne : k ≠ l := fun e ↦ (e ▸ h).false
    simp [hN, h, ne]
  have high (k l : n) (h : o k < o l) : N k l = 0 := by
    have ne : k ≠ l := fun e ↦ (e ▸ h).false
    simp [hN, lt_asymm h, ne]
  have diag (k : n) : N k k = 2⁻¹ * Z k k := by simp [hN]
  have coords (x : Matrix n n ℂ) : skewCoords x i j
      = ((x i j).re + (x i j).im) / if i = j then 1 else √2 := rfl
  rw [coords, signMatrix_mul_lowerLiePart_apply, ← hN]
  rcases lt_trichotomy (o i) (o j) with up | same | down
  · have ne : i ≠ j := fun e ↦ (e ▸ up).false
    rw [if_neg (lt_asymm up), if_pos up, if_neg ne, high i j up, low j i up]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · obtain rfl : i = j := ho same
    rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_pos rfl, div_one, diag]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  · have ne : i ≠ j := fun e ↦ (e ▸ down).false
    rw [if_pos down, if_neg ne, low i j down, high j i down]
    simp [Complex.mul_re, Complex.mul_im]
    ring

section

omit [Fintype n]

/-- The two real numbers behind an off diagonal entry of a skew-hermitian matrix. -/
private lemma skewOfReal_offDiag (y : Matrix n n ℝ) {i j : n} (h : i ≠ j) :
    skewOfReal y i j = (((y i j - y j i) / √2 : ℝ) : ℂ) + (((y i j + y j i) / √2 : ℝ) : ℂ) * I := by
  have e : skewOfReal y i j = ((1 + I) * y i j - (1 - I) * y j i) / if i = j then 2 else √2 := rfl
  rw [e, if_neg h]
  push_cast
  ring

/-- Off the diagonal, the coordinate `y i j` is read off from the entry `(i, j)` of
`skewOfReal y`. -/
lemma re_add_im_skewOfReal_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y i j).re + (skewOfReal y i j).im) / √2 = y i j := by
  have two : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have ne : √2 ≠ 0 := by positivity
  rw [skewOfReal_offDiag y h_ne]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]
  field_simp
  linear_combination (-(y i j)) * two

/-- Off the diagonal, the coordinate `y i j` is read off from the entry `(j, i)` of
`skewOfReal y`. -/
lemma im_sub_re_skewOfReal_swap_div (y : Matrix n n ℝ) {i j : n} (h_ne : i ≠ j) :
    ((skewOfReal y j i).im - (skewOfReal y j i).re) / √2 = y i j := by
  have two : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have ne : √2 ≠ 0 := by positivity
  rw [skewOfReal_offDiag y h_ne.symm]
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]
  field_simp
  linear_combination (-(y i j)) * two

lemma im_skewOfReal_diag (y : Matrix n n ℝ) (i : n) : (skewOfReal y i i).im = y i i := by
  have e : skewOfReal y i i = ((1 + I) * y i i - (1 - I) * y i i) / if i = i then 2 else √2 := rfl
  have h : skewOfReal y i i = (y i i : ℂ) * I := by
    rw [e, if_pos rfl]
    ring
  simp [h]

end

/-- `2ρ` as a sum of signs. -/
private lemma twoRho_eq_sum_sign (l : n → ℤ) (r : n → n → Prop) [DecidableRel r] (i : n) :
    twoRho l r i = ∑ j, if r i j then (l i - l j).sign else 0 := by
  unfold twoRho
  rw [card_filter, card_filter]
  push_cast
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases h : r i j
  · rcases lt_trichotomy (l i) (l j) with up | same | down
    · simp [h, up, lt_asymm up, Int.sign_eq_neg_one_of_neg (sub_neg.2 up)]
    · simp [h, same]
    · simp [h, down, lt_asymm down, Int.sign_eq_one_of_pos (sub_pos.2 down)]
  · simp [h]

omit [DecidableEq n] in
/-- The product over all pairs of the ratio of `d` at the later index to `d` at the earlier index is
`(∏ i, d i ^ (2ρ) i) ^ 2`. -/
lemma prod_prod_ite_div_eq_prod_zpow_twoRho_sq (ho : o.Injective) {d : n → ℝ}
    (hd : ∀ i : n, d i ≠ 0) :
    (∏ i : n, ∏ j : n, if o i < o j then d j / d i else d i / d j) =
      (∏ i : n, d i ^ twoRho o ⊤ i) ^ 2 := by
  classical
  have pair (i j : n) : (if o i < o j then d j / d i else d i / d j)
      = d i ^ (o i - o j).sign * d j ^ (o j - o i).sign := by
    rcases lt_trichotomy (o i) (o j) with up | same | down
    · rw [if_pos up, Int.sign_eq_neg_one_of_neg (sub_neg.2 up),
        Int.sign_eq_one_of_pos (sub_pos.2 up), zpow_neg_one, zpow_one, div_eq_inv_mul]
    · obtain rfl : i = j := ho same
      simp [hd i]
    · rw [if_neg (lt_asymm down), Int.sign_eq_one_of_pos (sub_pos.2 down),
        Int.sign_eq_neg_one_of_neg (sub_neg.2 down), zpow_neg_one, zpow_one, div_eq_mul_inv]
  have collect (a : ℝ) (ha : a ≠ 0) (s : Finset n) (f : n → ℤ) :
      ∏ j ∈ s, a ^ f j = a ^ ∑ j ∈ s, f j := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih => rw [prod_insert hj, sum_insert hj, zpow_add₀ ha, ih]
  have row (i : n) : ∏ j, d i ^ (o i - o j).sign = d i ^ twoRho o ⊤ i := by
    rw [collect _ (hd i), twoRho_eq_sum_sign]
    simp
  have swap : ∏ i : n, ∏ j : n, d j ^ (o j - o i).sign = ∏ i, d i ^ twoRho o ⊤ i := by
    rw [prod_comm]
    exact prod_congr rfl fun i _ ↦ row i
  simp only [pair, prod_mul_distrib]
  rw [swap, sq]
  exact congrArg (· * _) (prod_congr rfl fun i _ ↦ row i)

/-- If every nonzero off diagonal entry strictly raises a weight from column to row, only the
identity permutation contributes to the Leibniz sum. -/
private lemma det_eq_prod_diag_of_weight {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (T : Matrix ι ι R) (W : ι → ℤ) (h : ∀ p q, T p q ≠ 0 → p ≠ q → W q < W p) :
    T.det = ∏ p, T p p := by
  rw [det_apply, sum_eq_single (1 : Equiv.Perm ι)]
  · simp
  · intro σ _ hσ
    obtain ⟨p, hp⟩ : ∃ p, σ p ≠ p := by
      by_contra! all
      exact hσ (Equiv.ext all)
    obtain ⟨q, hq⟩ : ∃ q, T (σ q) q = 0 := by
      by_contra! all
      have up (q : ι) : W q ≤ W (σ q) := by
        by_cases e : σ q = q
        · rw [e]
        · exact (h _ _ (all q) e).le
      have strict : ∑ q, W q < ∑ q, W (σ q) :=
        sum_lt_sum (fun q _ ↦ up q) ⟨p, mem_univ _, h _ _ (all p) hp⟩
      rw [Equiv.sum_comp σ W] at strict
      exact lt_irrefl _ strict
    rw [prod_eq_zero (mem_univ q) hq, smul_zero]
  · exact fun h ↦ absurd (mem_univ _) h

/-- The Jacobian of "conjugate by `b`, then project to the other Lie algebra" is the modulus
character of `b`. -/
lemma abs_det_lowerLiePart (ho : o.Injective) (ε : n → ℤˣ) (hb : IsBorelMatrix o b)
    (h_pos : ∀ i : n, 0 < b i i) (ε' : n → ℤˣ) :
    |(skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ lowerLiePart ε 1 o 2⁻¹ ∘ₗ
        mulLeftRight ℝ (b, b⁻¹) ∘ₗ mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal).det| =
      ‖diagChar (twoRho o ⊤) b‖ ^ 2 := by
  have real (i : n) : ∃ d : ℝ, 0 < d ∧ (d : ℂ) = b i i := RCLike.pos_iff_exists_ofReal.1 (h_pos i)
  choose d d_pos d_eq using real
  set Φ : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ lowerLiePart ε 1 o 2⁻¹ ∘ₗ
      mulLeftRight ℝ (b, b⁻¹) ∘ₗ mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal with hΦ
  set T : Matrix (n × n) (n × n) ℝ := toMatrix (stdBasis ℝ n n) (stdBasis ℝ n n) Φ with hT
  -- the basis vector `q` and the matrix it is sent to before projecting
  let Y (q : n × n) : Matrix n n ℂ := skewOfReal (Matrix.single q.1 q.2 1)
  let Z (q : n × n) : Matrix n n ℂ := b * (signMatrix ε' * Y q) * b⁻¹
  let dist (p : n × n) : ℤ := |o p.1 - o p.2|
  have repr (A : Matrix n n ℝ) (p : n × n) : (stdBasis ℝ n n).repr A p = A p.1 p.2 := by
    obtain ⟨i, j⟩ := p
    simp [Matrix.stdBasis]
  have T_apply (p q : n × n) :
      T p q = skewCoords (signMatrix ε * lowerLiePart ε 1 o 2⁻¹ (Z q)) p.1 p.2 := by
    rw [hT, toMatrix_apply, repr]
    obtain ⟨k, l⟩ := q
    rw [stdBasis_eq_single]
    rfl
  have entry (q : n × n) (i j : n) (far : dist q ≤ o i - o j) :
      Z q i j = (ε' i * d i / d j : ℝ) * Y q i j := by
    have vanish (k l : n) (h : o i - o j < o k - o l) : (signMatrix ε' * Y q) k l = 0 := by
      have size : dist q < |o k - o l| := (far.trans_lt h).trans_le (le_abs_self _)
      have ne1 : ¬(q.1 = k ∧ q.2 = l) := by
        rintro ⟨rfl, rfl⟩
        exact lt_irrefl _ size
      have ne2 : ¬(q.1 = l ∧ q.2 = k) := by
        rintro ⟨rfl, rfl⟩
        exact size.ne (abs_sub_comm _ _)
      have zero : Y q k l = 0 := by
        have e : Y q k l = ((1 + I) * ((Matrix.single q.1 q.2 (1 : ℝ) k l : ℝ) : ℂ)
            - (1 - I) * ((Matrix.single q.1 q.2 (1 : ℝ) l k : ℝ) : ℂ))
              / if k = l then 2 else √2 := rfl
        rw [e, Matrix.single_apply, Matrix.single_apply, if_neg ne1, if_neg ne2]
        simp
      rw [signMatrix, diagonal_mul, zero, mul_zero]
    change (b * (signMatrix ε' * Y q) * b⁻¹) i j = _
    rw [hb.mul_mul_inv_apply ho vanish, hb.inv_apply_diag ho, ← d_eq i, ← d_eq j, signMatrix,
      diagonal_mul]
    push_cast
    ring
  let coef (p : n × n) : ℝ :=
    if o p.1 < o p.2 then ε p.2 * (ε' p.2 * d p.2 / d p.1) else ε p.1 * (ε' p.1 * d p.1 / d p.2)
  have near (p q : n × n) (le : dist q ≤ dist p) :
      T p q = coef p * Matrix.single q.1 q.2 (1 : ℝ) p.1 p.2 := by
    obtain ⟨i, j⟩ := p
    rw [T_apply, skewCoords_signMatrix_mul_lowerLiePart_apply ho]
    dsimp only [coef]
    rcases lt_trichotomy (o i) (o j) with up | same | down
    · have ne : i ≠ j := fun e ↦ (e ▸ up).false
      have far : dist q ≤ o j - o i := by
        refine le.trans_eq ?_
        change |o i - o j| = o j - o i
        rw [abs_sub_comm, abs_of_pos (sub_pos.2 up)]
      rw [if_neg (lt_asymm up), if_pos up, if_pos up, entry q j i far, re_ofReal_mul,
        im_ofReal_mul, ← im_sub_re_skewOfReal_swap_div (Matrix.single q.1 q.2 1) ne]
      simp only [Y]
      ring
    · obtain rfl : i = j := ho same
      have far : dist q ≤ o i - o i := by simpa [dist] using le
      rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), if_neg (lt_irrefl _), entry q i i far,
        im_ofReal_mul, show (Y q i i).im = _ from im_skewOfReal_diag _ i]
      ring
    · have ne : i ≠ j := fun e ↦ (e ▸ down).false
      have far : dist q ≤ o i - o j := le.trans_eq (abs_of_pos (sub_pos.2 down))
      rw [if_pos down, if_neg (lt_asymm down), entry q i j far, re_ofReal_mul, im_ofReal_mul,
        ← re_add_im_skewOfReal_div (Matrix.single q.1 q.2 1) ne]
      simp only [Y]
      ring
  have tri (p q : n × n) (nz : T p q ≠ 0) (ne : p ≠ q) : -dist q < -dist p := by
    refine neg_lt_neg (lt_of_not_ge fun le ↦ nz ?_)
    rw [near p q le, single_apply_of_ne _ _ _ _ _ (fun h ↦ ne (Prod.ext h.1.symm h.2.symm)),
      mul_zero]
  have size (i j : n) : |T (i, j) (i, j)| = if o i < o j then d j / d i else d i / d j := by
    rw [near _ _ le_rfl, Matrix.single_apply_same, mul_one]
    have sign (k : n) (s : n → ℤˣ) : |((s k : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (s k) with h | h <;> simp [h]
    dsimp only [coef]
    split_ifs <;> rw [abs_mul, abs_div, abs_mul, sign, sign, one_mul, one_mul,
      abs_of_pos (d_pos _), abs_of_pos (d_pos _)]
  have char : ‖diagChar (twoRho o ⊤) b‖ = ∏ i, d i ^ twoRho o ⊤ i := by
    rw [diagChar, norm_prod]
    refine prod_congr rfl fun i _ ↦ ?_
    rw [norm_zpow, ← d_eq, norm_of_nonneg (d_pos i).le]
  rw [← det_toMatrix (stdBasis ℝ n n), ← hT, det_eq_prod_diag_of_weight T (fun p ↦ -dist p) tri,
    abs_prod, Fintype.prod_prod_type]
  simp only [size]
  rw [prod_prod_ite_div_eq_prod_zpow_twoRho_sq ho fun i ↦ (d_pos i).ne', char]

/-- A point of the open orbit is `g * b` with `b` triangular with positive diagonal. -/
lemma exists_mul_isBorelMatrix_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ) {y : Matrix n n ℂ}
    (hy : y ∈ openOrbit ε o) :
    ∃ g : USign ε, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧ (∀ i : n, 0 < b i i) ∧ g * b = y := by
  obtain ⟨g, b, hb, rfl⟩ := hy
  have norm_ne (i : n) : ((‖b i i‖ : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hb.diag_ne_zero ho i))
  let φ (i : n) : Circle := ⟨b i i / ‖b i i‖, mem_sphere_zero_iff_norm.2 <| by
    rw [norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hb.diag_ne_zero ho i))]⟩
  set D : Matrix n n ℂ := diagonal fun i ↦ (φ i : ℂ) with hD
  set D' : Matrix n n ℂ := diagonal fun i ↦ ((φ i : ℂ))⁻¹ with hD'
  have DD : D * D' = 1 := by
    rw [hD, hD', diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ mul_inv_cancel₀ (Circle.coe_ne_zero _))
  have D'_borel : IsBorelMatrix o D' := by
    refine ⟨blockTriangular_diagonal _, ?_⟩
    rw [hD', det_diagonal]
    exact prod_ne_zero_iff.2 fun i _ ↦ inv_ne_zero (Circle.coe_ne_zero _)
  refine ⟨g * diagTorus ε φ, D' * b, D'_borel.mul hb, fun i ↦ ?_, ?_⟩
  · have e : (D' * b) i i = (‖b i i‖ : ℝ) := by
      rw [hD', diagonal_mul]
      change (b i i / (‖b i i‖ : ℝ))⁻¹ * b i i = _
      have := hb.diag_ne_zero ho i
      have := norm_ne i
      field_simp
    rw [e]
    exact zero_lt_real.2 (norm_pos_iff.2 (hb.diag_ne_zero ho i))
  · have torus : (diagTorus ε φ : Matrix n n ℂ) = D :=
      congrArg diagonal (funext fun i ↦ by simp)
    change (g : Matrix n n ℂ) * (diagTorus ε φ : Matrix n n ℂ) * (D' * b) = g * b
    rw [torus, Matrix.mul_assoc, ← Matrix.mul_assoc D, DD, Matrix.one_mul]

/-- A chart at `1` for the factorisation, with positive diagonal. -/
lemma exists_chart_exp_lowerLiePart_mul_borel (ε : n → ℤˣ) (o : n → ℤ) :
    ∃ ψ : Matrix n n ℂ → Matrix n n ℂ,
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Matrix n n ℂ)) 1 ∧ ψ 1 = 0 ∧
      ∀ᶠ x : Matrix n n ℂ in nhds 1, ∃ b : Matrix n n ℂ, IsBorelMatrix o b ∧
        (∀ i : n, 0 < b i i) ∧ x = NormedSpace.exp (lowerLiePart ε 1 o 2⁻¹ (ψ x)) * b := by
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹ with hL
  have lower (Z : Matrix n n ℂ) : lowerMask 1 o (L Z) = lowerMask 1 o Z := by
    ext i j
    by_cases low : o j < o i
    · have ne : i ≠ j := fun e ↦ (e ▸ low).false
      simp [hL, lowerLiePart, signMatrix, low, lt_asymm low, ne, ne.symm]
    · simp [low]
  obtain ⟨ψ, ⟨dψ, ψ1⟩, chart⟩ := exists_borel_chart 1 o L hasStrictFDerivAt_exp_zero
    NormedSpace.exp_zero (fun _ ↦ mem_blockDiagAlg_one) lower
  have diag (Z : Matrix n n ℂ) (i : n) : (1 + (1 - L) Z) i i = ((1 + (Z i i).re : ℝ) : ℂ) := by
    set N : Matrix n n ℂ := lowerMask 1 o Z + (2⁻¹ : ℂ) • entryMask Eq Z with hN
    have e : L Z = N - signMatrix ε * Nᴴ * signMatrix ε := rfl
    have Nd : N i i = 2⁻¹ * Z i i := by simp [hN]
    have sq : (ε i : ℂ) * (ε i : ℂ) = 1 := by exact_mod_cast Int.units_coe_mul_self (ε i)
    change (1 : Matrix n n ℂ) i i + (Z i i - L Z i i) = _
    rw [e, Matrix.sub_apply, signMatrix, mul_diagonal, diagonal_mul, conjTranspose_apply,
      mul_right_comm, sq, one_mul, Nd, Matrix.one_apply_eq, ofReal_add, ofReal_one,
      re_eq_add_conj, Complex.star_def, map_mul, map_inv₀, map_ofNat]
    ring
  have positive : ∀ᶠ x : Matrix n n ℂ in nhds 1, ∀ i, -1 < (ψ x i i).re := by
    refine Filter.eventually_all.2 fun i ↦ ?_
    have entries : Continuous fun Z : Matrix n n ℂ ↦ (Z i i).re :=
      continuous_re.comp (continuous_id.matrix_elem i i)
    have tends := (entries.continuousAt (x := ψ 1)).comp dψ.continuousAt
    refine tends.eventually (Ioi_mem_nhds ?_)
    simp [ψ1]
  refine ⟨ψ, dψ, ψ1, (chart.and positive).mono fun x hx ↦ ?_⟩
  obtain ⟨borel, -, x_eq⟩ := hx.1 mem_blockDiagAlg_one
  refine ⟨1 + (1 - L) (ψ x), borel, fun i ↦ ?_, x_eq⟩
  rw [diag]
  exact zero_lt_real.2 (by linarith [hx.2 i])

/-- The set `openOrbit ε o = G B` is a neighbourhood of each of its points. -/
lemma openOrbit_mem_nhds (ε : n → ℤˣ) {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    openOrbit ε o ∈ nhds y := by
  obtain ⟨g, c, hc, rfl⟩ := hy
  obtain ⟨ψ, -, -, chart⟩ := exists_chart_exp_lowerLiePart_mul_borel ε o
  let back : Matrix n n ℂ → Matrix n n ℂ := fun x ↦ (g : Matrix n n ℂ)⁻¹ * x * c⁻¹
  have g_det : IsUnit (g : Matrix n n ℂ).det :=
    isUnit_iff_ne_zero.2 (GeneralLinearGroup.det_ne_zero _)
  have c_det : IsUnit c.det := isUnit_iff_ne_zero.2 hc.2
  have at_point : back (g * c) = 1 := by
    simp only [back]
    rw [nonsing_inv_mul_cancel_left _ _ g_det, mul_nonsing_inv _ c_det]
  have to_one : Filter.Tendsto back (nhds (g * c)) (nhds 1) := by
    have cont : Continuous back := by
      exact (continuous_const.mul continuous_id).mul continuous_const
    exact at_point ▸ cont.tendsto _
  filter_upwards [to_one.eventually chart] with x hx
  obtain ⟨b, hb, -, e⟩ := hx
  refine ⟨g * expU ⟨_, lowerLiePart_mem_unitaryLie ε 1 o 2⁻¹ (ψ (back x))⟩, b * c, hb.mul hc, ?_⟩
  have rebuild : x = (g : Matrix n n ℂ) * back x * c := by
    simp only [back]
    rw [← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ g_det,
      nonsing_inv_mul_cancel_right _ _ c_det]
  change x = ((g : Matrix n n ℂ) * NormedSpace.exp (lowerLiePart ε 1 o 2⁻¹ (ψ (back x)))) * (b * c)
  conv_lhs => rw [rebuild, e]
  simp only [Matrix.mul_assoc]

/-- The derivative of the unitary factor of the factorisation with positive diagonal. -/
lemma hasFDerivAt_unitary_factor_of_mem_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    {y : Matrix n n ℂ} (hy : y ∈ openOrbit ε o) :
    HasFDerivAt (fun x : Matrix n n ℂ ↦ (Φ x : Matrix n n ℂ))
      ((Φ y : Matrix n n ℂ) • lowerLiePart ε 1 o 2⁻¹ ∘L
        ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) (Φ y : Matrix n n ℂ)⁻¹ (B y)⁻¹) y := by
  obtain ⟨ψ, dψ, ψ1, chart⟩ := exists_chart_exp_lowerLiePart_mul_borel ε o
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹ with hL
  set P : Matrix n n ℂ := (Φ y : Matrix n n ℂ) with hP
  set back : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := .mulLeftRight ℝ _ P⁻¹ (B y)⁻¹ with hback
  have P_det : IsUnit P.det := isUnit_iff_ne_zero.2 (GeneralLinearGroup.det_ne_zero _)
  have B_det : IsUnit (B y).det := isUnit_iff_ne_zero.2 (tri y hy).2
  have back_apply (x : Matrix n n ℂ) : back x = P⁻¹ * x * (B y)⁻¹ := rfl
  have y_eq : y = P * B y := (factor y hy).symm
  have back_y : back y = 1 := by
    have e : P⁻¹ * y = B y := by
      conv_lhs => rw [y_eq]
      rw [← y_eq, y_eq, nonsing_inv_mul_cancel_left _ _ P_det]
    rw [back_apply, e, mul_nonsing_inv _ B_det]
  have to_one : Filter.Tendsto back (nhds y) (nhds 1) := back.continuous.tendsto' y 1 back_y
  have local_form : (fun x ↦ (Φ x : Matrix n n ℂ))
      =ᶠ[nhds y] fun x ↦ P * NormedSpace.exp (L (ψ (back x))) := by
    filter_upwards [to_one.eventually chart, openOrbit_mem_nhds ε hy] with x hx x_mem
    obtain ⟨b, b_borel, b_pos, e⟩ := hx
    set u : USign ε := expU ⟨L (ψ (back x)), lowerLiePart_mem_unitaryLie ε 1 o 2⁻¹ (ψ (back x))⟩
      with hu
    have two : (Φ x : Matrix n n ℂ) * B x = ((Φ y * u : USign ε) : Matrix n n ℂ) * (b * B y) := by
      have rebuild : x = P * back x * B y := by
        rw [back_apply, ← Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ P_det,
          nonsing_inv_mul_cancel_right _ _ B_det]
      rw [factor x x_mem]
      change x = (P * NormedSpace.exp (L (ψ (back x)))) * (b * B y)
      conv_lhs => rw [rebuild, e]
      simp only [Matrix.mul_assoc]
    have same : Φ x = Φ y * u := by
      refine (tri x x_mem).unitary_eq_of_mul_eq ho ε (b_borel.mul (tri y hy)) two fun i ↦ ?_
      rw [b_borel.mul_apply_diag ho (tri y hy), div_eq_mul_inv]
      have inv_pos : 0 < (B x i i)⁻¹ := by
        obtain ⟨r, r_pos, r_eq⟩ := RCLike.pos_iff_exists_ofReal.1 (pos x x_mem i)
        rw [← r_eq]
        have h : (0 : ℂ) < ((r⁻¹ : ℝ) : ℂ) := zero_lt_real.2 (inv_pos.2 r_pos)
        rwa [ofReal_inv] at h
      exact mul_pos (mul_pos (b_pos i) (pos y hy i)) inv_pos
    rw [same]
    rfl
  have d_exp : HasFDerivAt (fun x : Matrix n n ℂ ↦ NormedSpace.exp (L (ψ x))) L (back y) := by
    rw [back_y]
    have inner : HasFDerivAt (fun x ↦ L (ψ x)) L 1 :=
      L.hasFDerivAt.comp (1 : Matrix n n ℂ) dψ
    have at_zero : L (ψ 1) = 0 := by rw [ψ1, map_zero]
    have outer : HasFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
        (1 : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) (L (ψ 1)) := at_zero ▸ hasFDerivAt_exp_zero
    exact outer.comp (1 : Matrix n n ℂ) inner
  exact ((d_exp.comp y back.hasFDerivAt).const_mul P).congr_of_eventuallyEq local_form

lemma isOpen_openOrbit (ε : n → ℤˣ) (o : n → ℤ) : IsOpen (openOrbit ε o) :=
  isOpen_iff_mem_nhds.2 fun _ hy ↦ openOrbit_mem_nhds ε hy

/-- The Jacobian of `z ↦ Φ (x * c z)` is the modulus character times that of `c`. -/
lemma abs_det_logDerivU_unitary_factor (ho : o.Injective) {ε ε' : n → ℤˣ}
    {Φ : Matrix n n ℂ → USign ε} {B : Matrix n n ℂ → Matrix n n ℂ}
    (tri : ∀ y ∈ openOrbit ε o, IsBorelMatrix o (B y))
    (pos : ∀ y ∈ openOrbit ε o, ∀ i : n, 0 < B y i i) (factor : ∀ y ∈ openOrbit ε o, Φ y * B y = y)
    (x : GL n ℂ) {c : Matrix n n ℝ → USign ε'} {y : Matrix n n ℝ} (c_diff : DifferentiableAtU c y)
    (hy : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o) :
    |(skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y).det| =
      ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 * |(skewCoords ∘ₗ logDerivU c y).det| := by
  set L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := lowerLiePart ε 1 o 2⁻¹ with hL
  set U₀ : Matrix n n ℂ := (Φ (x * c y) : Matrix n n ℂ) with hU
  set b : Matrix n n ℂ := B (x * c y) with hbdef
  set C : Matrix n n ℂ := (c y : Matrix n n ℂ) with hC
  set dc := fderiv ℝ (fun z ↦ (c z : Matrix n n ℂ)) y with hdc
  have chain : HasFDerivAt (fun z : Matrix n n ℝ ↦ (Φ (x * c z) : Matrix n n ℂ))
      ((U₀ • L ∘L .mulLeftRight ℝ _ U₀⁻¹ b⁻¹) ∘L ((x : Matrix n n ℂ) • dc)) y :=
    (hasFDerivAt_unitary_factor_of_mem_openOrbit ho ε tri pos factor hy).comp y
      (f := fun z ↦ (x : Matrix n n ℂ) * c z) (c_diff.hasFDerivAt.const_mul _)
  have U_det : IsUnit U₀.det := isUnit_iff_ne_zero.2 (GeneralLinearGroup.det_ne_zero _)
  have U_gram : U₀ᴴ * signMatrix ε * U₀ = signMatrix ε := mem_U.1 (Φ (x * c y)).2
  have C_gram : Cᴴ * signMatrix ε' * C = signMatrix ε' := mem_U.1 (c y).2
  have J'J' : signMatrix ε' * signMatrix ε' = (1 : Matrix n n ℂ) := signMatrix_mul_self ε'
  have frame : (x : Matrix n n ℂ) * C = U₀ * b := (factor _ hy).symm
  have middle (w : Matrix n n ℂ) :
      U₀⁻¹ * ((x : Matrix n n ℂ) * w) = b * (signMatrix ε' * (Cᴴ * signMatrix ε' * w)) := by
    have left_inv : (signMatrix ε' * Cᴴ * signMatrix ε') * C = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Cᴴ, C_gram, J'J']
    have right_inv : C * (signMatrix ε' * Cᴴ * signMatrix ε') = 1 := mul_eq_one_comm.1 left_inv
    have h : U₀⁻¹ * (x : Matrix n n ℂ) = b * (signMatrix ε' * Cᴴ * signMatrix ε') := by
      have e : (x : Matrix n n ℂ) = U₀ * b * (signMatrix ε' * Cᴴ * signMatrix ε') := by
        rw [← frame, Matrix.mul_assoc, right_inv, Matrix.mul_one]
      conv_lhs => rw [e]
      rw [Matrix.mul_assoc U₀, nonsing_inv_mul_cancel_left _ _ U_det]
    rw [← Matrix.mul_assoc, h]
    simp only [Matrix.mul_assoc]
  have log (v : Matrix n n ℝ) : logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y v =
      signMatrix ε * L (b * (signMatrix ε' * logDerivU c y v) * b⁻¹) := by
    have lhs : logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y v
        = U₀ᴴ * signMatrix ε * (U₀ * L (U₀⁻¹ * ((x : Matrix n n ℂ) * dc v) * b⁻¹)) := by
      change U₀ᴴ * signMatrix ε *
        fderiv ℝ (fun z : Matrix n n ℝ ↦ (Φ (x * c z) : Matrix n n ℂ)) y v = _
      rw [chain.fderiv]
      rfl
    have rhs : logDerivU c y v = Cᴴ * signMatrix ε' * dc v := rfl
    rw [lhs, ← Matrix.mul_assoc, U_gram, middle, rhs]
  have split : skewCoords ∘ₗ logDerivU (fun z : Matrix n n ℝ ↦ Φ (x * c z)) y =
      (skewCoords ∘ₗ mulLeft ℝ (signMatrix ε) ∘ₗ L ∘ₗ mulLeftRight ℝ (b, b⁻¹) ∘ₗ
        mulLeft ℝ (signMatrix ε') ∘ₗ skewOfReal) ∘ₗ skewCoords ∘ₗ logDerivU c y := by
    refine LinearMap.ext fun v ↦ ?_
    have back : skewOfReal (skewCoords (logDerivU c y v)) = logDerivU c y v :=
      skewOfReal_skewCoords (conjTranspose_logDerivU c_diff v)
    simp only [LinearMap.comp_apply, back, log]
    rfl
  rw [split, det_comp, abs_mul, abs_det_lowerLiePart ho ε (tri _ hy) (pos _ hy) ε']

/-- Change of variables on flags: the integral of a density over `x U(ε') ∩ U(ε) B` is at most that
over `U(ε) ∩ x U(ε') B`. -/
lemma lintegral_openOrbit_le (ho : o.Injective) (ε ε' : n → ℤˣ) (x : GL n ℂ) (f : Matrix n n ℂ → ℝ)
    (hf : IsFlagDensity o f) :
    ∫⁻ g : USign ε', (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * g) ≤
      ∫⁻ g : USign ε, {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator
        (ENNReal.ofReal ∘ f) g := by
  choose! Φ B tri pos factor using fun y : Matrix n n ℂ ↦
    exists_mul_isBorelMatrix_of_mem_openOrbit ho ε (y := y)
  set c : Matrix n n ℝ → USign ε' := cayleyChart (signMatrix ε') with hc
  set chart : Set (Matrix n n ℝ) := {y | (cayleyDenom (signMatrix ε') y).det ≠ 0}
  set good : Set (Matrix n n ℝ) := {y | (x : Matrix n n ℂ) * c y ∈ openOrbit ε o} with hgood
  have x_det : IsUnit (x : Matrix n n ℂ).det :=
    isUnit_iff_ne_zero.2 (GeneralLinearGroup.det_ne_zero _)
  have good_meas : MeasurableSet good := by
    have opn : IsOpen {g : USign ε' | (x : Matrix n n ℂ) * g ∈ openOrbit ε o} :=
      (isOpen_openOrbit ε o).preimage (by fun_prop)
    exact measurable_cayleyChart opn.measurableSet
  -- the other frame: `x⁻¹ Φ(x g) = g B(x g)⁻¹`
  have other (g : Matrix n n ℂ) (mem : (x : Matrix n n ℂ) * g ∈ openOrbit ε o) :
      (x : Matrix n n ℂ)⁻¹ * Φ (x * g) = g * (B (x * g))⁻¹ := by
    have B_det : IsUnit (B (x * g)).det := isUnit_iff_ne_zero.2 (tri _ mem).2
    have e : (Φ (x * g) : Matrix n n ℂ) = x * g * (B (x * g))⁻¹ := by
      conv_rhs => enter [1]; rw [← factor _ mem]
      rw [mul_nonsing_inv_cancel_right _ _ B_det]
    rw [e, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ x_det]
  have injective : (good ∩ chart).InjOn fun y ↦ Φ (x * c y) := by
    rintro z ⟨z_good, z_chart⟩ y ⟨y_good, y_chart⟩ same
    have frames : (c z : Matrix n n ℂ) * (B (x * c z))⁻¹ = c y * (B (x * c y))⁻¹ := by
      rw [← other _ z_good, ← other _ y_good]
      exact congrArg (fun u : USign ε ↦ (x : Matrix n n ℂ)⁻¹ * u) same
    refine cayleyChart_injOn z_chart y_chart
      ((tri _ z_good).inv.unitary_eq_of_mul_eq ho ε' (tri _ y_good).inv frames fun i ↦ ?_)
    rw [(tri _ z_good).inv_apply_diag ho, (tri _ y_good).inv_apply_diag ho, inv_div_inv]
    obtain ⟨r, r_pos, r_eq⟩ := RCLike.pos_iff_exists_ofReal.1 (pos _ z_good i)
    obtain ⟨s, s_pos, s_eq⟩ := RCLike.pos_iff_exists_ofReal.1 (pos _ y_good i)
    rw [← r_eq, ← s_eq]
    have h : (0 : ℂ) < ((r / s : ℝ) : ℂ) := zero_lt_real.2 (div_pos r_pos s_pos)
    rwa [ofReal_div] at h
  set w : Matrix n n ℝ → ℝ := fun y ↦ cayleyDensity (signMatrix ε') y
  set m : Matrix n n ℝ → ℝ := fun y ↦ ‖diagChar (twoRho o ⊤) (B (x * c y))‖ ^ 2 with hm
  have jacobian (y : Matrix n n ℝ) (hy : y ∈ good ∩ chart) :
      DifferentiableAtU (fun z ↦ Φ (x * c z)) y ∧
      |(skewCoords ∘ₗ logDerivU (fun z ↦ Φ (x * c z)) y).det| = m y * w y := by
    obtain ⟨y_good, y_chart⟩ := hy
    obtain ⟨c_diff, c_jac⟩ := abs_det_logDerivU_cayleyChart (J := signMatrix ε') y_chart
    have Φ_diff : DifferentiableAt ℝ (fun v : Matrix n n ℂ ↦ (Φ v : Matrix n n ℂ)) (x * c y) :=
      (hasFDerivAt_unitary_factor_of_mem_openOrbit ho ε tri pos factor y_good).differentiableAt
    refine ⟨Φ_diff.comp (f := fun z ↦ (x : Matrix n n ℂ) * c z) y
      (DifferentiableAt.const_mul c_diff _), ?_⟩
    rw [abs_det_logDerivU_unitary_factor ho tri pos factor x c_diff y_good, c_jac]
  set vol : ℝ := volU (Fintype.card n)
  -- change variables; the unit scalar that moves into the chart is removed by invariance
  obtain ⟨u, change⟩ : ∃ u : USign ε, ∀ F : USign ε → ENNReal,
      ∫⁻ y in good ∩ chart, .ofReal (m y * w y / vol) * F (u * Φ (x * c y)) ≤ ∫⁻ g, F g :=
    (Haar.lintegral_chart_rotate_le (.refl ℝ (Matrix n n ℝ)) (.id volume)
      (good_meas.inter (by measurability)) injective (fun y hy ↦ (jacobian y hy).1)
      fun y hy ↦ (jacobian y hy).2).exists.elim fun t ht ↦ ⟨circleScalar t, ht⟩
  set F : USign ε → ENNReal := fun g ↦
    {y : Matrix n n ℂ | (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε' o}.indicator (.ofReal ∘ f) g with hF
  have pointwise (y : Matrix n n ℝ) :
      .ofReal (w y / vol) * (openOrbit ε o).indicator (ENNReal.ofReal ∘ f) (x * c y) =
        good.indicator (fun y ↦ .ofReal (m y * w y / vol) * F (Φ (x * c y))) y := by
    by_cases mem : (x : Matrix n n ℂ) * c y ∈ openOrbit ε o
    · have in_other : (x : Matrix n n ℂ)⁻¹ * Φ (x * c y) ∈ openOrbit ε' o :=
        ⟨c y, (B (x * c y))⁻¹, (tri _ mem).inv, other _ mem⟩
      have value : f (x * c y) = m y * f (Φ (x * c y)) := by
        have h := hf (Φ (x * c y)) (B (x * c y)) (tri _ mem)
        rw [smul_eq_mul] at h
        conv_lhs => rw [← factor _ mem]
        exact h
      have F_eq : F (Φ (x * c y)) = .ofReal (f (Φ (x * c y))) := Set.indicator_of_mem in_other _
      have m_nonneg : 0 ≤ m y := sq_nonneg _
      rw [Set.indicator_of_mem mem, Set.indicator_of_mem (show y ∈ good from mem), F_eq,
        Function.comp_apply, value, mul_div_assoc, ENNReal.ofReal_mul m_nonneg,
        ENNReal.ofReal_mul m_nonneg]
      ring
    · rw [Set.indicator_of_notMem mem, Set.indicator_of_notMem (show y ∉ good from mem), mul_zero]
  calc _ = ∫⁻ y in chart, .ofReal (w y / vol) * (openOrbit ε o).indicator (.ofReal ∘ f) (x * c y) :=
        lintegral_eq_cayleyChart _
    _ = ∫⁻ y in good ∩ chart, .ofReal (m y * w y / vol) * F (Φ (x * c y)) := by
        rw [lintegral_congr pointwise, setLIntegral_indicator good_meas]
    _ ≤ ∫⁻ g, F (u⁻¹ * g) := by simpa only [inv_mul_cancel_left] using change fun g ↦ F (u⁻¹ * g)
    _ = ∫⁻ g, F g := lintegral_mul_left_eq_self F u⁻¹

/-- By Gram-Schmidt every invertible matrix is a unitary times a triangular matrix. -/
lemma mem_openOrbit_one (o : n → ℤ) (y : GL n ℂ) : (y : Matrix n n ℂ) ∈ openOrbit 1 o := by
  obtain ⟨b, b_tri, orth⟩ := exists_orthonormal_mul o ⟨y.inv, y.inv_val⟩
  have b_borel : IsBorelMatrix o (b : Matrix n n ℂ) := ⟨b_tri, GeneralLinearGroup.det_ne_zero b⟩
  refine ⟨⟨y * b, by simpa [mem_U] using orth⟩, (b : Matrix n n ℂ)⁻¹, b_borel.inv, ?_⟩
  change (y : Matrix n n ℂ) = (y : Matrix n n ℂ) * b * (b : Matrix n n ℂ)⁻¹
  rw [mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 b_borel.2)]

end OpenFlagOrbit

/-! ## Integrals of densities over unitary groups -/

section UnitaryIntegrals

open Matrix MeasureTheory Complex ComplexOrder Norms.L2Operator LinearMap Finset U

variable {n : Type} [Fintype n] [DecidableEq n] {o : n → ℤ}

/-- The integral of `g ↦ f (x * g)` over `U(ε)` is that of `f` over `U(n) ∩ x U(ε) B`. -/
lemma lintegral_mul_left_eq_setLIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {f : Matrix n n ℂ → ℝ} (hf : IsFlagDensity o f) (x : GL n ℂ) :
    ∫⁻ g : USign ε, ENNReal.ofReal (f (x * g)) =
      ∫⁻ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o},
        ENNReal.ofReal (f k) := by
  classical
  set S : Set (USign (1 : n → ℤˣ)) := {k | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o} with hS
  have S_meas : MeasurableSet S :=
    ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  have everywhere (g : USign ε) : (x : Matrix n n ℂ) * g ∈ openOrbit 1 o :=
    mem_openOrbit_one o (x * g)
  have shifted : IsFlagDensity o fun y : Matrix n n ℂ ↦ f (x * y) := fun y b hb ↦ by
    have h := hf (x * y) b hb
    simpa only [Units.val_mul, Matrix.mul_assoc] using h
  have x_inv : ((x⁻¹ : GL n ℂ) : Matrix n n ℂ) = (x : Matrix n n ℂ)⁻¹ := coe_units_inv x
  have cancel (y : Matrix n n ℂ) : (x : Matrix n n ℂ) * ((x : Matrix n n ℂ)⁻¹ * y) = y :=
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.2 (GeneralLinearGroup.det_ne_zero _))
  rw [← lintegral_indicator S_meas]
  apply le_antisymm
  · have h := lintegral_openOrbit_le ho 1 ε x f hf
    refine (lintegral_congr fun g ↦ ?_).trans_le (h.trans_eq (lintegral_congr fun k ↦ ?_))
    · rw [Set.indicator_of_mem (everywhere g), Function.comp_apply]
    · by_cases mem : k ∈ S
      · rw [Set.indicator_of_mem mem, Set.indicator_of_mem (show (k : Matrix n n ℂ) ∈ {y |
          (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε o} from mem), Function.comp_apply]
      · rw [Set.indicator_of_notMem mem, Set.indicator_of_notMem (show (k : Matrix n n ℂ) ∉ {y |
          (x : Matrix n n ℂ)⁻¹ * y ∈ openOrbit ε o} from mem)]
  · have h := lintegral_openOrbit_le ho ε 1 x⁻¹ _ shifted
    refine (lintegral_congr fun k ↦ ?_).trans_le (h.trans_eq (lintegral_congr fun g ↦ ?_))
    · by_cases mem : k ∈ S
      · have mem' : ((x⁻¹ : GL n ℂ) : Matrix n n ℂ) * k ∈ openOrbit ε o := by rwa [x_inv]
        rw [Set.indicator_of_mem mem, Set.indicator_of_mem mem', Function.comp_apply, x_inv, cancel]
      · have mem' : ((x⁻¹ : GL n ℂ) : Matrix n n ℂ) * k ∉ openOrbit ε o := by rwa [x_inv]
        rw [Set.indicator_of_notMem mem, Set.indicator_of_notMem mem']
    · have mem : (g : Matrix n n ℂ) ∈ {y : Matrix n n ℂ |
          ((x⁻¹ : GL n ℂ) : Matrix n n ℂ)⁻¹ * y ∈ openOrbit 1 o} := by
        change ((x⁻¹ : GL n ℂ) : Matrix n n ℂ)⁻¹ * g ∈ openOrbit 1 o
        rw [← coe_units_inv, inv_inv]
        exact everywhere g
      rw [Set.indicator_of_mem mem, Function.comp_apply]

/-- `g ↦ F (x * g)` is integrable on `U(ε)`. -/
lemma integrable_mul_left_of_isFlagDensity (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    Integrable fun g : USign ε ↦ F (x * g) := by
  have size : IsFlagDensity o fun y : Matrix n n ℂ ↦ ‖F y‖ := fun y b hb ↦ by
    simp only [hF_density y b hb, norm_smul, smul_eq_mul, Real.norm_of_nonneg (sq_nonneg _)]
  have compact : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtype_val)
  refine ⟨(hF_cont.comp' (f := fun g : USign ε ↦ x * g) (by fun_prop)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm, lintegral_mul_left_eq_setLIntegral_openOrbit ho ε size x]
  exact (setLIntegral_le_lintegral _ _).trans_lt
    ((hasFiniteIntegral_iff_norm _).1 compact.hasFiniteIntegral)

/-- The integral of `g ↦ F (x * g)` over `U(ε)` is that of `F` over `U(n) ∩ x U(ε) B`. -/
lemma integral_mul_left_eq_setIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {F : Matrix n n ℂ → ℂ} (hF_density : IsFlagDensity o F)
    (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ g : USign ε, F (x * g) =
      ∫ k in {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o}, F k := by
  set S : Set (USign (1 : n → ℤˣ)) := {k | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit ε o} with hS
  have compact : Integrable fun k : USign (1 : n → ℤˣ) ↦ F k :=
    DiscreteSeries.integrable_of_compactSpace (hF_cont.comp' continuous_subtype_val)
  have left := integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont x
  have right : Integrable (fun k : USign (1 : n → ℤˣ) ↦ F k) (volume.restrict S) :=
    compact.restrict
  -- the real and imaginary parts are real densities
  have part (φ : ℂ →L[ℝ] ℝ) : ∫ g : USign ε, φ (F (x * g)) = ∫ k in S, φ (F k) := by
    have density : IsFlagDensity o fun y : Matrix n n ℂ ↦ φ (F y) := fun y b hb ↦ by
      simp only [hF_density y b hb, map_smul]
    have opposite : IsFlagDensity o fun y : Matrix n n ℂ ↦ -φ (F y) := fun y b hb ↦ by
      simp only [hF_density y b hb, map_smul, smul_neg]
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp left),
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (φ.integrable_comp right),
      lintegral_mul_left_eq_setLIntegral_openOrbit ho ε density x,
      lintegral_mul_left_eq_setLIntegral_openOrbit ho ε opposite x]
  apply Complex.ext
  · have a := integral_re left
    have b := integral_re right
    exact a.symm.trans ((part reCLM).trans b)
  · have a := integral_im left
    have b := integral_im right
    exact a.symm.trans ((part imCLM).trans b)

/-- A continuous density on flags is integrable on `U(diag ε)`. -/
lemma integrable_haar_of_isFlagDensity (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    Integrable fun g : USign ε ↦ F g := by
  have h := integrable_mul_left_of_isFlagDensity ho ε hF_density hF_cont 1
  simpa only [Units.val_one, Matrix.one_mul] using h

/-- The integral of a density over `U(diag ε)` is its integral over the part of `U(n)` in
`openOrbit ε o`. -/
lemma integral_haar_eq_setIntegral_openOrbit (ho : o.Injective) (ε : n → ℤˣ) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    ∫ g : USign ε, F g =
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}, F k := by
  have h := integral_mul_left_eq_setIntegral_openOrbit ho ε hF_density hF_cont 1
  simpa only [Units.val_one, Matrix.one_mul, inv_one] using h

/-- The integral over `U(diag ε)` is the integral over `U(n)` less that over the part outside the
open orbit. -/
lemma integral_eq_sub_setIntegral_compl_openOrbit (ho : o.Injective) (ε : n → ℤˣ)
    {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) :
    Integrable (fun g : USign ε ↦ F g) ∧
    ∫ g : USign ε, F g = (∫ k : USign (1 : n → ℤˣ), F k) -
      ∫ k in {k : USign (1 : n → ℤˣ) | (k : Matrix n n ℂ) ∈ openOrbit ε o}ᶜ, F k := by
  refine ⟨integrable_haar_of_isFlagDensity ho ε hF_density hF_cont, ?_⟩
  set S : Set (USign (1 : n → ℤˣ)) := {k | (k : Matrix n n ℂ) ∈ openOrbit ε o} with hS
  have S_meas : MeasurableSet S := ((isOpen_openOrbit ε o).preimage (by fun_prop)).measurableSet
  have total := integral_add_compl S_meas (integrable_haar_of_isFlagDensity ho 1 hF_density hF_cont)
  rw [integral_haar_eq_setIntegral_openOrbit ho ε hF_density hF_cont, ← hS, ← total,
    add_sub_cancel_right]

/-- The integral over `U(n)` of a density is invariant under left translation by any invertible
matrix. -/
lemma integral_unitary_mul_left_of_density (ho : o.Injective) {F : Matrix n n ℂ → ℂ}
    (hF_density : IsFlagDensity o F) (hF_cont : Continuous fun y : GL n ℂ ↦ F y) (x : GL n ℂ) :
    ∫ k : USign (1 : n → ℤˣ), F (x * k) = ∫ k : USign (1 : n → ℤˣ), F k := by
  have all : {k : USign (1 : n → ℤˣ) | (x : Matrix n n ℂ)⁻¹ * k ∈ openOrbit 1 o} = Set.univ := by
    refine Set.eq_univ_of_forall fun k ↦ ?_
    have h := mem_openOrbit_one o (x⁻¹ * (k : GL n ℂ))
    rwa [Units.val_mul, coe_units_inv] at h
  rw [integral_mul_left_eq_setIntegral_openOrbit ho 1 hF_density hF_cont x, all,
    Measure.restrict_univ]

end UnitaryIntegrals

/-! ## Densities on the block diagonal group -/

section Densities

open Matrix MeasureTheory Finset

variable {n : Type} [Fintype n] [DecidableEq n] {ε : n → ℤˣ}

/-- The indices `i` of sign `ε i = 1`. -/
abbrev PosIndex (ε : n → ℤˣ) : Type := {i : n // ε i = 1}

/-- The indices `i` of sign `ε i ≠ 1`, that is `ε i = -1`. -/
abbrev NegIndex (ε : n → ℤˣ) : Type := {i : n // ¬ε i = 1}

/-- The block diagonal matrix with the block `a` on the indices of sign `1` and the block `b` on
the others. -/
noncomputable def signBlocks (ε : n → ℤˣ) (a : Matrix (PosIndex ε) (PosIndex ε) ℂ)
    (b : Matrix (NegIndex ε) (NegIndex ε) ℂ) : Matrix n n ℂ :=
  reindex (Equiv.sumCompl (ε · = 1)) (Equiv.sumCompl (ε · = 1)) (fromBlocks a 0 0 b)

section

variable {a a' : Matrix (PosIndex ε) (PosIndex ε) ℂ} {b b' : Matrix (NegIndex ε) (NegIndex ε) ℂ}

omit [DecidableEq n] in
theorem signBlocks_mul :
    signBlocks ε a b * signBlocks ε a' b' = signBlocks ε (a * a') (b * b') := by
  unfold signBlocks
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

theorem det_signBlocks : (signBlocks ε a b).det = a.det * b.det := by
  rw [signBlocks, det_reindex_self, det_fromBlocks_zero₂₁]

section

omit [Fintype n]

theorem signBlocks_one : signBlocks ε 1 1 = 1 := by
  rw [signBlocks, fromBlocks_one, reindex_apply, submatrix_one_equiv]

omit [DecidableEq n] in
theorem conjTranspose_signBlocks : (signBlocks ε a b)ᴴ = signBlocks ε aᴴ bᴴ := by
  unfold signBlocks
  rw [conjTranspose_reindex, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]

omit [DecidableEq n] in
/-- The entries of `signBlocks ε a b`: those of `a` or `b` at indices of equal sign, else zero. -/
theorem signBlocks_apply (i j : n) : signBlocks ε a b i j =
    if hi : ε i = 1 then if hj : ε j = 1 then a ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if hj : ε j = 1 then 0 else b ⟨i, hi⟩ ⟨j, hj⟩ := by
  unfold signBlocks
  rw [reindex_apply, submatrix_apply]
  split_ifs with hi hj hj <;>
    simp only [Equiv.sumCompl_symm_apply_of_pos, Equiv.sumCompl_symm_apply_of_neg, hi, hj,
      not_false_eq_true, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]

end

/-- The matrix `signBlocks ε a b` lies in `blockDiagAlg ε`. -/
theorem signBlocks_mem_blockDiagAlg : signBlocks ε a b ∈ blockDiagAlg ε := by
  refine mem_blockDiagAlg.2 fun i j differ ↦ ?_
  rw [signBlocks_apply]
  split_ifs with hi hj hj
  · exact absurd (hi.trans hj.symm) differ
  · rfl
  · rfl
  · exact absurd (((Int.units_eq_one_or _).resolve_left hi).trans
      ((Int.units_eq_one_or _).resolve_left hj).symm) differ

omit [Fintype n] in
theorem signBlocks_eq_one_iff : signBlocks ε a b = 1 ↔ a = 1 ∧ b = 1 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, signBlocks_one]⟩
  · ext i j
    have e := congrFun₂ h i.1 j.1
    rw [signBlocks_apply, dif_pos i.2, dif_pos j.2] at e
    rw [e]
    simp only [Matrix.one_apply, Subtype.ext_iff]
  · ext i j
    have e := congrFun₂ h i.1 j.1
    rw [signBlocks_apply, dif_neg i.2, dif_neg j.2] at e
    rw [e]
    simp only [Matrix.one_apply, Subtype.ext_iff]

/-- A block diagonal matrix with unitary blocks preserves the form `diag ε`. -/
theorem signBlocks_preserves_form (ha : aᴴ * a = 1) (hb : bᴴ * b = 1) :
    (signBlocks ε a b)ᴴ * signMatrix ε * signBlocks ε a b = signMatrix ε := by
  have unit : (signBlocks ε a b)ᴴ * signBlocks ε a b = 1 := by
    rw [conjTranspose_signBlocks, signBlocks_mul, ha, hb, signBlocks_one]
  have commute : signMatrix ε * signBlocks ε a b = signBlocks ε a b * signMatrix ε :=
    (DiscreteSeries.mem_blockDiagAlg_iff_commute.1 signBlocks_mem_blockDiagAlg).symm
  rw [Matrix.mul_assoc, commute, ← Matrix.mul_assoc, unit, Matrix.one_mul]

/-- A block diagonal matrix is invertible and triangular for the order `o` if both blocks are. -/
theorem isBorelMatrix_signBlocks {o : n → ℤ} (ha : IsBorelMatrix (fun i : PosIndex ε ↦ o i) a)
    (hb : IsBorelMatrix (fun i : NegIndex ε ↦ o i) b) : IsBorelMatrix o (signBlocks ε a b) := by
  constructor
  · intro i j below
    rw [signBlocks_apply]
    split_ifs with hi hj hj
    · exact ha.1 below
    · rfl
    · rfl
    · exact hb.1 below
  · rw [det_signBlocks]
    exact mul_ne_zero ha.2 hb.2

omit [DecidableEq n] in
/-- `diagChar` splits over the two blocks. -/
theorem diagChar_signBlocks (w : n → ℤ) : diagChar w (signBlocks ε a b) =
    diagChar (fun i : PosIndex ε ↦ w i) a * diagChar (fun i : NegIndex ε ↦ w i) b := by
  have pos (i : PosIndex ε) : signBlocks ε a b i.1 i.1 = a i i := by
    rw [signBlocks_apply, dif_pos i.2, dif_pos i.2]
  have neg (i : NegIndex ε) : signBlocks ε a b i.1 i.1 = b i i := by
    rw [signBlocks_apply, dif_neg i.2, dif_neg i.2]
  unfold diagChar
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ ε i = 1)]
  simp only [pos, neg]

end

/-- Every matrix in `blockDiagAlg ε` has the form `signBlocks ε a b`. -/
theorem exists_eq_signBlocks {y : Matrix n n ℂ} (hy : y ∈ blockDiagAlg ε) :
    ∃ (a : Matrix (PosIndex ε) (PosIndex ε) ℂ) (b : Matrix (NegIndex ε) (NegIndex ε) ℂ),
      y = signBlocks ε a b := by
  refine ⟨y.submatrix Subtype.val Subtype.val, y.submatrix Subtype.val Subtype.val, ?_⟩
  ext i j
  rw [signBlocks_apply]
  split_ifs with hi hj hj
  · rfl
  · exact mem_blockDiagAlg.1 hy i j fun e ↦ hj (e.symm.trans hi)
  · exact mem_blockDiagAlg.1 hy i j fun e ↦ hi (e.trans hj)
  · rfl

omit [Fintype n] [DecidableEq n] in
/-- A block diagonal matrix depends continuously on its two blocks. -/
@[fun_prop] theorem continuous_signBlocks {X : Type*} [TopologicalSpace X]
    {a : X → Matrix (PosIndex ε) (PosIndex ε) ℂ} {b : X → Matrix (NegIndex ε) (NegIndex ε) ℂ}
    (ha : Continuous a) (hb : Continuous b) : Continuous fun x : X ↦ signBlocks ε (a x) (b x) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [signBlocks_apply]
  split_ifs
  exacts [ha.matrix_elem _ _, continuous_const, continuous_const, hb.matrix_elem _ _]

/-- The homomorphism `U(p) × U(q) → K` that puts two unitary matrices on the diagonal. -/
noncomputable def signBlocksHom (ε : n → ℤˣ) :
    USign (1 : PosIndex ε → ℤˣ) × USign (1 : NegIndex ε → ℤˣ) →* maxCompactU ε :=
  MonoidHom.mk'
    (fun u ↦ ⟨U.of IsHermitianInvolution.isUnit (signBlocks ε u.1 u.2)
        (signBlocks_preserves_form (by simpa using mem_U.1 u.1.2) (by simpa using mem_U.1 u.2.2)),
      mem_maxCompactU.2 signBlocks_mem_blockDiagAlg⟩)
    fun u v ↦ Subtype.ext <| Subtype.ext <| Units.ext (by simp [signBlocks_mul])

theorem coe_signBlocksHom (u : USign (1 : PosIndex ε → ℤˣ)) (v : USign (1 : NegIndex ε → ℤˣ)) :
    (signBlocksHom ε (u, v) : Matrix n n ℂ) = signBlocks ε u v := rfl

theorem continuous_signBlocksHom : Continuous (signBlocksHom ε) := by
  rw [continuous_induced_rng, continuous_U_iff_matrix]
  exact continuous_signBlocks (by fun_prop) (by fun_prop)

/-- Every element of `K` is block diagonal with unitary blocks. -/
theorem signBlocksHom_surjective : Function.Surjective (signBlocksHom ε) := by
  intro k
  set A : Matrix n n ℂ := ((k : USign ε) : Matrix n n ℂ) with hA
  obtain ⟨a, b, hk⟩ := exists_eq_signBlocks (mem_maxCompactU.1 k.prop)
  have unit : Aᴴ * A = 1 := by
    have h : Aᴴ * 1 * A = 1 := mem_U.1 k.property
    rwa [Matrix.mul_one] at h
  rw [hA, hk, conjTranspose_signBlocks, signBlocks_mul, signBlocks_eq_one_iff] at unit
  refine ⟨(U.of IsHermitianInvolution.isUnit a (by simpa using unit.1),
    U.of IsHermitianInvolution.isUnit b (by simpa using unit.2)), ?_⟩
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  exact hk.symm

/-- The product of the Haar measures of `U(p)` and `U(q)` is carried to `haarK ε`. -/
theorem measurePreserving_signBlocksHom :
    MeasurePreserving (signBlocksHom ε) (volume.prod volume) (haarK ε) :=
  MonoidHom.measurePreserving continuous_signBlocksHom signBlocksHom_surjective (by simp)

/-- Fubini's theorem on `K ≃ U(p) × U(q)`. -/
theorem integral_haarK_eq_integral_signBlocksHom {φ : maxCompactU ε → ℂ} (hφ : Continuous φ) :
    ∫ k : maxCompactU ε, φ k ∂haarK ε = ∫ u : USign (1 : PosIndex ε → ℤˣ),
      ∫ v : USign (1 : NegIndex ε → ℤˣ), φ (signBlocksHom ε (u, v)) :=
  (measurePreserving_signBlocksHom.fubini (DiscreteSeries.integrable_of_compactSpace hφ)).right.symm

omit [DecidableEq n] in
/-- On the indices of one sign, `2ρ` of `-l` on the block is minus the compact `2ρ` of `l`. -/
theorem twoRho_subtype (l : n → ℤ) {p : n → Prop} [DecidablePred p]
    (hp : ∀ i j : n, p i → (p j ↔ ε i = ε j)) :
    twoRho (fun i : {i : n // p i} ↦ (-l) i) ⊤ =
      fun i : {i : n // p i} ↦ (-twoRho l fun i j : n ↦ ε i = ε j) i := by
  classical
  funext i
  rw [twoRho_eq_sum_sign, Pi.neg_apply, twoRho_eq_sum_sign, ← sum_filter, ← sum_neg_distrib,
    sum_subtype (p := p) (univ.filter fun j ↦ ε i.1 = ε j)
      (fun j ↦ by simpa using (hp i.1 j i.2).symm)]
  refine sum_congr rfl fun j _ ↦ ?_
  have e : (-l) i.1 - (-l) j.1 = -(l i.1 - l j.1) := by
    simp only [Pi.neg_apply]
    ring
  simp only [Pi.top_apply, Prop.top_eq_true, if_true, e, Int.sign_neg]

/-- A continuous density on the block diagonal group has an integral over `K` that is invariant
under left translation by invertible block diagonal matrices: apply the case of one unitary group in
each block and swap the two integrals. -/
theorem integral_haarK_mul_left_of_density {l : n → ℤ} (hl : l.Injective) {F : Matrix n n ℂ → ℂ}
    (hF_cont : ContinuousOn F {y : Matrix n n ℂ | y ∈ blockDiagAlg ε ∧ y.det ≠ 0})
    (hF_borel : ∀ y ∈ blockDiagAlg ε, y.det ≠ 0 → ∀ b ∈ blockDiagAlg ε, IsBorelMatrix (-l) b →
      F (y * b) = ‖diagChar (-twoRho l fun i j : n ↦ ε i = ε j) b‖ ^ 2 * F y)
    {x : Matrix n n ℂ} (hx_mem : x ∈ blockDiagAlg ε) (hx_det : x.det ≠ 0) :
    ∫ k : maxCompactU ε, F (x * k) ∂haarK ε = ∫ k : maxCompactU ε, F k ∂haarK ε := by
  obtain ⟨a, c, x_blocks⟩ := exists_eq_signBlocks hx_mem
  rw [x_blocks, det_signBlocks] at hx_det
  obtain ⟨a_det, c_det⟩ := mul_ne_zero_iff.1 hx_det
  set y₀ : GL (PosIndex ε) ℂ := GeneralLinearGroup.mkOfDetNeZero a a_det
  set z₀ : GL (NegIndex ε) ℂ := GeneralLinearGroup.mkOfDetNeZero c c_det
  set f : GL (PosIndex ε) ℂ → GL (NegIndex ε) ℂ → ℂ := fun y z ↦ F (signBlocks ε y z) with hf
  have frame (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      signBlocks ε y z ∈ blockDiagAlg ε ∧ (signBlocks ε y z).det ≠ 0 := by
    refine ⟨signBlocks_mem_blockDiagAlg, ?_⟩
    rw [det_signBlocks]
    exact mul_ne_zero (GeneralLinearGroup.det_ne_zero y) (GeneralLinearGroup.det_ne_zero z)
  have f_cont : Continuous fun q : GL (PosIndex ε) ℂ × GL (NegIndex ε) ℂ ↦ f q.1 q.2 :=
    hF_cont.comp_continuous (by fun_prop) fun q ↦ frame q.1 q.2
  have sign_pos (i j : n) (hi : ε i = 1) : ε j = 1 ↔ ε i = ε j := by rw [hi, eq_comm]
  have sign_neg (i j : n) (hi : ¬ε i = 1) : ¬ε j = 1 ↔ ε i = ε j := by
    have hi' := (Int.units_eq_one_or (ε i)).resolve_left hi
    rcases Int.units_eq_one_or (ε j) with h | h <;> simp [hi', h]
  have inj : (-l).Injective := fun i j h ↦ hl (neg_injective h)
  set op : PosIndex ε → ℤ := fun i ↦ (-l) i with hop
  set oq : NegIndex ε → ℤ := fun i ↦ (-l) i with hoq
  have rule (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ)
      {s : Matrix (PosIndex ε) (PosIndex ε) ℂ} {t : Matrix (NegIndex ε) (NegIndex ε) ℂ}
      (hs : IsBorelMatrix op s) (ht : IsBorelMatrix oq t) :
      F (signBlocks ε (y * s) (z * t)) =
        ‖diagChar (twoRho op ⊤) s * diagChar (twoRho oq ⊤) t‖ ^ 2 * f y z := by
    rw [hop, hoq, twoRho_subtype l sign_pos, twoRho_subtype l sign_neg, ← signBlocks_mul,
      ← diagChar_signBlocks]
    exact hF_borel _ (frame y z).1 (frame y z).2 _ signBlocks_mem_blockDiagAlg
      (isBorelMatrix_signBlocks hs ht)
  have one_borel {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → ℤ) :
      IsBorelMatrix w (1 : Matrix ι ι ℂ) := ⟨blockTriangular_one, by simp⟩
  have first (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ u : USign (1 : PosIndex ε → ℤˣ), f (y * u) z
        = ∫ u : USign (1 : PosIndex ε → ℤˣ), f u z := by
    have density : IsFlagDensity op fun s ↦ F (signBlocks ε s z) := fun y' s hs ↦ by
      have h := rule y' z hs (one_borel oq)
      rw [Matrix.mul_one] at h
      simpa [diagChar, f] using h
    exact integral_unitary_mul_left_of_density (fun i j h ↦ Subtype.ext (inj h)) density
      (f_cont.comp (continuous_id.prodMk continuous_const)) y
  have second (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ v : USign (1 : NegIndex ε → ℤˣ), f y (z * v)
        = ∫ v : USign (1 : NegIndex ε → ℤˣ), f y v := by
    have density : IsFlagDensity oq fun t ↦ F (signBlocks ε y t) := fun z' t ht ↦ by
      have h := rule y z' (one_borel op) ht
      rw [Matrix.mul_one] at h
      simpa [diagChar, f] using h
    exact integral_unitary_mul_left_of_density (fun i j h ↦ Subtype.ext (inj h)) density
      (f_cont.comp (continuous_const.prodMk continuous_id)) z
  have iterated (y : GL (PosIndex ε) ℂ) (z : GL (NegIndex ε) ℂ) :
      ∫ k : maxCompactU ε, F (signBlocks ε y z * k) ∂haarK ε =
        ∫ u : USign (1 : PosIndex ε → ℤˣ), ∫ v : USign (1 : NegIndex ε → ℤˣ),
          f (y * u) (z * v) := by
    have cont : Continuous fun k : maxCompactU ε ↦ F (signBlocks ε y z * k) := by
      refine hF_cont.comp_continuous (by fun_prop) fun k ↦
        ⟨mul_mem (frame y z).1 (mem_maxCompactU.1 k.prop), ?_⟩
      rw [det_mul]
      exact mul_ne_zero (frame y z).2 (GeneralLinearGroup.det_ne_zero _)
    rw [integral_haarK_eq_integral_signBlocksHom cont]
    simp only [coe_signBlocksHom, signBlocks_mul, f, Units.val_mul]
  have swap (y : GL (PosIndex ε) ℂ) :
      ∫ u : USign (1 : PosIndex ε → ℤˣ), ∫ v : USign (1 : NegIndex ε → ℤˣ), f (y * u) v
        = ∫ v : USign (1 : NegIndex ε → ℤˣ), ∫ u : USign (1 : PosIndex ε → ℤˣ), f (y * u) v := by
    refine integral_integral_swap (DiscreteSeries.integrable_of_compactSpace ?_)
    exact f_cont.comp (((continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have base := iterated 1 1
  simp only [Units.val_one, signBlocks_one, Matrix.one_mul] at base
  have x_eq : x = signBlocks ε y₀ z₀ := x_blocks
  rw [base, x_eq, iterated]
  simp only [second, one_mul]
  rw [swap, swap 1]
  simp only [first, one_mul]

end Densities

end New
