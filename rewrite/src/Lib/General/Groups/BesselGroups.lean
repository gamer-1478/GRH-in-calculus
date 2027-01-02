import Lib.General.Groups.CongruenceSubgroups
import Mathlib

/-!
# Block triangular matrix groups, unipotent Bessel groups, Levi and parahoric subgroups

Model. Explicit matrices with basis `e₁..e_ϱ`, a middle block, `e*₁..e*_ϱ`. Every group is a zero
pattern: entries prescribed to be those of `1`, or `0` below a level. Closure under products is read
from the sum `∑ₖ x_ik y_kj`. The characters are phases `exp (2i·Im ℓ)` of linear forms `ℓ` in the
entries; they average to zero over a box of one period.
-/

noncomputable section

namespace New

open Matrix Fin Finset IsLocalRing

/-- The shape: `ϱ` hyperbolic planes, a basis `κ` of `X₀` with one marked index, and a vector `z`. -/
structure Shape where
  ϱ : ℕ
  κ : Type
  [fintypeIndex : Fintype κ]
  [decEqIndex : DecidableEq κ]
  k₀ : κ

attribute [instance] Shape.fintypeIndex Shape.decEqIndex

variable {R : Type*} [CommRing R] (𝔰 : Shape) {S : Type*} [Fintype S]
  {a b c : S → Type} (A : ∀ s : S, Matrix (a s) (b s) R)
  {R' : Type*} [CommRing R'] (φ : R →+* R')

/-! ### Kronecker products -/

/-- The entry at `(β, α)` is `∏ s, A s (β s) (α s)`. -/
def kroneckerPi : Matrix (∀ s : S, a s) (∀ s : S, b s) R := of fun β α ↦ ∏ s : S, A s (β s) (α s)

lemma kroneckerPi_mul [DecidableEq S] [∀ s : S, Fintype (b s)]
    (B : ∀ s : S, Matrix (b s) (c s) R) :
    kroneckerPi (fun s : S ↦ A s * B s) = kroneckerPi A * kroneckerPi B := by
  ext β γ
  -- a product of sums is the sum over tuples of products
  calc ∏ s, ∑ j, A s (β s) j * B s j (γ s)
      = ∑ α : ∀ s, b s, ∏ s, A s (β s) (α s) * B s (α s) (γ s) :=
        Fintype.prod_sum fun s j ↦ A s (β s) j * B s j (γ s)
    _ = ∑ α : ∀ s, b s, (∏ s, A s (β s) (α s)) * ∏ s, B s (α s) (γ s) :=
        sum_congr rfl fun α _ ↦ prod_mul_distrib

@[simp]
lemma kroneckerPi_one [∀ s : S, DecidableEq (a s)] :
    kroneckerPi (fun s : S ↦ (1 : Matrix (a s) (a s) R)) = 1 := by
  ext β α
  rcases eq_or_ne β α with h | h
  · subst h
    simp [kroneckerPi]
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h]
    exact prod_eq_zero (mem_univ s) (one_apply_ne hs)

lemma kroneckerPi_map : kroneckerPi (fun s : S ↦ (A s).map φ) = (kroneckerPi A).map φ := by
  ext β α
  exact (map_prod φ (fun s ↦ A s (β s) (α s)) univ).symm

/-! ### The character of `ℂ` -/

/-- `exp (c - conj c)`, a unitary character of `ℂ`. -/
def wave (c : ℂ) : ℂ := Complex.exp (c - starRingEnd ℂ c)

/-- `wave` is the phase of the linear form `2·Im`. -/
lemma wave_eq_exp_im (c : ℂ) : wave c = Complex.exp ((2 * c.im : ℝ) * Complex.I) := by
  rw [wave, Complex.sub_conj]

lemma wave_add (c d : ℂ) : wave (c + d) = wave c * wave d := by
  rw [wave, wave, wave, ← Complex.exp_add, map_add, add_sub_add_comm]

@[simp]
lemma norm_wave (c : ℂ) : ‖wave c‖ = 1 := by
  rw [wave_eq_exp_im, Complex.norm_exp_ofReal_mul_I]

/-- Over one period in the imaginary direction the character integrates to zero. -/
lemma integral_wave_period : ∫ t in (0 : ℝ)..Real.pi, wave (t * Complex.I) = 0 := by
  have h (t : ℝ) : wave (t * Complex.I) = Complex.exp ((2 * Complex.I) * t) := by
    rw [wave_eq_exp_im]
    simp [mul_comm, mul_left_comm]
  have h2 : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  simp only [h]
  rw [integral_exp_mul_complex h2,
    show (2 * Complex.I) * (Real.pi : ℂ) = 2 * Real.pi * Complex.I by ring,
    Complex.exp_two_pi_mul_I]
  simp

/-! ### The basis, its levels, the form and the frame -/

/-- `ϱ` indices, a middle set, `ϱ` dual indices. -/
abbrev SplitIndex (ϱ : ℕ) (μ : Type) : Type := Fin ϱ ⊕ μ ⊕ Fin ϱ

abbrev Shape.MiddleIndex : Type := 𝔰.κ ⊕ Unit

abbrev Shape.BesselIndex : Type := SplitIndex 𝔰.ϱ 𝔰.MiddleIndex

abbrev Shape.n : ℕ := 𝔰.ϱ + 1

abbrev Shape.indexX₀ (j : 𝔰.κ) : 𝔰.BesselIndex := Sum.inr (Sum.inl (Sum.inl j))

abbrev Shape.z : 𝔰.BesselIndex := Sum.inr (Sum.inl (Sum.inr ()))

abbrev Shape.top : Fin (𝔰.ϱ + 1) := last 𝔰.ϱ

abbrev Shape.Form (R : Type*) : Type _ := Matrix 𝔰.MiddleIndex 𝔰.MiddleIndex R

abbrev Shape.k : ℕ := Fintype.card 𝔰.κ

abbrev Shape.r : ℕ := Fintype.card 𝔰.BesselIndex

/-- Levels: `i` on `e_i`, `ϱ` on the middle block, `2ϱ - i` on `e*_i`. -/
def BesselIndex.level {ϱ : ℕ} {μ : Type} : SplitIndex ϱ μ → ℕ
  | .inl i => i
  | .inr (.inl _) => ϱ
  | .inr (.inr i) => 2 * ϱ - i

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [LinearOrder α] (lev : n → α)

/-- The index of `e*_a`. -/
@[match_pattern]
abbrev eStar {μ : Type} {ϱ : ℕ} (a : Fin ϱ) : SplitIndex ϱ μ := Sum.inr (Sum.inr a)

/-- Gram matrix of hyperbolic planes plus the middle form `T`, in `3 × 3` block shape. -/
abbrev Floors.hyperbolicGram {μ : Type*} (σ : Type*) [DecidableEq σ] (T : Matrix μ μ R) :
    Matrix (σ ⊕ μ ⊕ σ) (σ ⊕ μ ⊕ σ) R :=
  fromBlocks 0 (fromCols 0 1) (fromRows 0 1) (T.fromBlocks 0 0 0)

/-- The indices of the frame `(e₁, …, e_ϱ, z)`. -/
def Shape.besselFrame : Fin (𝔰.ϱ + 1) → 𝔰.BesselIndex := snoc Sum.inl 𝔰.z

/-- `diag (1, …, 1, -N)` on `X₀ ⊕ ⟨z⟩`. -/
def Shape.middleGram (N : R) : 𝔰.Form R := fromBlocks 1 0 0 (of fun _ _ ↦ -N)

variable {𝔰} (T : 𝔰.Form R)

def Shape.Form.splitGram : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R := Floors.hyperbolicGram (Fin 𝔰.ϱ) T

/-! ### Block triangular groups -/

/-- Invertible matrices with zeros below the block diagonal of `lev`. -/
def parabolic : Subgroup (GL n R) where
  carrier := {g : GL n R | g.val.BlockTriangular lev}
  mul_mem' := fun ha hb ↦ by
    change (_ * _ : Matrix n n R).BlockTriangular lev
    exact ha.mul hb
  one_mem' := by
    change (1 : Matrix n n R).BlockTriangular lev
    exact blockTriangular_one
  inv_mem' := fun {g} hg ↦ by
    have : Invertible g.val := g.invertible
    change (g⁻¹).val.BlockTriangular lev
    rw [coe_units_inv]
    exact blockTriangular_inv_of_blockTriangular hg

/-- The diagonal block of level `a`; in `∑ g_ix h_xj` only `x` of level `a` survive. -/
def blockHom (a : α) : parabolic (R := R) lev →* GL {i : n // lev i = a} R :=
  MonoidHom.toHomUnits
    { toFun g := g.val.val.toSquareBlock lev a
      map_one' := by
        ext i j
        simp [toSquareBlock_def, one_apply, Subtype.ext_iff]
      map_mul' g h := by
        ext i j
        have hg : g.val.val.BlockTriangular lev := g.property
        have hh : h.val.val.BlockTriangular lev := h.property
        change ∑ x, g.val.val i x * h.val.val x j =
          ∑ x : {x // lev x = a}, g.val.val i x * h.val.val x j
        rw [← sum_subtype (univ.filter fun x ↦ lev x = a) (fun x ↦ by simp)
          fun x ↦ g.val.val i x * h.val.val x j]
        refine (sum_filter_of_ne fun x _ hx ↦ ?_).symm
        rcases lt_trichotomy (lev x) a with hlt | heq | hgt
        · have : g.val.val i x = 0 := hg (i.2.symm ▸ hlt)
          exact absurd (by rw [this, zero_mul]) hx
        · exact heq
        · have : h.val.val x j = 0 := hh (j.2.symm ▸ hgt)
          exact absurd (by rw [this, mul_zero]) hx }

/-- Invertible matrices agreeing with `1` on the entries `(i, j)` with `r i j`, where `r i j` forces
`r i k` or `r k j`. -/
def agreeWithOneOn (r : n → n → Prop) (R : Type*) [CommRing R]
    (h_split : ∀ i k j : n, r i j → r i k ∨ r k j) : Subgroup (GL n R) where
  carrier := {u : GL n R | ∀ i j : n, r i j → u i j = (1 : Matrix n n R) i j}
  one_mem' := fun _ _ _ ↦ rfl
  mul_mem' := fun {x y} hx hy i j hij ↦ by
    -- `x y = (x - 1) y + y`, and every term of `(x - 1) y` at `(i, j)` vanishes
    have h : (x.val - 1) * y.val = 0 * y.val + ((x.val * y.val) - y.val) := by
      rw [sub_mul, one_mul, zero_mul, zero_add]
    have key : ((x.val - 1) * y.val) i j = 0 := by
      rw [mul_apply]
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hik : r i k
      · rw [Matrix.sub_apply, hx i k hik, sub_self, zero_mul]
      · have hkj := (h_split i k j hij).resolve_left hik
        have hy' : y.val k j = (1 : Matrix n n R) k j := hy k j hkj
        rw [hy', one_apply]
        split
        · next hk =>
          subst hk
          exact absurd hij hik
        · rw [mul_zero]
    rw [h, zero_mul, zero_add, Matrix.sub_apply, sub_eq_zero] at key
    exact key.trans (hy i j hij)
  inv_mem' := fun {u} hu i j hij ↦ by
    -- rows `k` with `r i k` form a set `I`; `u` has no entry from outside `I` into `I`
    classical
    have hu_tri : u ∈ parabolic fun k : n ↦ if r i k then 0 else 1 := by
      change u.val.BlockTriangular _
      intro l k hlk
      by_cases hik : r i k
      · by_cases hil : r i l
        · simp [hik, hil] at hlk
        · have hlk' := (h_split i l k hik).resolve_left hil
          have hne : l ≠ k := fun e ↦ hil (e ▸ hik)
          exact (hu l k hlk').trans (one_apply_ne hne)
      · simp only [hik, if_false] at hlk
        split at hlk <;> omega
    have hinv : (u⁻¹).val.BlockTriangular fun k : n ↦ if r i k then 0 else 1 :=
      (parabolic _).inv_mem hu_tri
    by_cases hii : r i i
    · have h1 : (u.val * (u⁻¹).val) i j = (1 : Matrix n n R) i j := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [mul_apply, sum_eq_single i] at h1
      · have huii : u.val i i = 1 := (hu i i hii).trans (one_apply_eq i)
        rwa [huii, one_mul] at h1
      · intro k _ hki
        by_cases hik : r i k
        · have : u.val i k = 0 := (hu i k hik).trans (one_apply_ne (Ne.symm hki))
          rw [this, zero_mul]
        · have hkj := (h_split i k j hij).resolve_left hik
          have : (u⁻¹).val k j = 0 := hinv (show _ < _ by simp [hij, hik])
          rw [this, mul_zero]
      · exact fun h ↦ absurd (mem_univ i) h
    · have hne : i ≠ j := fun e ↦ hii (e ▸ hij)
      rw [one_apply_ne hne]
      exact hinv (show _ < _ by simp [hij, hii])

/-- Block upper triangular with identity diagonal blocks. -/
abbrev unitriangular (R : Type*) [CommRing R] : Subgroup (GL n R) :=
  agreeWithOneOn (fun i j : n ↦ lev i ≥ lev j) R fun i k _ hij ↦
    (le_total (lev k) (lev i)).imp_right hij.trans

lemma mem_agreeWithOneOn {r : n → n → Prop} {h_split : ∀ i k j : n, r i j → r i k ∨ r k j}
    {x : GL n R} :
    x ∈ agreeWithOneOn r R h_split ↔ ∀ a b : n, r a b → x a b = (1 : Matrix n n R) a b := .rfl

attribute [simp] mem_agreeWithOneOn

/-- `d⁻¹ u d = 1 + d⁻¹ (u - 1) d`, and the second term is strictly upper triangular. -/
lemma conj_mem_unitriangular {lev : n → α} {u d : GL n R} (hd : d.val.BlockTriangular lev)
    (hu : u ∈ unitriangular lev R) :
    d⁻¹ * u * d ∈ unitriangular lev R := by
  intro i j hij
  have hd_inv : (d⁻¹).val.BlockTriangular lev := (parabolic lev).inv_mem hd
  have h : (d⁻¹ * u * d).val = 1 + (d⁻¹).val * (u.val - 1) * d.val := by
    rw [mul_sub, mul_one, sub_mul, ← Units.val_mul d⁻¹ d, inv_mul_cancel, Units.val_one]
    simp only [Units.val_mul]
    abel
  have zero : ((d⁻¹).val * (u.val - 1) * d.val) i j = 0 := by
    rw [mul_apply]
    refine sum_eq_zero fun l _ ↦ ?_
    by_cases hl : lev j < lev l
    · rw [hd hl, mul_zero]
    rw [mul_apply, sum_eq_zero, zero_mul]
    intro k _
    by_cases hk : lev k < lev i
    · rw [hd_inv hk, zero_mul]
    have hkl : lev l ≤ lev k := ((not_lt.1 hl).trans hij).trans (not_lt.1 hk)
    have : u.val k l = (1 : Matrix n n R) k l := hu k l hkl
    rw [Matrix.sub_apply, this, sub_self, mul_zero]
  change (d⁻¹ * u * d).val i j = _
  rw [h, Matrix.add_apply, zero, add_zero]

/-- A matrix with identity diagonal blocks and zeros below has determinant `1`. -/
lemma det_eq_one_of_unitriangular {lev : n → α} {Z : Matrix n n R}
    (hZ : ∀ a b : n, lev b ≤ lev a → Z a b = (1 : Matrix n n R) a b) :
    Z.det = 1 := by
  have h_tri : Z.BlockTriangular lev := fun a b hab ↦ by
    rw [hZ a b hab.le, one_apply_ne]
    rintro rfl
    exact lt_irrefl _ hab
  rw [h_tri.det]
  refine prod_eq_one fun a _ ↦ ?_
  have : Z.toSquareBlock lev a = 1 := by
    ext x y
    rw [toSquareBlock_def, of_apply, hZ x y (y.2.trans x.2.symm).le]
    simp [one_apply, Subtype.ext_iff]
  rw [this, det_one]

/-! ### Minors, frame matrices and the unitary group -/

/-- The upper left `l × l` minor. -/
def leadingMinor {i : ℕ} (Z : Matrix (Fin i) (Fin i) R) (l : Fin (i + 1)) : R :=
  (Z.submatrix (castLE l.is_le) (castLE l.is_le)).det

variable [StarRing R] (γ : Matrix 𝔰.BesselIndex 𝔰.BesselIndex R)

/-- `diag` with `p` at `k₀` and `1` elsewhere. -/
abbrev Filling.scaleAt {μ : Type*} [DecidableEq μ] (p : R) (k₀ : μ) : Matrix μ μ R :=
  diagonal fun j : μ ↦ if j = k₀ then p else 1

/-- The frame columns of `γ`. -/
abbrev frameImage : Matrix 𝔰.BesselIndex (Fin (𝔰.ϱ + 1)) R := γ.submatrix id 𝔰.besselFrame

/-- The matrix `h(f_j, γ f_l)`. -/
def Shape.Form.frameGram : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  (T.splitGram * γ).submatrix 𝔰.besselFrame 𝔰.besselFrame

/-- The unitary group of the split form. -/
abbrev Shape.Form.G : Subgroup (GL 𝔰.BesselIndex R) := U T.splitGram

variable {T}

/-- The frame rows and columns of `γ`. -/
def frameMatrix (γ : T.G) : Matrix (Fin (𝔰.ϱ + 1)) (Fin (𝔰.ϱ + 1)) R :=
  γ.val.val.submatrix 𝔰.besselFrame 𝔰.besselFrame

/-! ### The Bessel groups, Levi and parahoric subgroups -/

/-- The Bessel unipotent group: unitary and block unitriangular for the levels. -/
def Shape.Form.besselU : Subgroup T.G := (unitriangular BesselIndex.level R).subgroupOf T.G

/-- The elements fixing every frame vector. -/
def Shape.Form.besselFixer : Subgroup T.G :=
  (agreeWithOneOn (fun _ j : 𝔰.BesselIndex ↦ j ∈ Set.range 𝔰.besselFrame) R
    fun _ _ _ hj ↦ Or.inr hj).subgroupOf T.G

def Shape.Form.besselU0 : Subgroup T.G := T.besselU ⊓ T.besselFixer

export Shape (besselFrame middleGram)

export Shape.Form (splitGram frameGram besselU besselFixer besselU0)

variable {k : ℕ} (W : Type) [CommRing W] [IsLocalRing W] (τ : Fin k → ℕ)

/-- Block diagonal matrices: upper and lower block triangular at once. -/
def levi : Subgroup (GL (Fin k) W) := parabolic τ ⊓ parabolic (OrderDual.toDual ∘ τ)

lemma mem_levi {g : GL (Fin k) W} :
    g ∈ levi W τ ↔ ∀ i j : Fin k, τ i ≠ τ j → g i j = 0 := by
  constructor
  · rintro ⟨h1, h2⟩ i j h
    rcases h.lt_or_gt with h | h
    · exact h2 (show OrderDual.toDual (τ j) < OrderDual.toDual (τ i) from h)
    · exact h1 h
  · intro h
    exact ⟨fun i j hij ↦ h i j hij.ne', fun i j hij ↦
      h i j (show τ i < τ j from hij).ne⟩

/-- Matrices whose entries with `τ i < τ j` lie in the maximal ideal. -/
def parahoric : Subgroup (GL (Fin k) W) :=
  (parabolic (OrderDual.toDual ∘ τ)).comap (GeneralLinearGroup.map (residue W))

lemma mem_parahoric {g : GL (Fin k) W} :
    g ∈ parahoric W τ ↔ ∀ i j : Fin k, τ i < τ j → g i j ∈ maximalIdeal W := by
  constructor
  · intro h i j hij
    exact (residue_eq_zero_iff _).1
      (h (show OrderDual.toDual (τ j) < OrderDual.toDual (τ i) from hij))
  · exact fun h i j hij ↦ (residue_eq_zero_iff _).2 (h i j hij)

end New

end
