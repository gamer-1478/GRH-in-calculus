import Lib.General.NumberTheory.GaussValuation

/-!
# Coefficient rings inside the ring of all integral elements

Model: a coefficient ring is a sub-disc of the unit disc `ℤ̄_ℓ` of `ℚ̄_ℓ`, so divisibility in
either is comparison of absolute values. Divisibility of geometric sums is read digit by digit.
-/

noncomputable section

namespace New

open Finset IsDiscreteValuationRing

open scoped NNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

/-- The inclusion of a coefficient ring into the unit disc `ℤ̄_ℓ`. -/
def CoeffRing.toIntQpBar (O : CoeffRing ℓ) : O.val →+* intQpBar ℓ :=
  (Subalgebra.val O.val).toRingHom.codRestrict (intQpBar ℓ)
    fun x : O.val ↦ CoeffRing.norm_le_one x

@[simp] lemma CoeffRing.coe_toIntQpBar {O : CoeffRing ℓ} (x : O.val) :
    (O.toIntQpBar x).val = x.val := rfl

lemma CoeffRing.toIntQpBar_comp_inclusion {O O' : CoeffRing ℓ} (hO : O ≤ O') :
    O'.toIntQpBar.comp (Subalgebra.inclusion hO).toRingHom = O.toIntQpBar := rfl

lemma CoeffRing.dvd_iff_ellVal_le {O : CoeffRing ℓ} {x y : O.val} :
    x ∣ y ↔ ellVal x.val ≤ ellVal y.val := by
  rw [dvd_iff_norm_le]
  refine ⟨ellVal_le_ellVal, fun h ↦ ?_⟩
  have h' : ellVal x.val ≤ ((0 : NNReal) : ENNReal) + ellVal y.val := by simpa using h
  simpa using (ellVal_le_add_iff (norm_le_one y)).1 h'

lemma CoeffRing.dvd_of_toIntQpBar_dvd (O : CoeffRing ℓ) (z z' : O.val)
    (h_dvd : O.toIntQpBar z ∣ O.toIntQpBar z') : z ∣ z' :=
  dvd_iff_ellVal_le.2 (Selmer.dvd_iff_ellVal_le.1 h_dvd)

/-- The length of `P(x)` over the larger ring is the valuation of its image in `ℤ̄_ℓ`. -/
lemma CoeffRing.normLength_addVal_eval₂ {O O' : CoeffRing ℓ} (hO : O ≤ O') {σ : Type}
    (P : MvPolynomial σ O.val) (x : σ → O'.val) :
    O'.normLength (addVal O'.val (P.eval₂ (Subalgebra.inclusion hO).toRingHom x)) =
      ellVal (MvPolynomial.eval (fun j : σ ↦ O'.toIntQpBar (x j)) (P.map O.toIntQpBar)).val := by
  have h : O'.toIntQpBar (P.eval₂ (Subalgebra.inclusion hO).toRingHom x)
      = MvPolynomial.eval (fun j : σ ↦ O'.toIntQpBar (x j)) (P.map O.toIntQpBar) := by
    rw [MvPolynomial.eval₂_comp_left, toIntQpBar_comp_inclusion, MvPolynomial.eval_map,
      Function.comp_def]
  rw [normLength_addVal, ← h, coe_toIntQpBar]

lemma CoeffRing.eventually_exists_toIntQpBar_eq {σ : Type} [Finite σ] (x : σ → intQpBar ℓ) :
    ∀ᶠ O : CoeffRing ℓ in Filter.atTop,
      ∃ x' : σ → O.val, ∀ j : σ, O.toIntQpBar (x' j) = x j := by
  have h_mem : ∀ᶠ O : CoeffRing ℓ in Filter.atTop, ∀ j : σ, (x j).val ∈ O.val :=
    Filter.eventually_all.2 fun j ↦ eventually_mem (Selmer.norm_coe_le_one (x j))
  filter_upwards [h_mem] with O hO
  exact ⟨fun j ↦ ⟨(x j).val, hO j⟩, fun j ↦ Subtype.ext rfl⟩

namespace Selmer

/-- If `v(α - 1) ≥ r` and `M ≤ N r`, then `ℓ ^ M` divides `∑_{i < ℓ ^ N} α ^ i`: choose `π` of
valuation `r`; then `π ^ N` divides the sum and `ℓ ^ M` divides `π ^ N`. -/
lemma pow_dvd_geom_sum {O : Type*} [CommRing O] (f : O →+* intQpBar ℓ)
    (hf : ∀ z z' : O, f z ∣ f z' → z ∣ z') {r : ℚ≥0} {M N : ℕ} (hr : r ≤ 1)
    (hMN : (M : ℚ≥0) ≤ N * r) {α : O} (hα : (r : ℝ≥0) ≤ ellVal (f (α - 1)).val) :
    (ℓ ^ M : O) ∣ ∑ i ∈ range (ℓ ^ N), α ^ i := by
  apply hf
  rw [map_sub, map_one] at hα
  obtain ⟨π, hπ⟩ := exists_ellVal_eq (ℓ := ℓ) r
  have h_cast : ((ℓ : intQpBar ℓ)).val = (ℓ : PadicAlgCl ℓ) := by simp
  have h1 : π ∣ f α - 1 := dvd_iff_ellVal_le.2 (hπ ▸ hα)
  have h2 : π ∣ (ℓ : intQpBar ℓ) := by
    refine dvd_iff_ellVal_le.2 ?_
    rw [hπ, h_cast, ellVal_ell]
    exact_mod_cast hr
  have h3 : (ℓ : intQpBar ℓ) ^ M ∣ π ^ N := by
    refine dvd_iff_ellVal_le.2 ?_
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, ellVal_pow, ellVal_pow, h_cast,
      ellVal_ell, mul_one, hπ]
    exact_mod_cast hMN
  rw [map_pow, map_natCast, map_sum]
  simp only [map_pow]
  exact h3.trans (pow_dvd_geom_sum_of_dvd h1 h2 N)

end Selmer

end New

end
