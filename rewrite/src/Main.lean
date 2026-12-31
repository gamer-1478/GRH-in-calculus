import New.Main

/-!
# The Riemann Hypothesis and GRH (assembly)

`New.grh` (no zero of any `L(·, χ)` in `Re s > 1/2`, from the one-sided prime-sum bound and
Landau's argument on the Laplace transform of the remainder) combines with the theta-function
reflection `s ↦ 1 - s` of `New.Main` to put all zeros in the strip on `Re s = 1/2`.
Model: the half-plane statement is the hypothesis `H`; every other form is `H` plus the two
real-variable bounds `Re s ≤ 1/2`, `1 - Re s ≤ 1/2`.
-/

namespace New

/-- The half-plane form `DirichletLNonvanishingRightOfHalf` (Theorem `New.grh`). -/
theorem halfPlane : DirichletLNonvanishingRightOfHalf := New.grh

/-- Primitive characters: restriction of the all-characters statement. -/
theorem primitive_of_all (H : DirichletLZerosOnLine) : PrimitiveDirichletLZerosOnLine :=
  fun N _ χ _ ↦ H N χ

end New

/-- **The Riemann Hypothesis**, as stated in Mathlib. -/
theorem riemannHypothesis : RiemannHypothesis := New.zeta_zeros_on_line New.halfPlane

/-- Every zero of ζ other than the trivial zeros −2, −4, … (and the point 1) has real part 1/2. -/
theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine := riemannHypothesis

/-- **GRH, half-plane form.** -/
theorem LFunction_ne_zero_of_half_lt_re : DirichletLNonvanishingRightOfHalf := New.halfPlane

/-- **The Generalized Riemann Hypothesis.** -/
theorem LFunction_eq_zero_re : DirichletLZerosOnLine := New.zeros_on_line New.halfPlane

/-- GRH for primitive Dirichlet characters. -/
theorem LFunction_eq_zero_re_of_isPrimitive : PrimitiveDirichletLZerosOnLine :=
  New.primitive_of_all LFunction_eq_zero_re
