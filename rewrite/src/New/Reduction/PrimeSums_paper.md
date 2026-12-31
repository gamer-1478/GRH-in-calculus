# New/Reduction/PrimeSums.lean

## Original goal
Define the main amount, expected prime sum and total remainder of admissible data, express the total remainder through the remainders $R_q$ of weighted prime sums (`totalRemainder_eq`), and bound the finite prime sums, jet sizes, direction amount and main amount.

## What the rewrite does
* A prime sum $\sum_{n}\Lambda_K(n)(y/n-\kappa)_+$ is an **area**: $(u-\kappa)_+=\int_\kappa^{\max(\kappa,u)}1$ (`posPart_eq_intervalIntegral`), and $\sum_{n\le A}\Lambda_K(n)(y/n-\kappa)_+=\int_\kappa^y\psi_K(y/t)\,dt$ with the counting step function $\psi_K(u)=\sum_{n\le u}\Lambda_K(n)$ (`psiK`, `sum_lambdaK_posPart_eq_integral`; sorry for the finite-sum/integral swap and the indicator identity).
* Residue classes mod $q$ are the test $(n:\mathbb Z/q)=1$ (`lambdaKResidueClass_eq_ite`); $R_q(z)$ is rewritten as the area over the class (`sum_lambdaKResidueClass_mul_posPart`).
* Places are $(\mathbb Z/q_1)^\times$; counting by class mod $q_0$ is a fibre count of the reduction map: `card_aPlaces`, `f_eq_card_aPlaces_mul`, and the bijection argument `card_filter_mem_bPlaces` (translation by $-n$). The sum over $\Phi_a$ of prime sums (`sum_aPlaces_primeSum`) and `totalRemainder_eq` follow.
* Size bounds use Mertens' $\sum\Lambda(n)/n\le2\log N$ and $\log y!\le y\log y$.

| original | rewrite |
|---|---|
| positive part as `max` | area under 1 / indicator integral |
| prime sum as finite sum | area under a counting step function |
| places counted abstractly | fibres of $(\mathbb Z/q_1)^\times\to(\mathbb Z/q_0)^\times$ |

* **Interface repair (C004).** Positive parts are `max (·) 0`, as in `Data.primeSum` (`posPart_eq_max` converts the `⁺` of `Zeros/PrimeError`); the places are `D.Φ = (ZMod q₁)ˣ` and the counting lemmas are `P.card_placeClass_eq_one_eq_towerDeg`, `P.numInfPlaces_E`; `cast_weight` is restated from `weight_eq_ite`. The size-comparison class `HasLogBound` is replaced by explicit exponent vectors (`Data/Magnitudes`: `UpperBy`, `LowerBy`, `le_of_bounds`): `x_pow_four_mul_f_mul_a_le` (`x⁴ f a ≤ m k b ⌈places⌉`, exponent `16u₁+u₃+⅕u₄+c < 16.5u₁+u₃-2`), `error_terms_le` (`x⁹⁹+4f a log³b+2b ≤ f a log⁴b`), `ceil_mul_x₁_add_log_N_le` (`⌈x₁⌉x₁+log N ≤ b`), each a linear inequality on the cone of scales, plus elementary facts (`logB_big`, `a_pos`, `two_lt_b`, `x₁_le_N`, `four_div_b_sq_le_half`, `log_one_add_two_mul_b_sq_le`) used by the other four `Reduction` files.

Open: 2 sorries (`posPart_div_eq_integral_indicator`, `sum_lambdaK_posPart_eq_integral`) plus the sorries inherited from `Data/Magnitudes` (the `sandwich_*` lemmas used by the exponent comparisons).

## Sources
Davenport, *Multiplicative Number Theory*, Ch. 4; Montgomery–Vaughan §2.2 (Mertens, Abel summation); Wikipedia, Cauchy–Binet / Gram determinant (for later chunks).
