# New/Reduction/OneSidedBound.lean

## Original goal
From the main inequality at a cut-off $x$ and the prime number theorem at a much larger cut-off $x_1$, deduce the one-sided bound $R_{q_0}(y)\le y^{-1/2+\varepsilon}$, and then, via the one-sided criterion, `grh`: no Dirichlet $L$-function vanishes in $\operatorname{Re}s>1/2$.

## What the rewrite does
Everything is a real-variable estimate:
1. `Data.primeRemainder_le`: divide the total-remainder identity by $m\,a\,\#\Phi_b$; the ratio $\#\Phi_a/\#\Phi_b\le\log b$ is a counting inequality; the sign handling is an explicit product inequality.
2. `eventually_abs_primeRemainder_exp_le`: PNT $|R(y)|\le(\log y)^{-B}$ at $y=e^l$ with $l\ge x^{\varepsilon/12}$ is converted to $x^{-2}$ by exponent arithmetic ($B\ge24/\varepsilon$).
3. `eventually_primeRemainder_natCast_le`: three terms compared with $x^{-1/2+6\varepsilon}$ by monotonicity of $x\mapsto x^s$ (`rpow_comparison`).
4. Real $y$ from integer $\lfloor y\rfloor$: `remainder_floor_step` writes $R(y)-R(\lfloor y\rfloor)=\int_{\lfloor y\rfloor}^y E(t)t^{-2}dt$ with $|E(t)/t^2|\le13/\lfloor y\rfloor$ (FTC, `abs_integral_le_of_bound`), so it is $\le26/y$; `natFloor_rpow_le_two_mul_rpow` uses $y/2\le\lfloor y\rfloor$; constants are absorbed by growth-rate comparison (`eventually_const_le_rpow`).
5. `grh`: Landau's argument — the one-sided bound makes the Laplace transform $\int R(e^u)e^{(1-s)u}du$ analytic to $\operatorname{Re}s=\beta$ (`Zeros/Criterion`), giving non-vanishing for characters mod $18480q$, then Euler factors for the induced character.
6. `dvd_two_mul_succ_and_not_dvd_succ` is now `%`-arithmetic: $d+1=2hk+h$.

| original | rewrite |
|---|---|
| inequalities by `gcongr` chains | named steps: FTC floor step, power comparison, growth comparison |
| congruence via `ZMod` casts | division-with-remainder identity $d+1=2hk+h$ |

**Interface repair (C004).** The positivity of `m`, `log b`, `#Φ_a`, `a` comes from `Data.m_pos`, `logB_pos`, `card_aPlaces_pos`, `a_pos` (`PrimeSums`) instead of `HasLogBound.pos`; `eventually_exists_data` now returns seven facts (`natX = x`, `natX₁`, least `natB`, least `m`, least `r`, `x^{ε/6}-1 ≤ log x₁`, `log b ∈ [x^ε, x^ε+1]`), so `eventually_exists_data_scales` destructures seven and reads `log b ≤ 2 x^ε` from `hb.2`.

No sorries. Depends on `Data.*` fields (C004) and `star_inequality`, PNT (C005) by their original names.

## Sources
Landau (1905); Davenport, *Multiplicative Number Theory* Ch. 15; Montgomery–Vaughan Cor. 11.19; arXiv 1910.09969 (Landau's theorem for Dirichlet integrals).
