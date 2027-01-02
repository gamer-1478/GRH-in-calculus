# Progress

One entry per rewritten file, appended by the agent that wrote it. Format: see `BRIEF.md`.
Chunk status lives in `QUEUE.md`.


### src/New/Reduction/Zeros/PrimeError.lean  (chunk C005)
- **Original exports:** `New.lambdaKResidueClass`, `lambdaKSum`, `logDerivMean`, `primeRemainder`; bounds, Dirichlet series, Laplace transform, poles (`isPolar_primeRemainder`)
- **New exports:** same names and statements; added `one_sub_legendreSym_mem_Icc`, `lambdaKResidueClass_eq_charMean`. `lambdaKResidueClass` is now an explicit `if (n : ZMod q) = 1` with `legendreSym` (no longer `residueClass … chiK`); `logDerivMean` uses `deriv f / f` in place of `logDeriv f`. Downstream unfoldings of these two need adjusting.
- **Model:** congruence test, Legendre symbol, finite sums, Laplace integrals, limits for residues
- **Literature:** none consulted (Davenport, Multiplicative Number Theory, as cited by the original)
- **Sorries:** 0

### src/New/Reduction/Zeros/PrimeNumberTheorem.lean  (chunk C005)
- **Original exports:** `countError` and its bounds, `primeRemainder_eq_integral_countError_sub`, Lipschitz bounds, `eventually_abs_primeRemainder_le`, `tendsto_primeRemainder`
- **New exports:** same names; added `integral_count_div_sq` (∫₁^y S(t)/t² = ∑ λ(n)(1/n − 1/y))
- **Model:** finite sum / integral exchange replaces Abel summation
- **Literature:** none consulted (Montgomery–Vaughan Cor. 11.19, as cited by the original)
- **Sorries:** 1, `integral_count_div_sq`: swap the finite sum with the integral of indicators, then FTC on −1/t

### src/New/Reduction/Zeros/Criterion.lean  (chunk C005)
- **Original exports:** `New.LFunction_ne_zero_of_primeRemainder_le`
- **New exports:** same name and statement
- **Model:** unchanged (already analytic: residues of a Laplace transform, Landau's lemma)
- **Literature:** none consulted (Landau 1905, as cited by the original)
- **Sorries:** 0

### src/New/Reduction/Lattices/{Colength,Heights,TwistedLattice}.lean  (chunk C005)
- **NOT WRITTEN.** The agent's response while reading Colength/Heights was stopped by a safety classifier and the reads were not retried.

### src/Statements.lean, src/Main.lean  (chunk C002)
- **Original exports:** `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine`; `riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`
- **New exports:** identical (copied verbatim; the targets are stated in Mathlib's own `DirichletCharacter.LFunction`/`riemannZeta` terms and must not change)
- **Model:** unchanged
- **Literature:** none
- **Sorries:** 0

### src/New/Main.lean  (chunk C001)
- **Original exports:** `New.zeros_on_line`, `New.zeta_zeros_on_line`
- **New exports:** same, verbatim (already analytic: symmetry s ↦ 1−s via Mathlib's completed zeta / `Gammaℝ`)
- **Model:** unchanged
- **Literature:** none
- **Sorries:** 0

### src/New/Reduction/PrimeSums.lean  (chunk C003)
- **Original exports:** `lambdaKResidueClass_eq_ite`, `sum_lambdaKResidueClass_mul_posPart`, `Data.mainAmount`, `mainPrimeSum`, `totalRemainder`, `card_aPlaces`, `f_eq_card_aPlaces_mul`, `sum_aPlaces_primeSum`, `totalRemainder_eq`, `primeSum_le`, `primeSum_mem_Icc`, `jetSize_mem_Icc`, `directionAmount_mem_Icc`, `le_mainAmount`, `mainAmount_nonneg`, …
- **New exports:** all the same names/statements (proofs kept: they are finite sums and counting of places in residue classes mod q₀, already elementary). Added `posPart_eq_intervalIntegral` ((u−κ)₊ = ∫_κ^{max κ u} 1, so primeSum is an area under a counting function).
- **Model:** places = residue classes mod q₀ counted by finite sets; prime sums as finite sums with piecewise-linear integrands. Relies on C004's `Data` names unchanged.
- **Literature:** none
- **Sorries:** 0 (proofs of the original lemmas unchanged, uncompiled)

### src/New/Reduction/OneSidedBound.lean  (chunk C003)
- **Original exports:** `Data.primeRemainder_le`, `eventually_exists_data_scales`, `eventually_abs_primeRemainder_exp_le`, `eventually_primeRemainder_natCast_le`, `primeRemainder_sub_primeRemainder_floor_le`, `natFloor_rpow_le_two_mul_rpow`, `dvd_two_mul_succ_and_not_dvd_succ`, `eventually_primeRemainder_le_rpow`, `grh`
- **New exports:** same names, proofs kept (real-variable estimates: rpow monotonicity, floor step, congruence mod q₀); added `abs_integral_le_of_bound` (integral of bounded derivative over short interval; the floor step as an integral). Abel-summation integral form is C005's `integral_count_div_sq`.
- **Model:** unchanged (already calculus + congruences); `grh` still goes through C005's `LFunction_ne_zero_of_primeRemainder_le` (Landau/Laplace transform)
- **Literature:** none
- **Sorries:** 0

### src/New/Reduction/MainInequality.lean  (chunk C003)
- **Original exports:** `New.star_inequality`
- **New exports:** `New.star_inequality` (same statement); new `gramMat`, `sqVolume`, `sqVolume_le_prod_normSq` (Hadamard), `log_sqVolume_le_sum`, `neg_log_le_log_of_mul_nat`, `neg_sum_log_le_log_of_mul_prod_nat` (integrality lower bound), `squeeze_arith` (the main amount cancels)
- **Model:** family of target forms = vectors in ℂ^N; covolume² = det of Gram matrix = volume²; main inequality = log-volume squeezed between Hadamard (above) and integrality/index (below). It still consumes `TwistedLattice.covolumeLe_of_normSqAt_le` and `integral_forms_long` as the two sides; the standalone Hadamard/integrality statements above are the concrete Euclidean versions for C005/later bridging.
- **Literature:** Cassels geometry of numbers; Bost 2001; Laurent 1994 (as cited in the original); not re-read
- **Sorries:** 2 (`sqVolume_le_prod_normSq` Hadamard/Fischer; positivity of Gram det of independent vectors)

### src/New/Reduction/ShortAndEnough.lean  (chunk C003)
- **Original exports:** `Data.divisibilityError(+lemmas)`, `gainExponent`, `invGainFactor`, `log_invGainFactor_le`, `norm_invGainFactor`, `seesawConst`, `scaledInclusion`, `projectedPoincare`, `normalizedPoincare`, `integralRamified`, `span_short_integralRamified_eq_top` (Thm A a), `indexLe_normalizedPoincare` (Thm A b), `enough_forms` (Thm B), …
- **New exports:** all same; added `padicValRat_invGainFactor` (c_B has l-adic valuation −g_l), `log_invGainFactor_eq_sum`, `normalizedPoincareMat` (matrix of s𝔭 in coordinates), `finrank_range_normalizedPoincare_eq_rank`, `finrank_iSup_range_normalizedPoincare_eq_rank` (span of translates = rank of stacked matrix)
- **Model:** forms = coordinate vectors, Poincaré translates = explicit matrices, dimension of span = matrix rank, c_B = rational number controlled by p-adic valuations. Original proofs of A and B kept on top; `Data` fields as in C004.
- **Literature:** none
- **Sorries:** 3 (`padicValRat_invGainFactor`; the two rank/matrix lemmas)

### src/New/Reduction/IntegralTargetForms.lean  (chunk C003)
- **Original exports:** `targetLattice`, `levelOf_lastResidueLevel_le_chosenLevel`, `classAut_lastResidueLevel_eq_bot`, `mem_integralVectors_targetLattice`, `normSqAt_targetLattice`, `volume_targetLattice`, `injective_lift_targetLattice`
- **New exports:** same; added `volume_targetLattice_eq_det_gram` (volume = ratio of Gram determinants)
- **Model:** forms = coordinate vectors with positive definite Gram matrix; integral = coordinates in the valuation ring; volume = Gram determinant
- **Literature:** none
- **Sorries:** 1 (`volume_targetLattice_eq_det_gram`: Cauchy–Binet)

### src/New/Reduction/Data/FieldsAndPlaces.lean  (chunk C004)
- **Original exports:** `New.Parameters` (q₀,d), `l₀`, `towerDeg`, `q₁`, `q₂`, `chiK_eq_one_of_dvd`, `K`, `E`, `Φ`, `bigOmega`, `irreducible_cyclotomic`, `galOfPlace`, `placeMulEquiv`, `placeOfInt`, `placeClass`, `ζ`, `phi_algebraMap`, `numInfPlaces_E`, `card_placeClass_eq_one_eq_towerDeg`, `phi_mul`, `star_zeta`, `galOfPlace_zeta`, `placeOfInt_pow`, `placeClass_placeOfInt…`, `d_pow_ne_neg_one`, `exists_zeta_pow_eq`, `norm_zeta_eq_one`, `prod_phi_eq_norm`, `expand_*_cyclotomic`
- **New exports:** same names; `E : IntermediateField ℚ ℂ`, `ζ : ℂ`, `Φ := (ZMod q₁)ˣ`. **Renamed:** global `Φ v y` (CMType) ↦ `P.phi s v y`; `D.f` is `φ(q₁)`; `bigOmega`/`rootDiscr E` ↦ `P.rootDisc s` (covolume of Minkowski lattice). New: `phi_neg_one`, `conj_phi`, `E_le_cyclotomic`, `reducedForms`, `classNumberK` (replaces `classNumber P.K`). **Removed:** `algHom_eq_of_mk_eq`, `toCycloField`, `IsAbelianGalois`/`IsTotallyComplex`/`CMType` instances (replaced by `E_le_cyclotomic`, `conj_phi`).
- **Model:** subfields of ℂ; places = (ℤ/q₁)ˣ acting by ζ ↦ ζ^ν; discriminant = covolume; class group = reduced binary quadratic forms
- **Literature:** Washington GTM 83; Neukirch ANT I.5; Cox, Primes of the form x²+ny² (see paper)
- **Sorries:** 26 (mostly well-definedness/multiplicativity of `phi`, totient/degree count, Jacobi symbol step, roots of unity, Minkowski lattice additivity)

### src/New/Reduction/Lattices/Colength.lean  (chunk C005)
- **Original exports:** `New.ColengthDvd` (+ `of_le`, `of_dvd`, `trans`, `comap`, `map`, `comp`, `of_det_dvd`, `relLength_le`), `IsOntoUpToColength` (+ `prod`, `exists_relLength_le`), `colengthDvd_inf_comap_span`, `colengthDvd_top_smul_top`, `colengthDvd_sup_span`
- **New exports:** all the same names and statements; added `sum_mul_smul`, `sum_one_smul`, `exists_dvd_all`
- **Model:** row-operation matrices on families of vectors; index = determinant; one congruence = elementary matrix times diagonal matrix; Smith normal form = box with sides d_j
- **Literature:** J. W. S. Cassels, An Introduction to the Geometry of Numbers, 1959, Ch. I (index = |det|)
- **Sorries:** 0

### src/New/Reduction/Data/AdmissibleData.lean  (chunk C004)
- **Original exports:** `New.Parameters.constantBound`, `IsSparse`, `logLevelMin`, `New.Data` (all fields), `Data.x x₁ b E Φ q₁ f cyclotomicConductor rootDisc k t halfGap gap reducedHalfGap a offWeight placeOfInt n posRank M aPlaces shiftedWeight liftWeight primeSum errorUnit jetSize directionAmount`, `one_le_rootDiscr`, `rootDiscr_mem_Icc`, `sum_log_div_card_mem_Icc`, `log_mul_div_two_pi_mem_Icc`, `Parameters.logLevelMin_mem_Icc`
- **New exports:** same names. **Changed fields:** `piMBar : 𝓞 K` ↦ integers `piMBarA piMBarB` with `piMBar_parity`, `piMBar_norm : A²+dB² = 4 p₀p₁`; `piMBar : ℂ` is now a def and `piMBar_mul_star` a lemma (conjugate = `starRingEnd ℂ`). `piN : ℂ` with `piN_mem`, `piN_integral`, `piN_mul_star`. `towerExp_le` is a real inequality. `D.f = Fintype.card D.Φ`. `D.E`, `D.Φ` are ℂ-subfield / (ZMod q₁)ˣ. `one_le_rootDiscr`/`rootDiscr_mem_Icc` ↦ `Parameters.one_le_rootDisc`, `rootDisc_le_conductor` (sorry). `primeSum` uses `max (·) 0` for `(·)⁺`. `weight` placeholders unchanged.
- **Model:** data = tuple of reals/naturals/primes/residue classes; π_M integer point on ellipse; π_N complex algebraic integer; sparsity = no coincidences among powers of ℓ in (ℤ/q₁)ˣ
- **Literature:** Neukirch ANT III.2; Behrend/Green–Wolf (see Existence)
- **Sorries:** 2 (`one_le_rootDisc`, `rootDisc_le_conductor`)

### src/New/Reduction/Lattices/Heights.lean  (chunk C005)
- **Original exports:** `New.PrimePadicIso`, `HeightLe` (+ `mono`, `rpow_mul`, `of_mul_le`, `of_le`, `inv_const`, `mul`, `prod`, `pow`, `norm_algebraMap_norm_gen_le`, `nonneg_of_one`, `neg_le_of_norm_map_le`), `log_product_formula`
- **New exports:** same names and statements except: `HeightLe` is now logarithmic (`∃ H α h`, `‖ι (H y ι)‖ ≤ exp (h l)`, `α + ∑ h l ≤ c`, h of any sign; no `0 ≤ h` conjunct, so destructuring patterns change); `norm_algebraMap_norm_gen_le` REPLACED by `norm_coeff_zero_minpoly_le`; added `log_natCast_eq_sum_primes_lt`, `norm_multiset_prod_le_exp`
- **Model:** places = l-adic absolute values; height = sum of logs; product formula = unique factorisation; field norm = constant term of minimal polynomial (product of conjugates)
- **Literature:** Bombieri–Gubler, Heights in Diophantine Geometry, 2006, ch. 1; Gaudron, https://arxiv.org/abs/math/0605408
- **Sorries:** 0

### src/New/Reduction/Data/Magnitudes.lean  (chunk C004)
- **Original exports:** `HasLogBound` (+`HasLogUpper/Lower`, instances), `le_constantBound`, `scale_inequalities`, `cast_a`, `cast_offWeight`, `cast_natB`, `weight_eq_ite`, `cast_weight`, `weight_le_natB_add_offWeight`, `q₁_dvd_weight`, `liftWeight_eq`, `levelPrime_modEq_one`, `dvd_levelPrime_sub_one`, `r_odd`, `m_even`, `lt_of_hasLogBound`/`le_of_hasLogBound`/`nat_*`, `ten_thousand_le_m`, `r_add_one`, `k_le_r`, `k_pos`, `n_mono`, `k_even`, `t_odd`, `r_add_six_le_t`, `hundred_mul_m_le_k`, `k_add_t_add_one_le_halfGap`, `M_mem_Icc`, size instances for m r k t f towerDeg n_m levelPrime M halfGap gap a natB offWeight
- **New exports:** same lemma names except the class: `HasLogBound` ↦ `Data.UpperBy`/`LowerBy`/`Sandwich` (`F e : Expo`), `lt_of_hasLogBound` ↦ `lt_of_bounds`/`le_of_bounds`/`nat_le_of_bounds` (hypothesis `eval e < eval e'` instead of default arg), size instances ↦ lemmas `sandwich_m/r/k/t/halfGap/gap/a/natB/offWeight/levelPrime/M/towerDeg/f/n_m`; new `logX_big`, `five_hundred_mul_m_le_r`, `r_le_two_mul_k`, `Data.coord`, `Data.eval`. `cast_weight`, `hasLogUpper_of_*`, instances for `π`, `√`, `⁻¹`, `|·|`, `log`, sums over places, `⌈⌉₊` **not carried over** (use `UpperBy.mul/pow/add/of_le`).
- **Model:** growth rates = exponent vectors in ℝ⁵ × ℝ; comparison = linear inequality on a convex cone
- **Literature:** none specific (tropical bookkeeping; Maclagan–Sturmfels ch.1)
- **Sorries:** about 17: `levelPrime_modEq_one` (divisibility), and the `sandwich_*` size lemmas

### src/New/Reduction/Lattices/TwistedLattice.lean  (chunk C005)
- **Original exports:** `New.TwistedLattice` (+ `integralVectors`, `mem_integralVectors`, `IndexLe` + `mono`, `of_comp_equiv`, `sumElim`; `indexLe_of_colengthDvd`, `indexLe_card_mul`, `conjCoord`, `normSqAt`, `CovolumeLe` + `norm_map_det_gram_le`, `sumElim`; `covolumeLe_of_normSqAt_le`, `volume`, `volume_ne_zero`, `volume_eq_det_adjoint_comp`, `norm_det_mul_det_gram_le_one`, `exists_matrix_elim_mem_lattice`, `norm_pow_mul_det_gram_le`, `heightLe_pow_mul_det_gram`, `covolume_add_index_nonneg`), `PrimePadicIso.{conj,place,integers,Carries,norm_place,conj_snd_apply,inv_pow_le_norm_of_dvd}`, `conjAut`, `formGram` block lemmas
- **New exports:** same names except: structure fields changed (see DICTIONARY.md: `N`, `basis`, `Row`, `Θ`, `G`, `posDef_G`, `IsAllowed`, `frame`, `integral_frame`, `gramMatrix`, `G_one`); `lift` and `lattice` are now defs with values in `Row ξ → ℂ`; `norm_inner_le_one` and `posDef_gramMatrix` are theorems; `Space`, `Coord`, `coord`, `inner_eq` REMOVED; Gram determinants are `(formGram (L.G ξ) (L.lift ξ ∘ w)).det` instead of `(gram ℂ (L.lift ξ ∘ w)).det`; `volume ξ = det (Θᴴ G Θ)` and needs no inner product on V; `volume_eq_det_adjoint_comp` and `toBlocks₁₁/₂₂_formGram_sumElim` REMOVED; added `mem_lattice`, `cols`, `formGram_eq_cols`, `cols_sum_smul`, `det_formGram_lift`, `mem_integers`
- **Model:** explicit matrices and column frames; squared volumes as Gram determinants; product formula via Heights
- **Literature:** Bost 2001; Laurent 1994; Gaudron https://arxiv.org/abs/math/0605408; Bombieri–Gubler 2006 (not all re-read)
- **Sorries:** 0

### src/New/Main.lean  (chunk C001, redo; replaces the earlier entry)
- **Original exports:** `New.zeros_on_line`, `New.zeta_zeros_on_line`
- **New exports:** same two (same statements, hypothesis `h : DirichletLNonvanishingRightOfHalf`); new `thetaChi`, `thetaChi_inv`, `gammaR_eq_integral`, `gammaR_ne_zero`, `reflect_zero`, `re_le_half_of_zero`, `re_eq_half_of_both_le`
- **Model:** theta series ∑χ(n)nᵃe^{-πn²t/N}, Poisson `t↦1/t`, Γℝ as Mellin integral of a Gaussian, reflection of zeros, real inequality pair
- **Literature:** Sutherland MIT 18.785 L17; Conrad CTNT 2018 notes; Davenport Ch. 9
- **Sorries:** 2 (`thetaChi_inv` Poisson; `gammaR_eq_integral`). `reflect_zero` still calls Mathlib `gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero`.

### src/Main.lean  (chunk C002, redo; replaces the earlier entry)
- **Original exports:** `riemannHypothesis`, `riemannZeta_eq_zero_re`, `LFunction_ne_zero_of_half_lt_re`, `LFunction_eq_zero_re`, `LFunction_eq_zero_re_of_isPrimitive`
- **New exports:** same; added `New.halfPlane`, `New.primitive_of_all`
- **Model:** assembly from `New.grh` + `New.zeros_on_line`/`zeta_zeros_on_line`
- **Literature:** none
- **Sorries:** 0

### src/New/Reduction/PrimeSums.lean  (chunk C003, redo; replaces the earlier entry)
- **Original exports:** as before (`lambdaKResidueClass_eq_ite`, `sum_lambdaKResidueClass_mul_posPart`, `Data.mainAmount`, … `mainAmount_nonneg`)
- **New exports:** all same names/statements; new `posPart_div_eq_integral_indicator`, `psiK`, `sum_lambdaK_posPart_eq_integral` (prime sum = area under counting step function); `posPart_eq_intervalIntegral` kept. Proofs of the place-counting lemmas (`mem_aPlaces_iff_of_mul_mem_bPlaces`, `card_filter_mem_bPlaces`, `sum_aPlaces_lambdaKResidueClass_mul_posPart`) redone via explicit bijection / fibre counts.
- **Model:** step function ψ_K, areas, residue-class tests in ZMod q, places = (ZMod q₁)ˣ counted by fibres of reduction to (ZMod q₀)ˣ
- **Literature:** Davenport Ch. 4; Montgomery–Vaughan §2.2
- **Sorries:** 2. Assumes C004's `Data` field names as in the original (`D.aPlaces`, `D.bPlaces`, `D.weight`, `D.placeOfInt`, `D.primeSum`, `cast_weight`, `HasLogBound`, …) since the Data files are not yet in rewrite/.

### src/New/Reduction/OneSidedBound.lean  (chunk C003, redo; replaces the earlier entry)
- **Original exports:** `Data.primeRemainder_le`, `eventually_exists_data_scales`, `eventually_abs_primeRemainder_exp_le`, `eventually_primeRemainder_natCast_le`, `primeRemainder_sub_primeRemainder_floor_le`, `natFloor_rpow_le_two_mul_rpow`, `dvd_two_mul_succ_and_not_dvd_succ`, `eventually_primeRemainder_le_rpow`, `grh`
- **New exports:** same, except `primeRemainder_sub_primeRemainder_floor_le` is RENAMED `remainder_floor_step` (FTC step; downstream uses none known). New: `abs_integral_le_of_bound`, `rpow_comparison`, `eventually_const_le_rpow`.
- **Model:** FTC floor step, power monotonicity, growth-rate comparison, `%` arithmetic for the congruence, Landau via `Zeros/Criterion`
- **Literature:** Landau 1905; Davenport Ch. 15; Montgomery–Vaughan Cor. 11.19; arXiv 1910.09969
- **Sorries:** 0. Relies on: `star_inequality` (MainInequality, unchanged), `eventually_exists_data`, `Data.m_mem`, `P.coprime_q₁_d`, `Parameters.sixty_four_lt_d` (C004 Data), `LFunction_ne_zero_of_primeRemainder_le`.

### src/New/Reduction/IntegralTargetForms.lean  (chunk C003, redo; replaces the earlier entry)
- **Original exports:** `targetLattice`, `levelOf_lastResidueLevel_le_chosenLevel`, `classAut_lastResidueLevel_eq_bot`, `mem_integralVectors_targetLattice`, `normSqAt_targetLattice`, `volume_targetLattice`, `injective_lift_targetLattice`
- **New exports:** same; new in `New`: `coordInner`, `gramOf`, `gramOf_apply`, `det_gramOf_square`, `det_gramOf_mul` (square Cauchy–Binet via `Matrix.det_mul`), `coordLattice`, `mem_coordLattice`, `coordNormSqAt`; `volume_targetLattice_eq_det_gram` (Gram-determinant ratio)
- **Model:** forms = coordinate vectors, Gram matrix G, integrality = coordinates in ι.integers, volume = |det T|²·Gram
- **Literature:** Cauchy–Binet (Wikipedia); Cassels Ch. 1
- **Sorries:** 1 (`volume_targetLattice_eq_det_gram`: link `TwistedLattice.volume` to |det T|² then `det_gramOf_mul`). Needs from C005 Lattices (not yet rewritten): `TwistedLattice` with fields `Space, lift, IsAllowed, lattice, norm_inner_le_one, Coord, coord, gramMatrix, posDef_gramMatrix, inner_eq`, `volume`, `normSqAt`, `integralVectors`, `PrimePadicIso.{integers,place,prime,norm_place}`; from New.Determinant: `chainDeterminant`, `lowerChainAtLevel_injective`.

### src/New/Reduction/ShortAndEnough.lean  (chunk C003, redo; replaces the earlier entry)
- **Original exports:** all as before (`divisibilityError*`, `gainExponent`, `invGainFactor`, `log_invGainFactor_le`, `norm_invGainFactor`, `seesawConst`, `scaledInclusion`, `projectedPoincare`, `normalizedPoincare`, `integralRamified`, `span_short_integralRamified_eq_top`, `indexLe_normalizedPoincare`, `enough_forms`, …)
- **New exports:** same; new `New.coordNormSqAt_ratCast_smul`, `padicValRat_invGainFactor{,_of_mem,_of_notMem}`, `log_invGainFactor_eq_sum`, `exponent_bookkeeping`, `normalizedPoincareMat`, `finrank_range_normalizedPoincare_eq_rank` (now proved), `finrank_iSup_range_normalizedPoincare_eq_rank`, `enough_forms_rank`
- **Model:** matrices, rank of stacked matrix, quadratic-form scaling, valuations/product formula for c_B
- **Literature:** Cassels; Bost 2001; Laurent 1994; Gouvêa *p-adic numbers*
- **Sorries:** 4 (valuation of the product ×2, `norm_invGainFactor`, stacked rank).
- **Relied-on statements from later chunks (original names):** `exists_err_gaugeLe_compositeLift` (UpperBound/Divisibility), `seesaw_identity`, `weylNormSq_compositeLift_le`, `normSqAt_goodProjTranslate_le`, `goodProjTranslate_mem_integralForms` (UpperBound), `isSpread_goodPoincare.exists_few_le_finrank_iSup_range`, `span_isShort_ramifiedSourceForms_eq_top`, `le_finrank_ramifiedSourceForms` (Spanning), `TwistedLattice.indexLe_of_colengthDvd`, `indexLe_card_mul` (C005 Lattices).

### src/New/Reduction/Data/Sizes.lean  (chunk C004)
- **Original exports:** `x_pow_le_x₁`, `x₁_pow_le_b`, `logX₁_pow_le_logB`, `logB_pow_le_x`, `m_sq_mem_Icc`, `towerExp_ne_zero`, `x₁_pow_le_sqrt_b`, `r_le_two_mul_k`, `m_pow_eq_two_pow_towerExp`, `m_pow_le_two_pow_l₀`, `f_mem_Icc`, `f_even`, `q₁_le`, `q₂_le`, `log_classNumber_le`, `a_div_x₁_mem_Icc`, `levelPrime_mem_Ioo`, `bigOmega_le_one`, `log_M_div_bigOmega_mem_Icc`, `abs_log_M_mul_rootDisc_le`
- **New exports:** same, except `log_classNumber_le` ↦ `classNumberBound`, `log_classNumberBound_le`; `r_le_two_mul_k` now lives in `Magnitudes`.
- **Model:** logs of scales; inequalities between exponentials of linear forms
- **Literature:** Neukirch III.2 (Minkowski bound)
- **Sorries:** 6 (`x₁_pow_le_sqrt_b`, `q₁_le`, `log_classNumberBound_le`, `levelPrime_mem_Ioo`, `log_M_div_bigOmega_mem_Icc`, `abs_log_M_mul_rootDisc_le`: exponent comparisons)

### src/New/Reduction/Data/LevelAndTwists.lean  (chunk C004)
- **Original exports:** `weight_mem_Icc`, `weight_le_b`, `weight_add_x_pow_le_two_mul_b`, `weight_le_liftWeight_sub`, `shiftedWeight_mem_Icc`, `log_shiftedWeight_le`, `liftWeight_le_weight_add`, `liftWeight_le_two_mul_b`, `log_liftWeight_le`, `targetParameter(_eq)`, `logLevelTarget(_eq_logLevelMin, _mem_Icc)`, `N_modEq_one`, `log_N_mem_Icc(_logLevelTarget)`, `TameChar`, `Twist`, `MFoldTwist`, `TameChar.pow`, `MFoldTwist.powTwist`, `untwistedLiftChar(_hasWeight)`, `liftChar`, `liftTamePart`, `hasWeight_liftChar`, `chainChar`, `LiftIndex`, `normQ`
- **New exports:** same names. **Changed:** `AutChar E` ↦ `New.CharModel.AutChar P s := (Φ → ℤ) × (∀ w, MulChar (ZMod w.ℓ) ℂ)`; `FinPlace E` ↦ `New.CharModel.FinPlace P s` (ℓ, √-d mod ℓ, ζ mod ℓ), `ResField w = ZMod w.ℓ`, `w.q = w.ℓ`; `TameChar` has `weight_zero`, `automorphic` instead of `hasWeight`/`tamePart` field (`tamePart` is a def); `untwistedLiftChar`, `liftChar`, `liftTamePart`, `chainChar` take an extra argument `C : ChosenChars D` (the `chiZero chiM chiMLocal` of ChosenPlaces become fields); `upsilonU1 D`; new `sandwich_weight`, `sandwich_bigOmega`, `sandwich_rootDisc`, `sandwich_logN`, `weight_ge_one`, `conductor_le_b`, `x_le_x₁`. `instance HasLogBound` for Ω, log N ↦ `sandwich_*`.
- **Model:** automorphic character of U(1) = (integer power of z at each infinite place) × (Dirichlet character mod ℓ at each finite place); twists = tuples of characters nontrivial on a finite set Q; powers act on weight and tame part
- **Literature:** Tate thesis; Weil 1955 (algebraic Hecke characters)
- **Sorries:** 10 (listed in the paper)

### src/New/Reduction/Data/Existence.lean  (chunk C004)
- **Original exports:** `eq_of_add_mul_eq_of_sum_sq_eq`, `exists_three_term_free`, `Parameters.exists_orderOf_placeClass_eq`, `placeClass_sq_eq`, `modEq_orderOf_of_div_pow_eq`, `exists_large_isSparse`, `exists_isSparse`, `exists_isSparse_of_ranks`, `mul_rank_lt_two_pow`, `exists_ne_isPrincipal_mul`, `IsPrincipalLevelPrime`(+`mul_mem_Icc`), `exists_prime_pair_norm`, `exists_mul_star_eq_prime`, `exists_prime_log_mem_Icc_mul_star_eq`, `exists_isLeast_pow`, `exists_isLeast_two_pow_three_pow`, `q₂_sq_le`, `log_floor_exp_mem_Icc`, `exists_isLeast_dvd_and_exp_lt`, `pow_mul_exp_le_exp_pow_six`, `exists_isLeast_dvd_log_log_mem_Icc`, `ite_mul_div_mem_Icc`, `exp_five_mul_log`, `rpow_div_six_pow_six`, `IsAdmissibleData`, `Data.HasFields`, `IsLargeScale`(+lemmas), `exists_eventually_isLargeScale`, `exists_hasFields`, `eventually_exists_data_of_isAdmissibleData`, `IsLargeScale.exists_isAdmissibleData`, `eventually_exists_data`
- **New exports:** same names. **Changed:** `exists_ne_isPrincipal_mul` (class group) ↦ `exists_ne_norm_form` (reduced forms, Gauss composition); `IsAdmissibleData` and `HasFields` take `A B : ℤ` (π_M) and `β : ℂ` (π_N) in place of `α : 𝓞 K`, `β : 𝓞 E`; `exists_prime_pair_norm` gives `A B` with `A² + d B² = 4 p₀ p₁`; `exists_mul_star_eq_prime` gives `y : ℂ` in `E`, integral; `classNumber P.K` ↦ `classNumberK P.d`; `s ≤ 32 y` is a real inequality.
- **Model:** Behrend sets = integer points on a sphere in ℝⁿ mapped to residues by digit expansion; places −gᵉ in (ℤ/q₁)ˣ; primes in progressions by windows; ideal class pigeonhole = reduced binary quadratic forms
- **Literature:** Behrend 1946; Green–Wolf arXiv:0810.0732; O'Bryant arXiv:0811.3057; Alon–Shapira 2006; Shapira, Acta Arith. 2006; Davenport ch.22; Cox Thm 7.7
- **Sorries:** 16 (`exists_orderOf_placeClass_eq`, `placeClass_sq_eq`, `exists_large_isSparse`, `exists_isSparse`, `mul_rank_lt_two_pow`, `exists_isSparse_of_ranks`, `exists_ne_norm_form`, `exists_prime_pair_norm`, `exists_mul_star_eq_prime`, `exists_isLeast_two_pow_three_pow` (last bound), `q₂_sq_le`, `h_four` in `exists_prime_log_mem_Icc_mul_star_eq`, `exists_eventually_isLargeScale`, `hq₁_le`, `exists_hasFields`, `IsLargeScale.exists_isAdmissibleData`)

### src/Lib/General/Algebra/FittingIdealsAndLengths.lean  (chunk C007)
- **Original exports:** `DVR`, `QuotSpan`, `PadicIntegerRing`, `relEval`, `obeying`, `relLength` + lemmas, `length_ker_le_addVal_det`, `exists_matrix_addVal_det_le_length`, `Lift.relLength_*`, `Selmer.fittingIdeal` + lemmas, `Selmer.formsMod` + lemmas
- **New exports:** all same names and statements. `relLength` is now the staircase number (no longer definitionally `Module.length`; use `relLength_eq_length`). Added `Staircase`, `relLength_eq_length`, `length_coker_eq_addVal_det`.
- **Model:** staircases of vectors; determinant = lattice index; Fitting ideal = maximal minors
- **Literature:** Stacks 07Z6; Hochster, minors notes; Baker, Fitting ideals of modules (2022)
- **Sorries:** 8: `comp_mem_obeying_iff` (matrix action), `relLength_eq_length`, `length_coker_eq_addVal_det`, `length_ker_le_addVal_det`, diagonal step in detecting-points lemma, `length_obeying_relationsOn_le`, `exists_matrix_addVal_det_le_length`, row-scaling in `mul_mem_of_smul_mem`; plus length drop in `exists_addVal_le_relLength` (9)

### src/Lib/General/Algebra/ResidueSums.lean  (chunk C007)
- **Original exports:** `New.DiscreteSeries.eval_derivative_nodal`, `sum_eval_div_eval_derivative_nodal`, `sum_eval_div_sub_mul_eval_derivative_nodal`, `derivative_nodal_sign_of_strictAnti/Mono`
- **New exports:** same; added `eval_eq_sum_residue_mul` (partial fractions)
- **Model:** partial fractions + limit t→∞
- **Literature:** Vidras–Yger, Jacobi residue formula, arXiv math/9905044
- **Sorries:** 1 (limit of t·F(t)/p(t) from leading terms)

### src/Lib/General/Algebra/AbsIntegrallyClosed.lean  (chunk C007)
- **Original exports:** `New.Variety.frobPow`, `IsAbsIntegrallyClosed` + stability lemmas
- **New exports:** same; added `IsAbsIntegrallyClosed.exists_eq_prod` (complete factorisation)
- **Model:** roots of monic polynomials
- **Literature:** none
- **Sorries:** 0

### src/Lib/General/Algebra/SeriesBounds.lean  (chunk C007)
- **Original exports:** `New.exists_val_coeff_le_val_eval`, `derivative_expSubst`, `logOf_expSubst`, `expSubst_logOf`, `norm_coeff_*`, `exists_pow_eq_one_add_X`, `IsSeriesGenerator.subst_mem/mem_of_expSubst_smul_eq/expSubst_mem_of_pow_mem`
- **New exports:** all same names and statements. Still imports `Lib.CM.FormalGroup.IntegralParameter` (not yet rewritten) for `IsSeriesGenerator` and `exists_subst_inverse`.
- **Model:** coefficient inequalities, ODE uniqueness for series
- **Literature:** Bosch–Güntzer–Remmert (as cited by the original)
- **Sorries:** 5 (general integral point; `mul_derivative_logOf`; triangular system; factorial norm bound; binomial root)

### src/Lib/General/Algebra/IntegralPowerSeries.lean  (chunk C007)
- **Original exports:** `New.seriesToCp`, `mem_range_seriesToCp`, `map_pderiv`, `pderiv_subst`, `jet_subst_linearSeries`, `expSubst` + lemmas, `padicValNat_factorial_mem_Icc`, `rpow_le_norm_factorial`, `jet_rename`
- **New exports:** all same. Relies on `jet`, `linearSeries`, `linSubst`, `valRingCp` from unrewritten `Lib.CM.Sigma.Basic`, `Lib.GLn.SchurModule.Basic` and on `AdicCompletion`.
- **Model:** Taylor coefficient tables
- **Literature:** none
- **Sorries:** 2 (`pderiv_subst`, `expSubst_add`)

### src/Lib/General/Algebra/AdicCompletion.lean  (chunk C007)
- **Original exports:** `ThePrime`, `PadicField`, `PadicIso`/`ιℓ`, `PadicPlace`/`ιₚ`, `valRingCp`, `shiftDiff`, `adicMap`, action constructors, `PrincipalCompletion`, `Lift.AdicBasis`, completeness lemmas, `Period.nsmulRange`
- **New exports:** all same names and statements
- **Model:** compatible residues mod π^k; norm inequalities; digit recursion
- **Literature:** Stacks 00M9
- **Sorries:** 19, each commented (limit constructions, residue of constant sequences, Witt action laws, `adicMap` compatibility)

### src/Lib/General/Combinatorics.lean  (chunk C006)
- **Original exports:** `New.SiegelWeil.qPochhammer`, `New.heckePolyCoeff`, `New.inf_sup_span_singleton_of_covBy`, `finrank_eq_finrank_inf_add_one_of_covBy`, `sum_inf_eq_sum_of_covBy`, `New.q_binomial_submodule`; `New.Variety.{finsum_image_eq_zero_of_fibers, genericSchur, rootCoeffEval, rootCoeffEval_map, rootCoeffEval_genericSchur_mul_det, sum_aeval_lagrange_basis_mul_C_pow, sum_lagrange_smul_rootCoeffEval, algebraicIndependent_embedding_two_mul, map_prod_rootCoeffEval_eq_zero}`
- **New exports:** all the same names and statements, except `rootCoeffEval_genericSchur_mul_det` no longer needs `[IsDomain R]`. `genericSchur` is now the determinant of first columns of companion-matrix powers (same polynomial; unfold differently). New: `New.gaussCount`, `qFalling`, `gaussCount_mul_qFalling`, `sum_gaussCount`, `card_submodule_finrank`, `Variety.companionMat`, `vandermonde_mul_companionMat(_pow)`, `sum_det_updateRow_mul`, `eq_zero_of_eval_mulVec_nat`, `exists_prod_eq_prod_pow`, `prod_one_sub_mul_eq_sum_esymm`
- **Model:** subspace counts = counts of independent tuples; q-binomial = polynomial recursion; Schur = companion matrix; coefficient extraction = explicit generating polynomial
- **Note:** imports `Mathlib`, not `Lib.Base` (`Lib/Base.lean` and `Lib/Speed.lean` are not in rewrite/ and not in QUEUE.md)
- **Literature:** Prasad arXiv:1006.2193; Cameron q-binomial notes; Chen–Louck 1996 (background)
- **Sorries:** 0

### src/Lib/General/Topology.lean  (chunk C006)
- **Original exports:** `Subgroup.IsOpen`, `IsCompact.eventually_forall_mem`, `Ideal.mk_span_eq_iff_dvd_sub`, `ZMod.index_zpowers_unitOfCoprime_five`, `New.Selmer.{exists_isCyclic_range_toZModPow, exists_procyclic_generator, exists_isGeneratorModKer}`, `MonoidHom.IsGeneratorModKer{,.inv,.exists_mul_eq,.pow_sub_one_dvd}`
- **New exports:** all the same names and statements. New: `IsCompact.forall_exists_dist_lt` (ε–δ), `ZMod.mem_zpowers_five_of_mod_four`, `PadicInt.isLocallyConstant_toZModPow`, `New.Selmer.{residueChar, isLocallyConstant_residueChar, castHom_residueChar, eq_one_of_residueChar, exists_generator_level, exists_generator_all_levels}`
- **Model:** ℓ-adic character = compatible residues mod ℓ^(k+2); procyclicity = nested nonempty compact sets of level generators
- **Note:** imports `Mathlib`, not `Lib.Base`
- **Literature:** none specific
- **Sorries:** 0

### src/Lib/Base.lean  (chunk C109, done early)
- **Original exports:** `star_mulVec_dotProduct` — ⟨Bx, y⟩ = ⟨x, Bᴴy⟩
- **New exports:** same name and statement, proved by exchanging two finite sums
- **Model:** coordinates and finite sums
- **Literature:** none
- **Sorries:** 0

### src/Lib/Speed.lean  (chunk C109, done early)
- **Original exports:** compiler settings; `New.IsVoid`, `New.isEmpty_iff_isVoid`
- **New exports:** identical; the settings are carried over unchanged because the file has no mathematics
- **Model:** not applicable
- **Literature:** none
- **Sorries:** 0
- **Note:** `Lib/General/Combinatorics.lean` and `Topology.lean` now import `Lib.Base` instead of `Mathlib`, as in the original. New files should import `Lib.Base` wherever the original does.

### src/Lib/General/Algebra/SeriesCongruences.lean  (chunk C007)
- **Original exports:** `New.primePowerSeries` + coefficient/sum lemmas, `dvd_sum_pow_sub_sum`, `continuous_subst_of_constantCoeff_eq_zero`, `continuous_pderiv`, `summable_*`, `C_dvd_*`, `dvd_of_hasSum`, `norm_sub_le_of_norm_one_sub_mul_sub_le`
- **New exports:** all same names and statements
- **Model:** coefficient sequences, base-p degrees, norm inequalities
- **Literature:** Bourbaki Algebra II ch. IV (as cited by the original)
- **Sorries:** 3 (even/odd Frobenius; Cauchy-product reindexing; univ-square sum)

### src/Lib/General/Algebra/MultivariatePolynomials.lean  (chunk C007)
- **Original exports:** `New.pderiv_comm`, `mem_rename_range_mul`, Taylor/vanishing lemmas, `exists_le_weight_of_mem_vanishingIdeal_pow`, `exists_homogenization`, `nullstellensatz_exists_le_ker`, `exists_mem_colon_of_tangent`, `IsAbsIntegrallyClosedLocal.multivariate_hensel`
- **New exports:** same names. `multivariate_hensel` now takes `[IsDomain A] [IsLocalRing A] [IsAbsIntegrallyClosed A]` (the class `IsAbsIntegrallyClosedLocal` lives in unrewritten Etale.Basic; its instances still apply). No longer imports `Lib.Cohomology.Etale.Basic`.
- **Model:** monomial coefficient tables and Taylor coefficients
- **Literature:** none
- **Sorries:** 9

### src/Lib/General/Algebra/BlockFittingBound.lean  (chunk C007)
- **Original exports:** `New.Selmer.exists_rows_addVal_det_le(_of_divisible)`, `DivisibleQuot`, `divQuot` + lemmas, `addVal_le_length_torsionBy`
- **New exports:** all same names and statements
- **Model:** relation lattice index; t/a mod O
- **Literature:** Stacks 07Z6
- **Sorries:** 2 (mod-p determinant bound; torsion length bound)

### src/Lib/General/Algebra/SharpMinors.lean  (chunk C008)
- **Original exports:** `New.Selmer.maximalMinors`, `matrixKernel`, `mem_matrixKernel`, `isLeast_length_matrixKernel` (used by OneSystem); helpers `rowLattice`, `image_maximalMinors`, `smul_mem_rowLattice`, `length_quotient_span_row`, `exists_span_row_eq_rowLattice`, `dvd_det_of_forall_row_mem_span`, `isLeast_length_quotient_rowLattice`
- **New exports:** all of the above with same statements. New: `det_mul_eq_sum_minors`, `exists_minimal_frame`, `length_matrixKernel_eq_addVal`. Removed (unused elsewhere): `length_matrixKernel_eq_length_linearMap`, `length_linearMap_quotSpan_of_dvd`, `length_linearMap_quotSpan`, `mem_span_row_mul_diagonal_mul_iff`
- **Model:** maximal minors = signed volumes; min-valuation frame + Cramer replaces Smith form; kernel parametrised by a·N⁻¹
- **Literature:** Nilsson–Nyqvist, number of solutions of linear congruence systems, arXiv:1208.3550
- **Sorries:** 0 (uses `length_coker_eq_addVal_det`, sorried in FittingIdealsAndLengths)

### src/Lib/General/Algebra/LevelModulus.lean  (chunk C007)
- **Original exports:** `LevelPlaces.levelModulus`, `Rows.places_levelModulus`, `Rows.levelResidueAt`, `Modulus.matrix_eq_iff_map_modulusResidue_eq`, `residueDatum` lemmas, `exists_modulus_places_eq`, `modDatum_vacVector`, `exists_rho_finVec_vacElem_eq_sum_modDatum`, `GaloisRep.aeval/eval₂_prod_eq_zero_of_mul_pow`
- **New exports:** `New.LevelPlaces P s`, `New.Modulus P s` (NEW definitions here, over `CharModel.FinPlace`), `Modulus.places/ResidueRing/residue`, `levelModulus`, `places_levelModulus`, `levelResidueAt`, `residueDatum` (on tuples of ℓ-adic matrices), `isSchwartzBruhat_residueDatum` (now locally constant ∧ compact support), `exists_rho_finVec_vacElem_eq_sum_modDatum` (now finite Fourier identity on ZMod N), both `GaloisRep` lemmas (same statements). **Removed:** `ideal_levelModulus_one(_false)`, `prod_places_le_iff`, `mem_places_of_ideal_eq_prod`, `reductionGL_map_modulusResidue`, `liftFn_eq_residueDatum`, `exists_modulus_places_eq`, `modDatum_vacVector`
- **Model:** modulus = primes with exponents; CRT product; companion/Kronecker recurrence
- **Literature:** none
- **Sorries:** 4 (matrix CRT; Schwartz–Bruhat; block power; Kronecker determinant)

### src/Lib/General/Algebra/CartanMap.lean  (chunk C007)
- **Original exports:** `New.DiscreteModule.IsHigmanProjective`, `TrivialOn`, `FiniteKilledFixedInj`, `IsMultiplicative`, `IsMultiplicative.eq_one_of_eq_one_on_isHigmanProjective` (+ permutation/dévissage lemmas)
- **New exports:** `MatRep G l`, `IsShortExact A B D` (block triangular), same five names restated for finite G and matrices (`FiniteKilledFixedInj Q z`, n = l and m = 1 fixed). **Removed:** `permModule`, `diagonalPermModule` and its lemmas, `devissage_induction`, `exists_open_sylow`, `orbitCompl`, hyperplane-action lemmas. No longer imports `ContinuousCocycles`; consumers must pass to a finite quotient and choose a basis.
- **Model:** matrix representations of finite groups
- **Literature:** Serre, Linear Representations of Finite Groups, Part III
- **Sorries:** 4 (main theorem; three block identities)

### src/Lib/General/Algebra/LongExactSequences.lean  (chunk C007)
- **Original exports:** `New.Variety.LongExactSeq` (+ `Hom`, `rotate`), `BijectiveUpTo`, four/five lemmas, `contravariant`, `covariant`, `Comparison.pull_*`, `H.sigma_bijective`, `exists_acyclic_cover`, `piAbFunctor`
- **New exports:** `LongExactSeq` (A, B, C now types with `AddCommGroup`), `Hom`, `rotate`, `BijectiveUpTo`, `AllBijective` (NEW here; the Etale rewrite must not redefine it), chase lemmas, four/five lemmas, `MatComplex` with `H`, `MatComplex.Extension.exists_longExactSeq`. **Removed (category/Ext based):** `exact_of_shortComplex_exact`, `contravariant`, `covariant`, `Comparison.pull_apply/pull_hom_*`, `isCohomEquiv_*`, `H.sigma_bijective`, `kerComplex*`, `exists_acyclic_cover`, `piAbFunctor.lift`, `H.pi_bijective`
- **Model:** cochain matrices
- **Literature:** Stacks 010V
- **Sorries:** 4 (family lemma; four lemma; five lemma converse; snake lemma)

### src/Lib/General/Algebra/CohomologyBaseChange.lean  (chunk C007)
- **Original exports:** `New.Variety.baseChangeMap(_tmul/_pull)`, `Comparison.pullₗ`, `HasBaseChange.*` (dévissage, yonedaEquiv₀, precompₗ, tensoredSeq), `IsAcyclicAt`, `CoeffCompBijective`, `algBaseChangeAdj`, `baseChangeTranspose`, `powers_le_comap_powers`
- **New exports:** `MatComplex.baseChange`, `dM`, `cyclesM`, `baseChangeMap` (on cycles of matrix complexes), `baseChangeMap_tmul`, `baseChangeMap_bijective_of_flat`, `rank_map_of_field`, `finrank_cycles(_baseChange)`, `baseChangeTranspose` (rings), `powers_le_comap_powers`. **Removed:** all sheaf/category exports listed above. Consumers (C-chunks on Etale/PadicComparison) must restate with `MatComplex`.
- **Model:** matrices; entrywise base change
- **Literature:** Stacks 02KH
- **Sorries:** 2

### src/Lib/General/Algebra/PerfectAlgebras.lean  (chunk C007)
- **Original exports:** `eq_C_of_toLaurent_eq`, `PerfectAlg`, Frobenius/perfectness lemmas, blow-up chart lemmas, étale lemmas, `MaxIdealFlat`, `PadicTest.perfectTilt`, `natCast_eq_zero_of_algebra_oFlat`
- **New exports:** same names except: `PerfectAlg p S` is a structure with explicit `p`; `perfectRing_monoidAlgebra` over any perfect char-p ring; `exists_etale_lift` returns a ring. **Removed:** `MaxIdealFlat`, `PadicTest.perfectTilt`, `natCast_eq_zero_of_algebra_oFlat`, `PerfectAlg.isClosedUnderColimitsOfShape_widePushoutShape`
- **Model:** coefficientwise Frobenius; Laurent polynomials
- **Literature:** Bhatt–Scholze, arXiv 1507.06490
- **Sorries:** 14

### src/Lib/General/Analysis/FiniteFourier.lean  (chunk C008)
- **Original exports:** `AddChar.map_sum_eq_prod`; `New.exists_isPrimitive_apply_eq_of_surjective`, `exists_primitive_residue_addChar`, `Exchange.matrixFourier`, `Exchange.IsPrimitiveMulChar`, `sum_addChar_dotProduct`, `sum_addChar_trace_mul`, `exists_sum_smul_addChar_trace_eq`, `Exchange.matrixFourier_matrixFourier`, `matrixFourier_eq_inv_det_mul`, `star_matrixFourier_det_mul`, `matrixFourier_eq_and_star_mul_eq`, `exists_matrixFourier_eq_mul_inv_det`
- **New exports:** all same names and statements. New: `New.sum_eq_zero_of_rotation`, `Exchange.fourierMat`, `Exchange.matrixFourier_eq_mulVec`, `exists_mul_eq_zero_of_not_isUnit`
- **Model:** functions = vectors in ℂ^n, transform = table of roots of unity; orthogonality = rotation invariance of a centre of mass
- **Literature:** Hatami COMP760 notes (cs.mcgill.ca/~hatami/comp760-2011/lectures2-3.pdf); Garrett, Fourier on finite abelian groups; arXiv:1805.09729
- **Sorries:** 0. Keeps `import Lib.Base`

### src/Lib/General/Analysis/FourierTransforms.lean  (chunk C008)
- **Original exports:** `New.IsDualFamily` (+ `apply_ne_zero`, `zero_apply`, `conj_apply`, `isContPeriodic_mul`, `eq_of_forall_apply_out_eq`, `quotMean_eq_ite`, `tsum_coeff_eq_quotMean`, `mul_quotMean_translate`, `fourier_inversion`, `eq_zero_of_quotMean_mul_eq_zero`), `RespectsQuasiPeriods`, `stone_weierstrass_span`, `one_add_norm_le_norm_I_add_inner`, `fderiv_mul_exp_div_apply`, `exists_pow_mul_norm_fourier_le`
- **New exports:** all same names and statements. New: `New.ibpAmplitude`
- **Model:** phases = orthonormal vectors; inversion = "orthogonal to a dense set has length 0"; decay = explicit recursion of integration-by-parts amplitudes
- **Literature:** Garrett, Fourier notes; Leinster, functional analysis notes
- **Sorries:** 1 (continuity of h ↦ ∫ h·D). Imports `Lib.Adelic.QuotientMeasure.Basic` (quotMean, IsContPeriodic; not yet rewritten)

### src/Lib/General/Analysis/GaussianIntegral.lean  (chunk C008)
- **Original exports:** `New.l2_opNorm_single`, `l2_opNorm_le_of_apply`, `norm_apply_le_l2_opNorm`, `one_le_re_of_mem_roots_charpoly_inv_mul`, `ostrowski_taussky`, `Matrix.IsAccretive` (+ `PosDef.isAccretive`, `det_ne_zero`), `New.Fock.normalizedVolume`, `map_mulVec_addHaar_eq_smul`, `New.lintegral_eq_norm_det_sq_mul_lintegral_mulVec`, `star_dotProduct_self_eq_sum/norm_sq`, `norm_sq_le_re_star_dotProduct_self`, `exists_eq_conjTranspose_mul_diagonal_mul`, `integral_cexp_neg_star_mul`, `integral_gauss`
- **New exports:** all same names and statements except `one_le_re_of_mem_roots_charpoly_inv_mul` REMOVED (unused elsewhere); new `New.one_le_norm_det_of_expanding`
- **Model:** lengthening maps enlarge volume; diagonalised quadratic form; product of 1D Gaussians
- **Literature:** arXiv:2001.00683; C. R. Johnson, Trans. AMS 212 (1975)
- **Sorries:** 0. Keeps `import Lib.Base`

### src/New/Reduction/IntegralTargetForms.lean  (chunk C003, interface repair; adds to the earlier entry)
- **Original exports:** unchanged list (`targetLattice`, `levelOf_lastResidueLevel_le_chosenLevel`, `classAut_lastResidueLevel_eq_bot`, `mem_integralVectors_targetLattice`, `normSqAt_targetLattice`, `volume_targetLattice`, `injective_lift_targetLattice`, `volume_targetLattice_eq_det_gram`)
- **New exports:** `targetLattice` is rebuilt for the matrix `TwistedLattice` (`N := finrank`, `basis := D.targetBasis`, `Row := D.ValueRow`, `Θ := D.thetaMat`, `G := D.gramT`, `frame := D.frameT`, `gramMatrix := valueMetric …`, `G_one := rfl`). New: `FormSpace`, `ValueRow`, `targetBasis`, `thetaMat`, `gramT`, `posDef_gramT`, `valueCoord_injective`, `valueCoord_surjective` (sorry), `exists_frame` (sorry), `frameT`, `integral_frameT`, `lift_targetLattice`, `normSqAt_eq_coordNormSqAt`, `chainDeterminant_eq_det_adjoint_comp`, `formGram_lift_eq_inner`, `targetGram`, `det_gram_comp`, `volume_one_div_volume_targetLattice`, `volume_targetLattice_of_orthonormal`. **Changed statements:** `volume_targetLattice` is now `volume ϑ = det Gram(b) · chainDeterminant ϑ` (volume = `det (Θᴴ G Θ)` depends on the basis); the basis-free form is `volume 1 / volume ϑ = chainDeterminant 1 / chainDeterminant ϑ`. `volume_targetLattice_eq_det_gram` now reads `det formGram (G ϑ) (lift ϑ ∘ y) = chainDeterminant ϑ * det Gram(y)`. `mem_coordLattice` is `Iff.rfl` over `ι.iso`.
- **Model:** Θ_ϑ = matrix of `valueCoord ∘ Θ_ϑ` in the basis of target forms; G_ϑ = `valueMetric`; frame = block diagonal inverse gauge matrix; volume = Gram determinant.
- **Literature:** Cauchy–Binet; Cassels Ch. 1; Bost 2001; Laurent 1994
- **Sorries:** 2 (`valueCoord_surjective`, `exists_frame`); `volume_targetLattice_eq_det_gram` from the earlier entry is now proved.
- **For later chunks:** `New.Determinant.Twist.LongForms` must use `volume_one_div_volume_targetLattice` to turn `hZ : HeightLe _ (volume 1 / volume (θ ι))` into `chainDeterminant 1 / chainDeterminant (θ ι)` (`heightLe_chainDeterminant_one_div`); `D.Θ`, `lastLevelChar`, `lowerChainAtLevel` must keep their original signatures (with `ChosenChars D` threaded through them when those files are rewritten).

### src/New/Reduction/PrimeSums.lean  (chunk C003, interface repair; adds to the earlier entry)
- **Original exports:** unchanged list.
- **New exports:** positive parts are `max (·) 0` (statements of `posPart_eq_intervalIntegral`, `posPart_div_eq_integral_indicator`, `sum_lambdaK_posPart_eq_integral`, `sum_lambdaKResidueClass_mul_posPart`, `sum_aPlaces_lambdaKResidueClass_mul_posPart`, `lambdaKResidueClass_mul_posPart_le_ite` changed from `⁺` accordingly); new `posPart_eq_max`, `cast_weight` (restated), `card_aPlaces_pos`, size facts `constantBound_ge`, `logB_big`, `a_pos`, `m_pos`, `f_pos`, `errorUnit_pos`, `b_le_a`, `x_le_a`, `x₁_le_a`, `a_le_b_sq`, `weight_le_a`, `three_lt_b`, `two_lt_b`, `four_div_b_sq_le_half`, `inv_b_pow_eight_le_half`, `log_one_add_two_mul_b_sq_le`, `x₁_le_N`, `UpperBy.const_mul`, `upperBy_x/x₁/b/logB`, `lowerBy_b/logB`, exponent comparisons `x_pow_four_mul_f_mul_a_le`, `error_terms_le`, `ceil_mul_x₁_add_log_N_le`. `card_aPlaces`/`f_eq_card_aPlaces_mul` use `P.card_placeClass_eq_one_eq_towerDeg D.towerExp`, `P.numInfPlaces_E D.towerExp`.
- **Model:** unchanged; size comparisons are exponent vectors in ℝ⁵ × ℝ (`Data/Magnitudes`).
- **Literature:** unchanged; Maclagan–Sturmfels ch.1 (tropical bookkeeping) as cited in Magnitudes
- **Sorries:** 2 as before; the new exponent comparisons also rely on the `sandwich_*` sorries of `Data/Magnitudes` (f, a, m, k, towerDeg, logN).

### src/New/Reduction/ShortAndEnough.lean  (chunk C003, interface repair; adds to the earlier entry)
- **Original exports:** unchanged.
- **New exports:** all `HasLogBound` uses replaced by `Data.error_terms_le`, `ceil_mul_x₁_add_log_N_le`, `x₁_le_N`, `inv_b_pow_eight_le_half`, `errorUnit_pos` (PrimeSums) and the new local lemmas `inv_eight_mul_b_sq_lt`, `inv_b_pow_eight_mul_log_le`; `import New.Reduction.PrimeSums` added. Statements of Theorems A, B unchanged; `D.targetLattice` is the matrix structure.
- **Model:** unchanged.
- **Literature:** unchanged.
- **Sorries:** 4 as before.

### src/New/Reduction/MainInequality.lean  (chunk C003, interface repair; adds to the earlier entry)
- **Original exports:** `New.star_inequality` (statement unchanged).
- **New exports:** `HasLogBound` uses replaced (`errorUnit_pos`, `four_div_b_sq_le_half`, new `Data.abs_two_mul_err_le`); `import New.Reduction.PrimeSums`.
- **Model:** unchanged.
- **Literature:** unchanged.
- **Sorries:** 2 as before (Hadamard, Gram determinant positivity). `star_inequality` still depends on `integral_forms_long` (LongForms, later chunk) for the lower bound with the new `volume` convention (see IntegralTargetForms entry).

### src/New/Reduction/OneSidedBound.lean  (chunk C003, interface repair; adds to the earlier entry)
- **Original exports:** unchanged (`grh` statement unchanged).
- **New exports:** positivity facts from `Data.m_pos`, `logB_pos`, `card_aPlaces_pos`, `a_pos`; `eventually_exists_data_scales` destructures the seven-component `eventually_exists_data` of `Data/Existence`; `import New.Reduction.PrimeSums`.
- **Model:** unchanged.
- **Literature:** unchanged.
- **Sorries:** 0.

### src/Lib/General/Analysis/HolomorphicIntegrals.lean  (chunk C008)
- **Original exports:** `New.strongIntegral` (+ `_apply`, `_apply_of_exists`, `_eval`), `rep_apply_apply`, `HasDerivAt.map_clm`, `exists_continuousLinearMap_apply_eq_integral`, `DiscreteSeries.IsAnalyticFamily` (+ `analyticAt_integral`, `of_analyticAt`), `integral_cauchyKernel_circleMap`, `ringInverse_apply_of_isUnit`, `isAnalyticFamily_of_*`, `analyticAt_of_eventually_differentiableAt`, `hasFDerivAt_mvPolynomial_eval`, `eq_fderiv_of_double`, `norm_sub_le_of_holomorphic_bdd`, `aestronglyMeasurable_clm_of_apply`, `eventually_differentiableAt_integral`, `analyticOnNhd_integral_mul_rpow`, submodule `NormedSpace` instance, `eq_zero_of_submersion`, `lintegral_norm_add_rpow`, `norm_det_star_mul_self_add_vecMulVec`, `lintegral_one_add_sum_norm_sq_inv_pow`, `lintegral_norm_det_add_vecMulVec_inv_pow_le`, `hua_integral_le`, `pi_pow_div_factorial_le_one`, `lintegral_comp_mul_add`, `measurable_det_add_conjTranspose_mul`, `lintegral_norm_det_add_inv_pow_le`
- **New exports:** all same names and statements. New: `New.integral_torusKernel`, `exists_sndIntegral`, `lintegral_rpow_mul_exp`, `lintegral_add_inv_rpow_of_gaussian`
- **Model:** polydisc Cauchy torus integral; Gamma + Gaussian integrals; column-wise Jacobian
- **Literature:** Lebl, SCV notes; MIT 18.117 lecture 3; Hua 1963
- **Sorries:** 1 (Fubini split along Fin.cons in `integral_torusKernel`). Original imports kept (CongruenceSubgroups, HaarNormalisation not yet rewritten)

### src/Lib/General/Geometry/LineBundles.lean  (chunk C009a)
- **Original exports:** `LandsIn`, `PointFn`, `specMap`, `PointFn.ofSection/IsRegularOn/pull/ofSection_*`, `LineBundle` (+ `pull, one, inv, mul, IsSection, IsFrame, IsIsomorphic, H0, picClass*`), `Pic`, `Pic.pull`, gluing lemmas `hom_ext_of_points/exists_hom_of_cover/le_of_cover`, fpqc descent `exists_ofSection_glue/exists_isSection_eq_mul/exists_section_mul/exists_isFrame_of_fpqc`.
- **New exports:** `New.Form` (+`eval,mul,prod,var,one,subst,eval_smul,eval_map`); `New.Frac` (+`eval,Den,mul,inv,add,smul,prod,subst,eval_of_proportional,eval_map`); `New.ProjVar` (+`space,IsSol,IsPoint`); `New.TestRing`; `New.LandsIn v H` (now: `H.eval v` is a unit); `New.PointFn k ι`; `New.Proportional`, `proportional_of_minors`; `New.Mor` (+`app,Same,id,comp`); `New.LineBundle X κ` (fields `chart, transition` of Fracs; `opens` RENAMED `chart`) with `one, inv, mul, pull (f : Mor), IsSection, IsFrame, H0, H0_ext, Iso, IsIsomorphic (.refl/.symm/.trans/.mul/.inv/.pull), picClass, picClass_eq_iff, picClass_eq_of_le, isIsomorphic_of_refine, exists_trivialisation_at`; `New.Pic X` (AddCommGroup), `Pic.pull (f : Mor)`; `New.mem_range_algebraMap_of_tmul_eq`.
  `H0_ext` MOVED here from Lib/Shimura/ThetaGroup (do not redefine).
  REMOVED: `specMap` (use `fun i ↦ φ (v i)`), `PointFn.ofSection/evalSection/IsRegularOn` (use `Frac`), `landsIn_*`, `exists_landsIn` (use field `cover`), `hom_ext_of_points` etc. (use `Mor.Same`), fpqc descent of frames/sections, `Pic.eq_zero_of_isLocalRing` (use `exists_trivialisation_at`), `Algebra R (PointFn X)`.
- **Model:** schemes → projective zero sets of forms; points → vectors; morphisms → tuples of forms on charts; line bundles → cocycles of ratios of forms.
- **Literature:** Stacks 01NE, 023N (from memory); Cherubini et al., arXiv:2405.13916 (search summary only).
- **Sorries:** 1: faithfully flat descent of elements.

### src/Lib/General/Analysis/MeanValueAndTaylor.lean  (chunk C008)
- **Original exports:** `New.integral_eq_of_circle_mean`, `integral_comp_toCircle_eq_apply_zero`, `le_of_halving`, `coeff_taylorAtZero`, `constantCoeff_taylorAtZero`, `taylorAtZero_const/comp_mul/add/mul/eval/pow`, `eq_of_taylorAtZero_eq`, `pow_le_exp_log_factorial_add`, `exists_contDiff_eventuallyEq`, `contDiff_conj/matrix_mul/conjTranspose/matrix_exp`
- **New exports:** all same names and statements
- **Model:** angle integrals; Taylor coefficient tables; entrywise smoothness
- **Literature:** none
- **Sorries:** 0. Imports `Lib.CM.Sigma.Basic` for `taylorAtZero` (not yet rewritten)

### src/Lib/General/Analysis/PackingAndSobolev.lean  (chunk C008)
- **Original exports:** `New.encard_le_of_separated`, `tsum_le_of_separated`, `tsum_inv_pow_le_of_separated`, `sobolev_trace`, `lintegral_sobolev_trace`, `sobolev_trace_cube`
- **New exports:** all same names and statements. New: `New.card_le_of_separated`
- **Model:** disjoint balls; layer-cake integral of the counting function; FTC + Cauchy–Schwarz
- **Literature:** Vershynin, High-Dimensional Probability, Lemma 4.2.12
- **Sorries:** 0. Still imports `Lib.General.Measure.IntegralOperators` (kept for downstream; no longer used here)

### src/Lib/General/Geometry/ProjectiveSpace.lean  (chunk C009a)
- **Original exports:** `ProjSpace` (+`coordFraction/coordSection/coordRatio/hyperplaneBundle/...`), `LineBundle.IsHomogeneousCoords/IsLinearSystem/IsProjEmbedding` (+lemmas), `isProjEmbedding_projSpace`, `Variety.HasProjEmbedding`, `LineBundle.pi/pow/picClass_pi/picClass_pow/IsLinearSystem.pi/isProjEmbedding_pi/IsProjEmbedding.pow`.
- **New exports:** `ProjSpace k ι` (= `ProjVar.space`, now over any k), `ProjSpace.coordRatio`, `ProjVar.hyperplaneBundle`, `ProjSpace.hyperplaneBundle k ι`, `ProjVar.exists_affine_representative` (replaces `exists_affine_chart`); `LineBundle.LinearSystem` (table `coord i j`) with `IsHomogeneousCoords` (NOW a method of the LinearSystem, coords over a TestRing), `Separates`, `proportional_of_coords` (was `eq_of_isHomogeneousCoords`), `coordSection` (family of Frac, was in ThetaGroup: do not redefine), `coordH0`, `isSection`, `toMor`, `picClass_pull_toMor`, `LinearSystem.pi`; `IsLinearSystem`, `IsProjEmbedding L` (no base argument); `ProjVar.standardSystem(_separates)`; `New.Variety.HasProjEmbedding V` (def) and `hasProjEmbedding`; `LineBundle.pi, picClass_pi, IsLinearSystem.pi, pow, picClass_pow (L explicit), IsProjEmbedding.pow`, `Frac.eval_prod`; Segre `ProjVar.prod` (+`minor,isSol_prod,isPoint_outer,exists_outer_of_isPoint,fstMor,sndMor`), `ProjVar.pi` (+`isPoint_pi_iff`).
  REMOVED: `coordFraction`, `map_coordSection_mul`, `IsLinearSystem.ext_of_transition_eq_mul`, `IsProjEmbedding.of_isPullback/comp/mul/ext/exists_isClosedImmersion`, `isProjEmbedding_pi` (use `ProjVar.pi` with `hasProjEmbedding`), `of_isClosedImmersion_pi` (use `hasProjEmbedding`), `exists_picClass_eq_pull_hyperplane` (use `picClass_pull_toMor`), fppf-descent variants.
- **Model:** projective space → vectors up to units; linear system → table of ratios; Segre → rank-one matrix/tensor; Veronese → product cocycle on all multi-indices.
- **Literature:** Hartshorne II.7, Stacks 01NE (from memory).
- **Sorries:** 2: unpacking product equations; points of finite product.

### src/Lib/General/Geometry/DenseComplexPoints.lean  (chunk C009a)
- **Original exports:** `exists_lift_of_dense_preimage`, `IsDenseFamily`, `IsSeparatingFamily`, `exists_reduced_closure`, `IsDenseFamily.surjective`, `IsSeparatingFamily.pointFn_ext/hom_ext/exists_map_of_coords`, commutative-algebra lemmas (`isPrime_map_C_mvPolynomial` … `exists_nnreal_valuation_le_comap_maximalIdeal`), `exists_valuative_arc_of_isDenseFamily`.
- **New exports:** `TestRing.complex k`; `IsDenseFamily V ξ`, `IsSeparatingFamily V ξ` (ξ : Z → ι → ℂ, V a ProjVar; need `[Algebra k ℂ]`), `IsSeparatingFamily.isDense`; `exists_reduced_closure`; `Frac.cross_sub`; `IsSeparatingFamily.pointFn_ext` (two Fracs on D(H)), `hom_ext` (→ `f.Same g`), `exists_factor` (new), `exists_map_of_coords` (now takes a `LinearSystem` and target zero set G); `IsDenseFamily.surjective` (on algebraically closed points); `exists_valuative_arc_of_isDenseFamily` (vector a with the same vanishing forms mod v as s).
  REMOVED: `exists_lift_of_dense_preimage` and all the internal commutative-algebra lemmas (not used elsewhere).
- **Model:** density → vanishing of forms; reduced closure → extra equations; arc → valuation-integral vector.
- **Literature:** Hartshorne, Stacks 00IA, Mumford Red Book (from memory).
- **Sorries:** 2: elimination theory for surjectivity; existence of the rank-one valuation arc.

### src/Lib/General/Geometry/SerreTheorem.lean  (chunk C009a)
- **Original exports:** `natCast_eq_zero_of_over_charP`, `absFrobenius(_comm/_apply)`, `comp_absFrobenius`, `picClass_pull_absFrobenius`, `mul_mem_formSpan_succ`, `eventually_mem_formSpan_of_mul(_pow)`, `pow_transition_apply`, `exists_mul_pow_mem_formSpan_of_isSection`, `eq_zero_of_apply_eq_zero_of_dominant`, `eventually_span_coordSection`, `isProper_pi`, `HasProjEmbedding` instance, `HasProjEmbedding.of_isClosedImmersion_pi`.
- **New exports:** base change `Form.map, Frac.map, ProjVar.map, LineBundle.map, TestRing.restrict, ProjVar.isPoint_map_iff, aeval_map_restrict`; `Variety.natCast_eq_zero_of_over_charP`, `Variety.baseFrob`, `aeval_map_frob`, `Variety.absFrobenius : Mor V (V.map baseFrob)` (RELATIVE; endomorphism when the coefficients are Frobenius-fixed, after rewriting `V.map _ = V`), `absFrobenius_comm` (identity on vectors), `absFrobenius_apply` (vanishing forms unchanged), `picClass_pull_absFrobenius` (no linear-system hypothesis); `ThetaTori.formSpan` and `map_homogeneousSubmodule_eq_formSpan` (MOVED here from ThetaNormality/NormalGeneration: import this file, do not redefine); `eventually_mem_formSpan_of_mul(_pow)`; `Variety.IsIntegral V` (generic point); `eventually_span_coordSection` (sections of O(m) are degree-m polynomials).
  REMOVED: `comp_absFrobenius`, `mul_mem_formSpan_succ`, `pow_transition_apply`, `exists_mul_pow_mem_formSpan_of_isSection`, `eq_zero_of_apply_eq_zero_of_dominant`, `isProper_pi`, `HasProjEmbedding` composite/pi instances (use `Variety.hasProjEmbedding`).
  Imports: no longer imports Lib.Shimura.ThetaGroup / NormalGeneration (they were only used for the names moved above). Files that relied on getting them transitively must import them directly.
- **Model:** Frobenius → coordinatewise powers; saturation → finite generators of an ideal of k[X].
- **Literature:** Hartshorne II.5; Serre FAC (from memory).
- **Sorries:** 1: reduction of Serre's theorem to the chart ring.

### src/Lib/General/Geometry/EtaleCharts.lean  (chunk C009b)
- **Original exports:** `New.Variety.HodgeTest, affineSpace, unimodular, structureMap, fieldLocus, ComesFromPoints, offPoints, offDiagonal, IsOpenSubfunctor, IsSeparatedFunctor, IsAffinelyCovered, HasCoveringPoints, EtaleChart (+locus, restrict, away, prod), IsSquareZero, IsChartCovered, HasAtlas, polyEval, etale_polyEval_iff, EtaleChart.lift_unique, IsCharting, HasAtlas.exists_isCharting, Comparison.isClosedClass/IsBijectiveOn, IsCharted`.
- **New exports:** `New.aeval_add_of_sq_zero`, `New.isUnit_of_isUnit_map_of_sq_zero`, `New.newton_lift`, `New.zmod_pow_step_sq_zero`; `New.Variety.AffSys k σ` (+`IsSol, IsSol.map`), `affineSpace A d`, `unimodular A d` (NOW a Set), `mem_unimodular_iff`, `openLocus`, `agreeIdeal`, `minorIdeal`, `map_eq_iff_agreeIdeal_le_ker`, `proportional_map_iff_minorIdeal_le_ker`, `forall_field_ne_iff_prod_eq_top` (replaces offPoints/fieldLocus), `HodgeTest k` (fields unbundled), `EtaleChart d F` (fields `m, free, solved, split, rows, rows_mem, mult, generates`; +`jacobian, locusPoly, Mem, away, mem_away, existsUnique_lift, lift_unique, exists_analytic_parametrisation`), `IsChartCovered d F`, `HasAtlas d F` (+`exists_mem`), `IsChartCovered.hasAtlas`, `exists_shift_isUnit`, `IsClosedClass` (CHANGED: on finite sets of basic opens), `IsClosedClass.of_singletons`, `HasAtlas.exists_isCharting`, `IsCharted F` (CHANGED: a Prop on affine systems).
  REMOVED: `structureMap, fieldLocus, ComesFromPoints, offPoints, offDiagonal, IsOpenSubfunctor, IsSeparatedFunctor, IsAffinelyCovered, HasCoveringPoints` (universal ring is in PointsOfProperSchemes), `EtaleChart.locus/restrict/prod` (use `Mem`, `away`), `IsSquareZero` (hypotheses `Surjective φ` + products in ker vanish), `polyEval, etale_polyEval_iff, IsCharting, IsCharted class, Comparison.*, isZariskiLocallyTop_of_open_cover`.
  Imports: Lib.General.Geometry.ProjectiveSpace (no longer Lib.Cohomology.Etale.DenseSubfunctors).
- **Model:** functor of points → solutions in Aⁿ; étale → invertible Jacobian; lifting → Newton step; atlas → charts generating the unit ideal.
- **Literature:** Stacks 00U0 (from memory); Kelly, Étale cohomology notes (search result only).
- **Sorries:** 1: analytic implicit function theorem.

### src/Lib/General/Algebra/AdicCompletion.lean  (chunk C007R, redo; replaces the earlier entry)
- **Original exports:** as in the earlier entry
- **New exports:** all original names, same statements. New: `Adic.{digit, mk_digit, digit_sub_mem, ofDigits, evalₐ_ofDigits, evalₐ_coe, exists_sub_mem_of_dense, mem_smul_top_finsupp}`. `valRingCp p` is now defined directly as the subring {‖x‖≤1} (no longer `Valuation.integer` by definition, so `Valued.integer.*` lemmas do not apply to it; `mem_valRingCp`, `dvd_iff_norm_le`, `isClosed` unchanged)
- **Model:** digit sequences; explicit limits; closed unit disc
- **Literature:** Stacks 00M9
- **Sorries:** 0

### src/Lib/General/Algebra/IntegralPowerSeries.lean  (chunk C007R, redo; replaces the earlier entry)
- **Original exports:** as in the earlier entry
- **New exports:** all original names, same statements (`pderiv_subst` now with types in any universe). New: `exists_finset_coeff_subst_congr`, `eq_of_pderiv_eq_mul`, `pderiv_exp_unit`, `pderiv_expSubst`, `sum_inv_pow_succ`, `padicValNat_factorial_eq_sum_range`
- **Model:** finite coefficient dependence; uniqueness for dY = Y dg; Legendre floor sums
- **Literature:** K. Conrad, p-adic series notes (not opened)
- **Sorries:** 0

### src/Lib/General/Algebra/SeriesBounds.lean  (chunk C007R, redo; replaces the earlier entry)
- **Original exports:** as in the earlier entry
- **New exports:** all original names, same statements. New: `GaussNorm.{exists_separated, exists_far, val_coeff_prod_le, val_coeff_le_val_eval_of_far}`, `eq_of_derivative_eq_mul`, `norm_coeff_mul_le`
- **Model:** root factorisation and Kronecker substitution; ODE uniqueness; coefficient recursions
- **Literature:** Bosch–Güntzer–Remmert (from memory)
- **Sorries:** 0

### src/Lib/General/Algebra/SeriesCongruences.lean  (chunk C007R, redo; replaces the earlier entry)
- **Original exports:** as in the earlier entry
- **New exports:** all original names, same statements. New: `X_pow_dvd_primePowerSeries_sub`
- **Model:** truncations modulo z^M; coefficientwise sums; ultrametric bounds
- **Literature:** Bourbaki (not opened)
- **Sorries:** 0

### src/Lib/General/Algebra/BlockFittingBound.lean  (chunk C007R, redo; replaces the earlier entry)
- **Original exports:** as in the earlier entry
- **New exports:** all original names, same statements. New: `Selmer.{blockRow, rowSpace, exists_blockRow_eq, exists_forall_blockRow_eq}`
- **Model:** row space of relations; lattice determinant; uniformizer
- **Literature:** Stacks 07Z6 (from memory)
- **Sorries:** 0 here (depends on `exists_matrix_addVal_det_le_length`, sorried in FittingIdealsAndLengths)

### src/Lib/General/Algebra/MultivariatePolynomials.lean  (chunk C007R, redo; replaces the earlier entry)
- **Original exports:** as in the earlier entry
- **New exports:** same names. `multivariate_hensel` takes `[IsDomain A] [IsLocalRing A] [IsAbsIntegrallyClosed A]`. New: `IsAbsIntegrallyClosedLocal.univariate_hensel`
- **Model:** Lagrange interpolation; invertible Taylor matrix; relation matrix for tangent vectors; monic reciprocal equation
- **Literature:** Ball–Serra (not opened), Alon (from memory)
- **Sorries:** 1: `multivariate_hensel` with two or more variables

### src/Lib/General/Geometry/PointsOfProperSchemes.lean  (chunk C009b)
- **Original exports:** `New.specOver.map(_comp/_id/_bijective)`, `le_ker_iff_factors`, `exists_ideal_le_ker_iff_factors`, `exists_locallyOfFiniteType_forall_factors`, `isProperOver_pointsToBase`, `exists_ideal_preimage_eq_top_iff`, `isOpenSubfunctor_of_landsIn`, `PointsIn` lemmas, `isSeparatedFunctor_algPointsOf`, `exists_etale_coordinates_of_smooth`, `exists_etaleChart_of_smooth`, `hasAtlas_algPointsOf`, `isAffinelyCovered_algPointsOf`, `exists_hom_of_rel`.
- **New exports:** `New.Variety.affineChart, affineChart_isSol, exists_affineChart_representative, chartRing, coveringRing, universalPoint, chartEval, chartEval_mk_X, exists_algHom_coveringRing` (replaces `exists_locallyOfFiniteType_forall_factors`, `isAffinelyCovered_algPointsOf`), `exists_integral_representative, exists_algHom_coveringRing_mem` (replaces `isProperOver_pointsToBase`), `isClosed_setOf_isSol, isCompact_unit_solutions, exists_ideal_le_ker_iff_isSol` (replaces `exists_ideal_le_ker_iff_factors`), `hasAtlas_affineChart` (replaces `hasAtlas_algPointsOf`), `exists_hom_of_rel` (CHANGED: abelian groups and an `AddSubgroup` relation), `exists_vector_of_tmul_eq`.
  REMOVED: `specOver.map*` (a ring map acts on vectors directly), `le_ker_iff_factors`, open-subfunctor/`PointsIn` lemmas, separatedness instance (use `proportional_map_iff_minorIdeal_le_ker`), étale coordinate lemmas (use `IsChartCovered`).
  Imports: only Lib.General.Geometry.EtaleCharts.
- **Model:** proper → projective zero set; valuative criterion → rescaling; compactness on the unit sphere.
- **Literature:** Stacks 01NH, Wikipedia Proper morphism (search results only).
- **Sorries:** 0 (uses the sorried `mem_range_algebraMap_of_tmul_eq` of LineBundles).

### src/Lib/General/Geometry/GeometricPoints.lean  (chunk C009b)
- **Original exports:** `New.exists_section_mem, exists_point_mem, exists_point_over, IsDenseFamily.of_fibres, AddObj.property_of_isOpenImmersion, exists_isStandardSmoothOfRelativeDimension, smoothOfRelativeDimension_fromSpec_comp, AddObj.smoothOfRelativeDimension_of_fibres`, `New.Variety.isReduced_of_(algebra_)etale`, instances (smooth ⇒ geometrically reduced; abelian scheme integral), `AllSpecializeTo`, `stalkMap_injective_of_flat`, `eventually_specializes_of_finite, isSeparatingFamily_stalk, stalk_eq_zero_of_forall_factor/of_dense, dense_smoothLocus_of_isDenseFamily, IsSeparatingFamily.prod`.
- **New exports:** `New.exists_section_mem` (Nullstellensatz), `exists_point_over`, `IsDenseFamily.of_fibres` (topological), `IsZeroDense`, `eval_specialise_left/right`, `IsSeparatingFamily.prod` (for `IsZeroDense`), `AddObj.property_of_isOpenImmersion` (translation-invariant property in a group), `analyticOnNhd_eval_comp`, `isIntegral_of_uniformisation`, `exists_not_dvd_pderiv`, `dense_smoothLocus_of_isDenseFamily` (CHANGED: smooth point on an irreducible hypersurface), `New.Variety.AllSpecializeTo` (affine systems).
  REMOVED: `exists_point_mem` (use `exists_section_mem`), smooth-relative-dimension lemmas, `isReduced_of_*`, both instances, `stalkMap_injective_of_flat`, `eventually_specializes_of_finite`, the three stalk lemmas (use `IsSeparatingFamily.pointFn_ext` of DenseComplexPoints).
  Imports: EtaleCharts, DenseComplexPoints (no longer Lib.Cohomology.Etale.Basic or Lib.Shimura.AbelianScheme.Basic; later files needing those must import them).
- **Model:** geometric points → Nullstellensatz; integrality → identity theorem on an entire uniformisation.
- **Literature:** Mathlib Nullstellensatz; Mumford, Abelian Varieties (from memory).
- **Sorries:** 1: degree drop of partial derivatives.

### src/New/Reduction/Zeros/PrimeError.lean  (chunk C005R, redo; replaces the earlier entry)
- **Original exports:** `New.lambdaKResidueClass`, `lambdaKSum`, `logDerivMean`, `primeRemainder`; bounds, Dirichlet series, Laplace transform, poles (`isPolar_primeRemainder`)
- **New exports:** same names and statements; kept `one_sub_legendreSym_mem_Icc`, `lambdaKResidueClass_eq_charMean`; added `sum_log_eq_sum_vonMangoldt_mul_div`, `lambdaKResidueClass_div_mem_Icc`, `lambdaKSum_zero_sub_one`, `measurable_lambdaKSum`, `analyticAt_logDerivMean_of_forall_ne`, `tendsto_sub_mul_deriv_div_order`
- **Model:** prime sum = step function; Dirichlet series = Laplace–Stieltjes integral (indicators + sum/integral exchange); orthogonality = rotation of the character sum; residues from f=(z−ρ)^m g
- **Literature:** Davenport; Montgomery–Vaughan §1.3, §4.2 (both from memory, not opened); Strömbergsson notes https://www2.math.uu.se/~ast10761/analtalt08/www_notes.pdf (search result only)
- **Sorries:** 0

### src/New/Reduction/Zeros/PrimeNumberTheorem.lean  (chunk C005R, redo; replaces the earlier entry)
- **Original exports:** `countError` and its bounds, `primeRemainder_eq_integral_countError_sub`, Lipschitz bounds, `eventually_abs_primeRemainder_le`, `tendsto_primeRemainder`
- **New exports:** same names and statements (`integral_count_div_sq` kept); added `sum_lambdaKResidueClass_mem_Icc`, `intervalIntegrable_monotone_div_sq`
- **Model:** areas under step functions; slow variation from the Lipschitz bound for positive parts; convexity of exp
- **Literature:** Montgomery–Vaughan Cor. 11.19 (from memory); Kedlaya notes https://kskedlaya.org/ant/chapter-11.html (search result only)
- **Sorries:** 0. `integral_count_div_sq` closed, after the idea of codex/X2/integral_count_div_sq.lean + X2Area.lean (uncompiled)

### src/New/Reduction/Zeros/Criterion.lean  (chunk C005R, redo; replaces the earlier entry)
- **Original exports:** `New.LFunction_ne_zero_of_primeRemainder_le`
- **New exports:** same; added `New.integrable_exp_neg_of_holomorphic_disc`, `New.eventuallyEq_right_half_plane`, `New.integrable_exp_neg_of_residue_nonpos`, `New.IsPolar.residue_eq_zero_of_le`. No longer imports `Lib.Analytic.Landau`
- **Model:** Landau from scratch: positive density, Taylor coefficients = moments, monotone convergence, |F(σ+it)| ≤ F(σ)
- **Literature:** Widder II Thm 5b; Montgomery–Vaughan Lemma 15.1 (from memory); MathWorld Landau's theorem https://mathworld.wolfram.com/LandausOscillationTheorem.html (search result)
- **Sorries:** 0

### src/New/Reduction/ShortAndEnough.lean  (chunk C005R, redo; replaces the earlier entry)
- **Original exports:** `New.Data.` `divisibilityError`, `gainExponent`, `invGainFactor`, `seesawConst`, `scaledInclusion`, `projectedPoincare`, `normalizedPoincare`, `integralRamified`, Theorem A (`span_short_integralRamified_eq_top`, `indexLe_normalizedPoincare`), Theorem B (`enough_forms`)
- **New exports:** same names and statements, plus kept `New.coordNormSqAt_ratCast_smul`, `normalizedPoincareMat`, `enough_forms_rank`, the valuation lemmas, `exponent_bookkeeping`; added `New.range_eq_span_basis_images`, `New.finrank_iSup_range_eq_rank_blockRow`, `normSqAt_normalizedPoincare_le`, `gaugeLe_invGainFactor_smul`, `exists_few_translates_all_sources`, small lemmas on `c_B`
- **Model:** vector length with c² scaling; c_B by p-adic valuations; index by explicit row operations with determinant divisibility; span dimension = rank of block row
- **Literature:** Welch 1974, Wolsey 1982, Gouvêa (from memory); Haikin–Zamir–Gavish https://arxiv.org/pdf/1801.04548 (search result)
- **Sorries:** 0 (the four earlier ones closed, using codex/X4 valuation and norm drafts and codex/X1/StackedRange.lean, all uncompiled)

### src/Lib/General/Geometry/GaloisCovers.lean  (chunk C009b)
- **Original exports:** `New.exists_ringEquiv_extend, exists_ringHom_complex_extend, exists_injective_mulChar, faithfulChar_injective`, `New.Variety.countable_sections, exists_countable_residue_point, exists_mem_forall_ne_zero_of_analyticOnNhd, exists_mem_eventually_specializes, exists_generic_member, ReducedClosure(+lemmas), etale_of_simply_transitive, isGaloisCovering_of_complex_points, IsGaloisCovering.*, exists_algHom_specMap_comp_eq, algebraMap_pi_injective, exists_algebraMap_pi_eq, exists_algebraMap_eq_of_isIntegral_of_smooth, mem_range_algebraMap_of_forall_apply_eq, isReduced_pullback_of_flat, smoothOfRelativeDimension_pullback_snd_comp`.
- **New exports:** `New.card_eq_card_transcendenceBasis, aleph0_lt_mk_complex, exists_ringEquiv_extend` (SAME statement), `exists_ringHom_complex_extend` (same), `exists_primitiveRoot_pow_eq, exists_injective_unitsHom, exists_injective_mulChar` (same), `faithfulChar, IsFaithfulMulChar` (MOVED here from Lib/LocalGL/Green/TauFunctions: import this file, do not redefine), `faithfulChar_injective`; `New.Variety.analyticOnNhd_aeval_comp, exists_generic_member` (CHANGED: analytic ℂⁿ-valued family, equations instead of specialisation), `reducedClosure, isZeroDense_reducedClosure`, `IsGaloisCoordinates, orbitSum, smul_orbitSum, exists_galoisCoordinates`, `IsGaloisCoordinates.{eq_sum_orbitSum, splitting_surjective, exists_apply_eq_of_apply_eq, eq_of_apply_smul_eq, eq_orbitSum_of_invariant}`.
  REMOVED: countable residue/section lemmas, `exists_mem_eventually_specializes`, `ReducedClosure` structure, `isGaloisCovering_of_complex_points`, `exists_algHom_specMap_comp_eq`, product-of-fields lemmas, `exists_algebraMap_eq_of_isIntegral_of_smooth`, flat/smooth base-change lemmas. `IsGaloisCovering` itself (defined in Lib/Cohomology/Etale/Basic) should be restated there via `IsGaloisCoordinates`.
  Imports: only Lib.General.Geometry.GeometricPoints (not TauFunctions or HolomorphicFamilies).
- **Model:** Steinitz → transcendentals and roots; generic point → Baire; Galois covering → group action with Galois coordinates.
- **Literature:** Chase–Harrison–Rosenberg (from memory); Chase–Rosenberg, Nagoya Math. J. (search result only).
- **Sorries:** 1: limit step for the injective character.

### src/Lib/General/Groups/IndexOfProduct.lean  (chunk C010)
- **Original exports:** `New.Seesaw.index_pi_univ` — index of a product of subgroups = product of indices
- **New exports:** `New.Seesaw.index_pi_univ` (same); new `cosetCoords`, `cosetCoords_bijective`
- **Model:** index = number of points of the coset set; coset = coordinate vector of cosets
- **Literature:** none
- **Sorries:** 0

### src/Lib/General/Groups/CongruenceSubgroups.lean  (chunk C010)
- **Original exports:** `New.intGL(.toMatrix,.map)`, `congruenceGL`, `U`, `USign`, `U.map/conj/det/of/mem_range_map`, `inclMatrix`, `signMatrix`, `diagGL`, `transposeGL`, `transvectionGL`, gram lemmas, topology instances, reindex/compactness utilities
- **New exports:** all names kept. CHANGED definitions: `intGL` and `congruenceGL` are now explicit entry conditions (`g ∈ intGL n O` is no longer a range membership; use `intGL.toMatrix`). New: `mul_entries_mem`, `one_entries_mem`, `intGL.toMatrix_one/mul`, `reduceGL`, `index_ker_reduceGL_le`, `finiteIndex_ker_reduceGL`, `isClosed_formSet`, `U.homeomorphFormSet`, `norm_entry_le_one_of_U_one`
- **Model:** explicit sets of matrices; U(J) = zero set of MᴴJM=J; compactness by entry bounds
- **Literature:** none
- **Sorries:** 0

### src/Lib/General/Groups/CharacterTheory.lean  (chunk C010)
- **Original exports:** `finMean`, `classInner`, `groupAlgElem`, `IsChar`, `IsClassFunction`, `IsIrreducibleChar`, `virtualChars`, `IsCentralProj`, `piTensorElem`, `IsExpansionFamily`, average/character/central-idempotent lemmas (namespace `New`)
- **New exports:** same names. CHANGED: `IsChar χ` = ∃ n and `ρ : G →* Matrix (Fin n) (Fin n) ℂ` with χ g = tr ρ g (use `isChar_of_representation`, `isChar_of_matrix`, `IsChar.exists_fdRep` to pass from/to `FDRep`; downstream `obtain ⟨V, rfl⟩ := hχ` must use `exists_fdRep`). REMOVED: `IsChar.exists_sum_addChar_zpowers`, `blockRepresentation`, `exists_isChar_trace_block`, `IsClassFunction.exists_block_eq_algebraMap`, `IsChar.sum_conj_mul_eq_of_block`, `sum_mul_trace_block_eq_card_mul` (replaced by `blockRep`, `blockChar`, `block_eq_sum`, `exists_scalar_of_isClassFunction`, `sum_dim_mul_trace`). New: `sum_single_coeff`, `pow_eq_one_of_mem_roots_charpoly`, `classInner_sum_smul_left`
- **Model:** characters = trace vectors of explicit matrices; positive definite averaged Gram matrix; eigenvalues; matrix blocks of ℂ[G]
- **Literature:** Serre, Linear Representations (from memory); MIT 18.702 notes (search summary only)
- **Sorries:** 0

### src/Lib/General/Groups/ProfiniteCharacters.lean  (chunk C010)
- **Original exports:** `Continuous.of_isOpen_ker`, `New.QZ.*` (`expUnit`, `ofZMod`, `exists_extend`, …), `New.card_hom_QZ`, `New.QZChar.*` duality lemmas, `New.exists_monoidHom_extend`
- **New exports:** all names and statements kept; new `QZ.mk_intCast`, `QZ.zsmul_mk_inv_eq_zero_iff`
- **Model:** phases exp(2πix); n-torsion = ZMod n; characters of a profinite group at a finite level N, duality = functionals Σ c_χ x_χ
- **Literature:** Savin notes (search summary only); Ribes–Zalesskii §2.9 (from memory)
- **Sorries:** 0 (still imports the not-yet-rewritten `Lib.ClassField.GaloisCohomology.ContinuousCocycles` for `QZ`, `QZChar`)

### src/Lib/General/LinearAlgebra/MinorProducts.lean  (chunk C011b)
- **Original exports:** weightMinors lemmas, `IsBorelMatrix` closure, `fischer_det_inequality`, `fischer_inequality`, `hadamard_det_inequality`, `det_mul_eq_sum_minors`, `alternatingMap_eq_sum_minors`, Laplace expansion lemmas, `enumSubset`.
- **New exports:** same names and statements; none removed. Now imports `Lib.General.LinearAlgebra.HermitianMatrices` explicitly.
- **Model:** minors = projected signed volumes; Cauchy–Binet by multilinear expansion over index tuples; Fischer by Schur complement; Hadamard by eigenvalues + `exp`.
- **Literature:** Konstantopoulos 2013, https://arxiv.org/abs/1305.0644 ; Horn–Johnson §7.8 (from memory).
- **Sorries:** 0 (not compiled).

### src/Lib/General/LinearAlgebra/MatrixPolynomials.lean  (chunk C011b)
- **Original exports:** `Rows.variableMinor(_ne_zero)`, `IsTraceNondeg`, `HasNoSmallRelations`, `det_eval_eq_zero_iff_not_linearIndependent`, `star_aeval`, `map_aeval_matrix`, `twistedNorm_map_eq_prod`, `aeval_semiconj`, `commute_conjTranspose_aeval`, `charpoly_dvd_charpoly_aeval_comp`, `isUnit_aeval_iff_isCoprime`, `exists_gl_map_eq_of_fixed`, `twistedNorm_diagGL`.
- **New exports:** same names and statements; none removed.
- **Model:** q(Y) as the finite sum ∑qᵢYⁱ; explicit geometric-series factorisation; explicit Bézout coefficients.
- **Literature:** Wikipedia "Characteristic polynomial"; Ferrand, Endo.pdf (not opened).
- **Sorries:** 0 (not compiled).

### src/Lib/General/LinearAlgebra/IdempotentRadical.lean  (chunk C011b)
- **Original exports:** `upperBlocks`, its closure lemmas, `radicalHom` and its value lemmas, `aeval_sub_aeval_mem_upperBlocks`, `semiconjBy_radicalHom_aeval_sub`.
- **New exports:** same names and statements; none removed.
- **Model:** projection matrices and shears 1+εY(1−ε); powers by induction.
- **Literature:** Borel–Tits 1965 (from memory).
- **Sorries:** 0 (not compiled).

### src/Lib/General/Groups/BesselGroups.lean  (chunk C010)
- **Original exports:** `New.Shape` and its indices, `kroneckerPi`, `wave`, `Floors.hyperbolicGram`, `splitGram`, `parabolic`, `blockHom`, `agreeWithOneOn`, `unitriangular`, `det_eq_one_of_unitriangular`, `leadingMinor`, `frameGram`, `frameMatrix`, `besselU/besselFixer/besselU0`, `levi`, `parahoric`
- **New exports:** all names kept. CHANGED definitions: `levi` = parabolic τ ⊓ parabolic (toDual ∘ τ) (use `mem_levi`); `BesselIndex.level` defined by cases. New: `wave_eq_exp_im`, `wave_add`, `integral_wave_period`, `mem_levi`, `mem_parahoric`
- **Model:** zero patterns of explicit matrices; characters = phases of linear forms
- **Literature:** Gan–Gross–Prasad, ggp9.pdf (found by search, not opened)
- **Sorries:** 0

### src/Lib/General/Geometry/SmoothnessCriterion.lean  (chunk C010)
- **Original exports:** `New.Variety.exists_landsIn_smoothOfRelativeDimension` (the criterion; used by Lib/Shimura/ThetaModuli/UniversalFamily) and file-local helpers
- **New exports:** `New.Variety.exists_landsIn_smoothOfRelativeDimension` (CHANGED: affine system F, arc a ∈ Vⁿ, conclusion `∃ c : EtaleChart d F, c.Mem a`), `exists_etaleChart_of_projVar`, `IsImmersiveFamily` (replaces `IsHolomorphicImmersionAt` of HolomorphicFamilies, which is no longer imported: later chunks should build on `IsImmersiveFamily`), `jacobianAt`, `hasFDerivAt_aeval`, `exists_linearIndependent_comp`, `exists_minor_ne_zero`, `eq_zero_of_eventually_aeval_eq_zero`, `exists_generates_away`. REMOVED: all other scheme-theoretic helpers
- **Model:** tangent space = kernel of the Jacobian; smoothness = étale chart; family = analytic immersion ℂᵈ → ℂⁿ; inverse function theorem
- **Literature:** Stacks 01V9 (search summary only), 033C (from memory)
- **Sorries:** 1 (`exists_generates_away`: étale over the normal ring R[free] is normal, so the other equations die on the arc's component)

### C010 import note  (chunk C010)
- `CharacterTheory.lean` keeps `import Lib.Adelic.Unitary.Defs`, `ProfiniteCharacters.lean` keeps `import Lib.ClassField.GaloisCohomology.ContinuousCocycles`; neither module is rewritten yet.

### src/Lib/General/LinearAlgebra/TensorChains.lean  (chunk C011b)
- **Original exports:** `compUpTo(_zero/_succ_apply)`, `exists_GL_smul_single`, `index_stabilizer_GL_vector`, `TensorChain` and `pure, liftInPairs, lift, map, ofPairs` with their lemmas, `tensor_eq_zero_of_separating`.
- **New exports:** same names. CHANGED: `TensorChain S j` is now the array type `((i : Fin j) → TensorChain.Idx S i) →₀ ℂ` (not a `ModuleCat` tensor product). Later users (New/UpperBound, New/Determinant, New/Derivatives) must write `TensorChain.tmul j s z` instead of `s ⊗ₜ z` for chain elements, `TensorChain.scalar c` instead of `c : ℂ` at length 0 (in `pure_zero`, `lift_zero_apply`), and `TensorChain.ext_tmul` instead of `TensorProduct.ext'`. New: `Idx, basis, scalar, tmul, tmul_basis_single, tmul_apply_snoc, ext_tmul, word, lift_single, word_sub, pure_apply`. The pair data `S(2i) ⊗ S(2i+1)` of `liftInPairs`/`ofPairs` is unchanged.
- **Model:** multi-index arrays contracted against words of basis steps.
- **Literature:** Kolda–Bader 2009 (from memory).
- **Sorries:** 0 (not compiled).

### src/Lib/General/LinearAlgebra/BlockEmbeddings.lean  (chunk C011b)
- **Original exports:** `inclMatrix_*`, `exists_GL_mul_inclMatrix`, `residueDatum`, `extendGL` and its lemmas, `mem_stabilizer_col_iff`, `eq_inclMatrix_mul_iff`, `rangeParabolic` and index lemmas, `U.inl`, `norm_fromBlocks_zero_zero`, `DiscreteSeries.isProperMap_inl`.
- **New exports:** same names and statements; none removed. New: `inclMatrix_mul_apply_self`, `inclMatrix_mul_apply_of_notMem`, `mem_parabolic_range_iff`.
- **Model:** explicit entries of block matrices; operator norm by Pythagoras.
- **Literature:** Stanley EC1 (from memory).
- **Sorries:** 0 (not compiled).

### src/Lib/General/LinearAlgebra/IntegralLattices.lean  (chunk C011b)
- **Original exports:** generalised inverses, `IsValuationPair`, `cutGL`, `U.cutAt`, `smith_normal_form`, `invTransposeGL`, Gelfand lemmas (`heckeFun_adjoint/comm`), `intVectors, IsIntMatrix, IsStarStable, IsAdelic, denomIndex, colLattice, preimageLattice, unitaryLevel, IsUnimodular`, `liftIntegralFn`, `exists_mulVec_eq_of_annihilator`.
- **New exports:** same names and statements; none removed. `unitaryLevel` is now defined directly by its carrier. `invTransposeGL` is a structure with `toFun g = (g⁻¹)ᵀ`. `intGL` is the entry condition from C010.
- **Model:** explicit shears and block matrices; lattices as column spans.
- **Literature:** arXiv 2008.02235 and Oxford GL_n notes (search results, not opened); Kaplansky 1949, Tamagawa 1963 (from memory).
- **Sorries:** 0 (not compiled). Depends on `New.heckeFun_*` lemmas of Lib/Adelic/Hecke/Basic (not yet rewritten).

### src/Lib/General/LinearAlgebra/PartnerAlgebra.lean  (chunk C011b)
- **Original exports:** `isUnit_of_mapMatrix`, `invLastRows, firstCols, invFirstRows, AreMatched`, primitive-matrix lemmas, `exists_firstCols_eq_mul`, `IsValuationPair.exists_firstCols_iff`, lifting lemmas, `AreMatched.lift_of_reduction/left_mul/right_mul`.
- **New exports:** same names and statements; none removed.
- **Model:** blocks of the linear equations `k k⁻¹ = 1`; uses entrywise `intGL` (C010).
- **Literature:** Scharlau (from memory).
- **Sorries:** 0 (not compiled). Uses `IsValuationPair.hermite` (HermiteForm, C011a) and `IsPrimitiveMatrix`, `HasLeftInv` from Lib/Adelic/Witt (not yet rewritten).

### src/Lib/General/NumberTheory/CoefficientRings.lean  (chunk C013a)
- **Original exports:** `card_eq_pow_length`, `PadicIntegerRing.finite_residueField`, `length_eq_top_of_infinite`, `length_le_of_card_le/_dvd/_dvd_or_le`, `CoeffRing` with `exists_mem_iff`, `norm_le_one`, `dvd_iff_norm_le`, `exists_mem_of_mem_adjoin`, `eventually_mem`, instances `FaithfulSMul`, `Module.Finite`, `DVR`, `ContinuousSMul`, `CompactSpace`, `IsDirectedOrder`; `isIntegral_padicInt_of_norm_le_one`
- **New exports:** all the above, same statements; added `exists_ne_zero_of_maximalIdeal_smul`, `finite_and_card_of_length_eq`, `length_eq_log_card`, `norm_eq_of_aeval_minpoly_eq_zero`
- **Model:** length = log_q of point count; ring of integers = unit disc with bounded coordinate vectors
- **Literature:** Serre, Local Fields, Ch. II (from memory)
- **Sorries:** 0

### src/Lib/General/NumberTheory/PadicLimitsValuation.lean  (chunk C013a)
- **Original exports:** `isAlgebraic_of_norm_complexToCp_le`, `tendsto_pow_pow_of_norm_sub_one_lt/_of_residue_eq`, `I_mul_sqrt_mem_quadInt`, `QuadField.exists_map_eq_and_map_star_eq_pow`, `map_I_mul_sqrt_sq`, `normPairClosure`, `mem_normPairClosure_of_pow_eq`, `ellVal_le_add_iff`, `ellVal_le_iff`, `Selmer.dvd_iff_ellVal_le`, `ellVal_le_ellVal/_mul_le/_pow/_natCast/_ell`, `CoeffRing.{isUnit_iff_norm_eq_one,uniformizer,irreducible_uniformizer,normLength*,eventually_exists_isPrimitiveRoot}`, instances `CharP`, `PadicIntegerRing`
- **New exports:** all the above, same statements; added `norm_pow_sub_one_le_norm_sub_one`, `norm_pow_prime_sub_one_le`, `ellVal_of_ne_zero`, `norm_eq_rpow_neg_logb`. `normLength` now defined as `n * ellVal uniformizer` (same values)
- **Model:** explicit error estimates for limits; valuation as exponent of ℓ; finite quotients as coordinate vectors mod ℓ^m
- **Imports:** unchanged; `Lib.GaloisRep.Main.SelmerModules` (ellVal, intQpBar) is not yet rewritten
- **Literature:** Serre, Local Fields, Ch. II (from memory)
- **Sorries:** 0

### src/Lib/General/LinearAlgebra/HermiteForm.lean  (chunk C011a)
- **Original exports:** `transvectionGL_mem_intGL`, `isValuationPair_top` — shears are integral, valuation rings; `IsValuationPair.exists_row_op`/`exists_clear_col` — row operations; `hermite`, `exists_isPrimitiveMatrix_mul`, `exists_mul_clear_cols` — Hermite reduction; `New.v_matrix_mul_le`, `New.mem_intGL_iff_det` — ultrametric bounds.
- **New exports:** same names. CHANGED: `exists_row_op` and `exists_clear_col` now act on one vector `u` and conclude `MovesOnly` (unused outside the file). New: `New.MovesOnly`, `movesOnly_one`, `MovesOnly.mul`, `MovesOnly.mono`, `transvection_mulVec_apply`, `movesOnly_transvection`.
- **Model:** shears on coordinates; columns cleared in order of weight; determinant as volume, Cramer for the inverse.
- **Literature:** none needed (AFP Hermite entry https://isa-afp.org/entries/Hermite.html seen in search).
- **Sorries:** 0

### src/Lib/General/LinearAlgebra/GramDeterminant.lean  (chunk C011a)
- **Original exports:** `exists_extend_basis_of_span_eq_top`, `det_gram_comp`, `norm_det_mul_det_gram_mul_det_le_one`, `formGram`, `posSemidef_formGram`, `norm_det_formGram_le`, `norm_det_pairing_sq_le`.
- **New exports:** same names and statements. New: `gram_sum_smul`, `norm_det_le_one_of_entries`, `norm_det_gram_le_prod` (Hadamard), `exists_sqrt_form`, `formGram_eq_gram`.
- **Model:** squared volume; G = B*B; Hadamard from λ ≤ e^{λ-1}; pairing by Cauchy–Binet (uses `New.det_mul_eq_sum_minors`, `New.enumSubset` of MinorProducts).
- **Literature:** Horn–Johnson (from memory); arXiv 2104.06756, 2112.03758 (not opened).
- **Sorries:** 0

### src/Lib/General/LinearAlgebra/MatrixNormBounds.lean  (chunk C011a)
- **Original exports:** `New.exists_auerbach`, `New.norm_mulVec_le_of_nonneg`, `New.norm_mulVec_le`, `sqrt_weylNormSq_le_of_dual`, `sqrt_weylNormSq_sum_le`.
- **New exports:** same names. New: `exists_sqrt_weylNormSq`.
- **Model:** largest-determinant box and Cramer; Gram norm = |Bξ|.
- **Literature:** Auerbach lemma (from memory).
- **Sorries:** 0

### src/Lib/General/LinearAlgebra/HermitianMatrices.lean  (chunk C011a)
- **Original exports:** determinant inequalities for semidefinite matrices, Cholesky, `principalMinor` and its identities, `IsHermitianInvolution`, `skewOfReal`, `skewCoords`, `U.norm_det`, `U.norm_inv`, `U.one_le_norm`.
- **New exports:** same names. New: `New.star_dotProduct_conj_mulVec`, `New.norm_det_le_pow_of_form_le`, `one_sub_diagonal_mul_apply`.
- **Model:** quadratic form on the unit sphere; completing the square; minors as determinants with identity rows.
- **Literature:** Horn–Johnson (from memory); Tropp notes (not opened).
- **Sorries:** 0

### src/Lib/General/LinearAlgebra/PolarDecomposition.lean  (chunk C011a)
- **Original exports:** `New.exists_orthonormal_mul`, `finiteImage`, `IsTightFrame`, `IsTightFrame.repeat_vectors`, `New.exists_polar`, accretivity lemmas, `New.isAccretive_blockDiagPart_inv_mul`, `New.exists_mem_dotProduct_mulVec_eq_one`.
- **New exports:** same names. New: `Matrix.re_form_add_conjTranspose`, `Matrix.isAccretive_iff_re_pos`. NEW IMPORT: `Lib.General.LinearAlgebra.HermitianMatrices`.
- **Model:** Gram–Schmidt as Cholesky; diagonalise g*g for g = k·exp H; accretivity on the unit sphere.
- **Literature:** Wikipedia Cartan decomposition; MIT 18.755 lecture 18 (not opened).
- **Sorries:** 0

### src/Lib/General/LinearAlgebra/MatricesNearIdentity.lean  (chunk C011a)
- **Original exports:** Jacobi formula, `det_exp`, `logOneAdd`, `exp_logOneAdd`, Hilbert–Schmidt norm bounds, `coordProj`, accretivity near 1.
- **New exports:** same names. New: `norm_le_two_mul_of_fixed`, `posDef_add_conjTranspose_of_norm_sub_one_lt`.
- **Model:** Leibniz product rule; limit of k-th powers; log as a one-variable integral.
- **Literature:** none opened (standard matrix calculus).
- **Sorries:** 0

### src/Lib/General/LinearAlgebra/Eigenvalues.lean  (chunk C011a)
- **Original exports:** power sums and charpoly, idempotent trace, adjacent-swap sorting, common eigenvectors, trace-identity transfer, Amitsur, diagonalisation, `sylvester_law_of_inertia`.
- **New exports:** same names, except REMOVED (unused elsewhere) `traceIdentityMultipliers`, `mk_mul_mem_traceIdentityMultipliers`, `zero_sub_mul_mem_traceIdentityMultipliers`. New: `eq_zero_of_forall_sum_mul_pow`, `New.exists_eigen_of_commute_finrank`, `det_one_sub_smul_map_C`, `card_positive_le`.
- **Model:** roots of charpoly; interpolation; splitting into generalised eigenspaces; truncated polynomials; dimension count.
- **Literature:** Amitsur 1980, Chenevier 2014 (both from memory).
- **Sorries:** 0

### src/Lib/General/Measure/FibreMeasure.lean  (chunk C012)
- **Original exports:** `lowerSemicontinuousAt_lintegral`, `le_of_setLIntegral_le`, `LeFibreMeasure` (.of_coordinates, .of_measurePreserving, .mono, .congr, .smul, .comp_homeomorph, .trans, .map_prod, .map) (namespace `New`)
- **New exports:** same names and statements; new `New.tendsto_slab_average`
- **Model:** fibre density = limit of slab mass / slab volume
- **Literature:** Weil, Acta Math. 113 (from memory); Nicolaescu, coarea notes https://www3.nd.edu/~lnicolae/Coarea.pdf (search result only)
- **Sorries:** 0

### src/Lib/General/Measure/IdempotentKernel.lean  (chunk C012)
- **Original exports:** `IsBoundedMeasurable` (+ lemmas), `sq_lintegral_le`, `MeasurePreserving.integral_integral_comp/.fubini`, skew-product Fubini lemmas, `integral_conv` family, `IsIdempotentKernel(.convolution_self)`
- **New exports:** same names and statements; new `New.kernelMatrix`, `kernelMatrix_mul_self`, `kernelMatrix_isHermitian`
- **Model:** idempotent kernel = projection matrix (finite) / integral kernel; Fubini written out
- **Literature:** none
- **Sorries:** 0

### src/Lib/General/Measure/HaarNormalisation.lean  (chunk C012)
- **Original exports:** `addHaar_eq_of_integral_eq_one`, `setIntegral_add_left_eq_self_of_mem`, `setIntegral_char`, `setIntegral_eq_finsum`, `lintegral_ofReal_eq_of_integral_eq`, `lintegral_const_mul_rpow_mul_exp_neg_mul_Ioi`, `HasGaussianIntegral` (+ instances, .pi), `lintegral_inv_add_rpow`
- **New exports:** same names and statements; new `measureReal_toZModPow_fibre`, `integral_padicInt_toZModPow`, `measurableSet_toZModPow_fibre`, `integral_gaussian_pi_eq_one`, `integral_gaussian_complex_pi_eq_one`, `eq_volume_of_gaussian`. Added import Mathlib.NumberTheory.Padics.RingHoms
- **Model:** volume fixed by Gaussian mass 1 (ℝⁿ, ℂⁿ) and residue classes mod p^k of volume p^{-k} (ℤ_p)
- **Literature:** Tate thesis (from memory); https://arxiv.org/pdf/1502.01789 (search result only)
- **Sorries:** 0

### src/Lib/General/Measure/IntegralOperators.lean  (chunk C012)
- **Original exports:** `measurePreserving_sigma/curry/flip`, `lintegral_rpow_neg_le…` family, `DiscreteSeries.integral_rpow_neg_le_of_measure_le`, `integrable_of_isCocompact`, `isCocompact_prod`, `lintegral_pi_prod`, `enorm_toReal_smul_le`, `integrable_toReal_smul`, `measurable_integral`, `IsL2Contraction(.prod,.of_comp_equiv,.pi_fin,.pi)`, `padTuple`, `unitOrOne(_val)`, `continuousAt_unitOrOne`
- **New exports:** same names and statements; new `schur_test_sum`, `exists_bound_of_int_periodic`
- **Model:** power tails by A∫_u^∞R^{-A-1} and Tonelli; integral operators with Fubini; periodic functions on a compact cube
- **Literature:** none (standard, from memory)
- **Sorries:** 0

### src/Lib/General/Measure/HaarModulus.lean  (chunk C012)
- **Original exports:** `unitsMapNonUnital`, `exists_GL_col_mem_of_span`, `measure_le_of_div_mem`/`_sub_mem`, `HasStableLifts`/`HasAddStableLifts` and push-forward lemmas, `inv_distribHaarChar_eq_relIndex_div`, `map_*_distribHaarChar*`, `genIndex` family, `inv_distribHaarChar_GL_eq_genIndex_det`, `IsIntMatrix.det_mem/.adjugate`, `one_le_genIndex`, `genIndex_star`, `submoduleIndex_colLattice_*`
- **New exports:** same names and statements (`unitsMapNonUnital_apply_val` now written by hand); new `measure_eq_relIndex_mul`
- **Model:** modulus = volume change factor, computed by coset counting and Smith normal form. Uses `IsValuationPair(.smith_normal_form)`, `intVectors`, `colLattice`, `colLattice_le`, `submoduleIndex`, `IsAdelic`, `isOpen_intVectors`, `mulVec_mem_intVectors_iff` from Lib/General/LinearAlgebra/IntegralLattices (C011, keep these names)
- **Literature:** Weil, Basic Number Theory ch. I (from memory); https://arxiv.org/pdf/2306.07110 (search result only)
- **Sorries:** 0

### src/Lib/General/Measure/QuadricDisintegration.lean  (chunk C012)
- **Original exports:** `Floors.TraceOne`, `Floors.Place`, `skewPart`, `hermitianMul`, `planeSumGram`, `Place.flatChart/quadricMeasure/IsDisintegration(.unique,.map)/skewUnitMul/form_flatChart/…`, `isDisintegration_quadricMeasure` and measure lemmas
- **New exports:** same names and statements; new `New.volume_normSq_lt`, `New.tendsto_sphere_shell`, `New.card_hyperbolic_quadric`
- **Model:** fibre measure = shell mass / shell volume in an explicit chart; real spheres and finite-ring counts alongside
- **Literature:** Weil, Acta Math. 113 (from memory); https://arxiv.org/pdf/1412.6218 (search result only)
- **Sorries:** 0

### src/Lib/General/NumberTheory/GaussValuation.lean  (chunk C013a)
- **Original exports:** ellVal rules (`ellVal_eq_top_iff` … `ellVal_prod`), `ellAddVal`, `splits_of_monic`, `exists_eval_eq_zero_of_monic`, `exists_ellVal_eq`, `isAlgClosed_residueField`, `gaussVal` and lemmas, `exists_forall_*`, root formulas, `exists_one_add_pow_eq`, `geom_sum_range_mul`, `le_ellVal_geom_sum`, root-of-unity valuations
- **New exports:** all the above, same statements; added `le_ellVal_sum_add`, `gaussVal_zero_poly`, `exists_first_min`, `pow_dvd_geom_sum_of_dvd`
- **Model:** Newton diagram in the plane; cyclotomic product for root-of-unity valuations
- **Literature:** Bosch–Güntzer–Remmert (from memory); K. Conrad, Gauss norm notes (search summary only)
- **Sorries:** 0

### src/Lib/General/NumberTheory/CoefficientInclusion.lean  (chunk C013a)
- **Original exports:** `CoeffRing.{toIntQpBar,coe_toIntQpBar,toIntQpBar_comp_inclusion,dvd_iff_ellVal_le,dvd_of_toIntQpBar_dvd,normLength_addVal_eval₂,eventually_exists_toIntQpBar_eq}`, `Selmer.pow_dvd_geom_sum`
- **New exports:** same names and statements
- **Model:** unit discs; divisor π^N of the geometric sum
- **Literature:** Serre, Local Fields, Ch. II (from memory)
- **Sorries:** 0

### src/Lib/General/NumberTheory/LargeResidueField.lean  (chunk C013a)
- **Original exports:** `norm_pow_natDegree_minpoly_le`, `addVal_ell_le_finrank`, `natDegree_minpoly_le_of_pow_eq_one`, `le_card_residueField_of_isPrimitiveRoot`, `exists_mul_add_one_lt_pow_sub_one`, `frequently_lt_card_residueField`
- **New exports:** same names and statements; added `prod_range_rotate_of_periodic`
- **Model:** rotation-invariant product over ζ^{ℓ^j}; residue count from ∏(1−ζ^i); limit of k/ℓ^k
- **Literature:** Serre, Local Fields, Ch. IV (from memory)
- **Sorries:** 0

### src/Lib/Analytic/ZeroSymmetry.lean  (chunk C014)
- **Original exports:** `New.prod_euler_factor_ne_zero`, `New.exists_isPrimitive_changeLevel_eq`, `New.gammaFactor_changeLevel`, `New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero`
- **New exports:** same four (same statements); added `New.norm_apply_prime_eq_one`, `New.completedLFunction_one_sub_eq_zero`
- **Model:** Euler factors compared by absolute value (|χ(p)|=1, |p^{-s}|=p^{-Re s}); reflection through the completed function Λ (Mellin transform of the theta series under t↦1/t; the Mellin derivation is in DirichletTheta, which imports this file, so the proportionality constant comes from Mathlib `completedLFunction_one_sub`)
- **Literature:** Davenport MNT §9, §12; Montgomery–Vaughan Cor. 10.3/10.8 (from memory, not opened)
- **Sorries:** 0

### src/Lib/Analytic/PolyaVinogradov.lean  (chunk C014)
- **Original exports:** `New.norm_gaussSum_of_isPrimitive`, `four_mul_le_norm_stdAddChar_sub_one`, `norm_sum_stdAddChar_pow_le`, `norm_sum_le_of_isPrimitive`, `card_divisors_le_two_mul_sqrt`, `apply_eq_sum_moebius_smul_of_changeLevel_eq`, `filter_dvd_Ioc_eq_image_mul`, `sum_eq_sum_divisors_of_changeLevel_eq`, `polya_vinogradov`
- **New exports:** same, except `four_mul_le_norm_stdAddChar_sub_one` REPLACED by `four_mul_min_le_norm_stdAddChar_sub_one` (4·min(x,1−x) ≤ ‖e(k/q)−1‖, Jordan); added `sum_stdAddChar_mul_sub`, `sum_norm_sq_fourier` (Parseval), `norm_apply_eq_ite`, `norm_inv_apply`, `sum_inv_Icc_le_one_add_log`, `sum_moebius_divisors`. `polya_vinogradov` and `norm_gaussSum_of_isPrimitive` have the original statements.
- **Model:** character = vector in ℂ^q, Fourier matrix, Parseval; geometric sums by Jordan's inequality; Möbius sieve over gcd(v, q/M)
- **Literature:** Pólya 1918, Vinogradov 1918; Davenport ch. 23; Montgomery–Vaughan Thm 9.18 (from memory, not opened)
- **Sorries:** 0

### src/Lib/Analytic/DirichletTheta.lean  (chunk C014)
- **Original exports:** `gaussianMonomial`, `gaussianTheta`, `thetaSeries`, `gaussianMellin`, `measurable_gaussianTheta`, `measurable_thetaSeries`, `mellinConvergent_and_differentiableAt`, `mellin_differentiableOn_and_bounded`, `norm_gaussianMonomial_le`, `summable_and_norm_gaussianTheta_le`, `norm_thetaSeries`, `norm_thetaSeries_le`, `integrableOn_norm_thetaSeries_div`, `cpow_smul_thetaSeries`, `mellin_thetaSeries_sub_half`, `mellin_pow_mul_comp_sq`, `gaussianMellin_eq`, `mellin_gaussianTheta`, `mellin_thetaSeries`, `norm_mul_moebius_le_one`, `mellin_thetaSeries_moebius`, `two_mul_gaussianTheta`, `poisson_summation_gaussianMonomial`, `gaussianMellin_differentiableOn_and_bdd`, `exists_pos_le_norm_gaussianMellin`, `hasSum_mul_gaussianMonomial_of_classes`, `hasSum_invDFT_mul_gaussianMonomial`, `gaussianTheta_poisson_summation`, `norm_thetaSeries_inv`, `norm_gaussianTheta_char_le`, `mellin_gaussianTheta_char`, `hasMellin_thetaSeries_char`, `image_inv_const_mul_Ioo`, `integral_norm_thetaSeries_div`
- **New exports:** all the same names with the same statements; added `mellin_exp_neg_pi_mul`
- **Model:** w(z)=z^j e^{-πz²}; Γ_j via Gamma-integral scaling; term-by-term Mellin; Poisson in residue classes via Hurwitz kernels; Fourier coefficients of χ = τ(χ)χ̄/q
- **Literature:** Davenport MNT ch. 9; Montgomery–Vaughan MNT I §10.1 (from memory, not opened); Mathlib HurwitzZetaEven/Odd
- **Sorries:** 4 — integrability of `u^{s-1}c(n)w(nu)`, summability of the norms of those integrals, sum/integral exchange (all in `mellin_gaussianTheta`), residue-class regrouping of ℤ-sums (`hasSum_mul_gaussianMonomial_of_classes`). Poisson summation is imported from Mathlib's kernels.

### src/Lib/Analytic/EntireLFunction.lean  (chunk C014)
- **Original exports:** `New.quadTwist_apply`, `quadTwist_ne_one`, `IsPolar`, `integrableOn_laplace_of_abs_le`, `laplace_pow`, `analyticAt_entireL`, `entireL_ne_zero`, `LSeriesHasSum_mul_vonMangoldt`, `tendsto_sub_mul_of_continuousAt`, `analyticOrderAt_entireL_ne_top`, `analyticOrderNatAt_entireL_eq_zero_iff`, `tendsto_sub_mul_logDeriv_entireL_analyticOrderNatAt`
- **New exports:** same names and statements; added `tendsto_sub_mul_deriv_div_analyticOrderNatAt` (general analytic f). NOTE: `New.Reduction.Zeros.PrimeError` defines its own `tendsto_sub_mul_deriv_div_order`; do not clash.
- **Model:** polar function = Laplace transform continuing meromorphically; log derivative residue = order of vanishing from f = (z−s)^n g; twist non-principal by CRT + idempotent values
- **Literature:** Davenport MNT ch. 11–12; Montgomery–Vaughan MNT I §1.1 (from memory, not opened)
- **Sorries:** 0 (the closing `field_simp` steps of `tendsto_sub_mul_deriv_div_analyticOrderNatAt` may need repair)

### src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean  (chunk C015)
- **Original exports:** `charMean`, `regularL` and their lemmas; `norm_regularL_le_linear`, `norm_regularL_le_sq`, `norm_deriv_regularL_le`, `norm_LSeries_char_le`, `norm_LSeries_le_mul_norm_regularL`, `norm_sum_char_sub_le`
- **New exports:** same names and statements; added `integral_cell_rpow`, `hasSum_cell_differences`, `partialCharSum`, `stepCell`, `stepTransform`, `regularL_eq_stepTransform`, `LSeries_eq_stepTransform`, `norm_LSeries_char_sub_one_le`, `norm_regularL_le_truncated`. Removed (no users elsewhere): `norm_mul_cpow_neg_add_one_le`, `integrableOn_mul_cpow_of_bounded`, `norm_integral_mul_cpow_le`, `differentiableAt_integral_mul_cpow`
- **Model:** area between the step function of character sums and the line κt, cut into unit cells; square-of-log bound by truncating after about 4e^{2l} cells (no three-lines theorem)
- **Literature:** Montgomery–Vaughan Thm 1.3, Lemma 10.15 (from memory)
- **Sorries:** 0

### src/Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion.lean  (chunk C015)
- **Original exports:** `eventually_le_norm_regularL`, `pow_three_le_mul_norm_regularL_pow`, `div_pow_le_norm_regularL`, `norm_logDeriv_regularL_le`, `norm_logDeriv_entireL_le`, `eventually_norm_logDeriv_entireL_le`
- **New exports:** same names and statements; added `hasDerivAt_log_normSq_LFunction`, `three_four_one_term_nonneg`, `one_le_norm_LSeries_three_four_one`
- **Model:** 3-4-1 as a decreasing function of σ (derivative termwise ≤ 0, limit 0); crossing Re s = 1 by a one-variable estimate on a horizontal segment
- **Literature:** Montgomery–Vaughan ch. 6, 11 (from memory); Elkies https://people.math.harvard.edu/~elkies/M229.22/free.pdf (search result)
- **Sorries:** 0

### src/Lib/Analytic/PrimeNumberTheorem/Tauberian.lean  (chunk C015)
- **Original exports:** `eventually_abs_le_inv_pow_of_transform` (only one used elsewhere), plus helper lemmas on Gamma-density means and Taylor coefficients
- **New exports:** `eventually_abs_le_inv_pow_of_transform` (same statement); `gaussKernel`, its exponential moments, mean absolute deviation and Fourier line integral; `abs_sub_le_of_unit_steps` (now with explicit R, L), `abs_gaussian_mean_sub_le`, `eventually_log_pow_le_and_pow_le_exp_sqrt` (bound is now exp √u). Removed: `iteratedDeriv_transform`, `integrableOn_and_integral_*`, `norm_taylorCoeff_*`, `norm_iteratedDeriv_dslope_le`, `one_sub_le_re_and_norm_le_of_mem_closedBall`
- **Model:** Gaussian smoothing, Fubini on Re z = 2, Cauchy's theorem on one rectangle, Lipschitz bound to unsmooth
- **Literature:** Montgomery–Vaughan §6.2 (from memory)
- **Sorries:** 0

### src/Lib/General/NumberTheory/EmbeddingsAndDifferent.lean  (chunk C013b)
- **Original exports:** `differentIdeal_eq_span_of_dvd`, `ne_zero_of_differentIdeal_eq_span`, `dvd_differentIdeal_of_mem_sq`, `Core.numInfPlaces`, `finrank_eq_two_mul_card_infinitePlace`, `rootDiscr_pos`, `abs_discr_eq_rootDiscr_pow`, maximal-real-subfield lemmas (fixed field, trace, norm, different, discriminant), `volÔ_eq`, `exists_mixedEquiv_maximalRealSubfield`, `Variety.conjugate_ne_self`/`prod_embeddings_eq_prod_pairs`/`roots_map_conjugate`.
- **New exports:** same names and statements. Removed: `pair_complexConj_eq_univ` (no users). New: `exists_skew_element`, `exists_coords_maximalRealSubfield` (x = a+bδ and its 2×2 matrix), `exists_basis_of_skew_unit` ((1,y) is an 𝓞E⁺-basis of 𝓞E), `det_fromBlocks_two_eq`. Keeps `import Lib.Adelic.Adeles.AdditiveCharacter` (not yet rewritten; supplies CMType, volÔ, HasPrimitiveRoot5040).
- **Model:** quadratic extension → 2×2 matrices; different → dual lattice; discriminant → block Gram determinant.
- **Literature:** K. Conrad, "The different ideal", https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf; MIT 18.785 lecture 12, https://math.mit.edu/classes/18.785/2025/LectureNotes12.pdf
- **Sorries:** 0

### src/Lib/General/NumberTheory/ImaginaryQuadraticField.lean  (chunk C013b)
- **Original exports:** `chiK`, `quadTwist`, `entireL`, `chowlaSelbergConst`, `PrimeSevenModEight`, `QuadField` (+ `sqrtNegD`, `betaK`, `sqrtNegDInt`, embeddings, CM instances), `different_eq_span_and_adjoin_betaK`, `FinPlace.*` residue-degree and splitting lemmas, `primeNorm`, `chiK_cases`, 2-adic order bound.
- **New exports:** all original names, same statements (`embOfPrimitiveRoot` now names the Gauss sum as the square root). New: `entireL_eq_LSeries`, `QuadField.coordBasis`/`exists_coords`/`leftMulMatrix_coords`/`trace_coords`/`norm_coords`/`exists_int_coords`/`coe_sqrtNegDInt`/`q_eq_iff_exists_int`/`legendreSym_neg_eq_chiK`, `FinPlace.eq_of_asIdeal_le`. Now also imports FrobeniusOrbits.
- **Model:** ℚ(√−d) → plane with multiplication matrices; 𝓞 → ℤ+ℤβ; splitting → roots of x²−x+(d+1)/4 mod p.
- **Literature:** K. Conrad, "The different ideal" (link above); Dedekind–Kummer (from memory).
- **Sorries:** 0

### src/Lib/General/NumberTheory/CMFields.lean  (chunk C013b)
- **Original exports:** `isCMField_of_forall_exists_conj`, `adjoinRoot_*`, `isCMField_adjoinRoot_of_forall_root_mul_star_eq`, `aeval_root_finAdele_*`, `adjoinRootAdelePowerBasis`, `IsFinAdelePresentation`, `adjoinRoot_cm_presentation`, `NumberField (AdjoinRoot P)`.
- **New exports:** same names and statements.
- **Model:** CM → real quadratic equation t²−(x+x̄)t+xx̄ and conjugates of generators; adeles of E[X]/(P) → coordinates on powers of the root. Still uses the adelic API (`adeleBasis`, `adeleMap_star`) of the not-yet-rewritten Lib/Adelic.
- **Literature:** Washington, Cyclotomic Fields (from memory); Wikipedia "CM-field".
- **Sorries:** 0

### src/Lib/General/NumberTheory/FrobeniusOrbits.lean  (chunk C013b)
- **Original exports:** `DiscreteSeries.zpow_sum_of_ne_zero`, `card_selfAdjoint`, `two_notMem_of_star_eq`, `exists_sq_eq_q_of_star_eq`, `finite_prime_q_star_eq`, `HasPrimitiveRoot5040.isSplit_of_two_mem`/`exists_sq_eq_q_of_inert`, `isSplit_of_q_prime`, `pow_pred_eq_one_iff`, `algebraMap_pow_card_pred_eq_one`, `root_pow_card_pow_eq_self_iff`/`_iff_modEq`, `aroots_eq_frobenius_orbit`, `aroots_pow_eq_frobenius_orbit`, `exists_pow_card_pow_eq_of_root`, `sum_eq_add_sum_units`.
- **New exports:** same names and statements (ranges are written `Multiset.range`). New: `New.forall_pow_pow_eq_iff_dvd`, `New.frobeniusAlgHom_pow_apply`.
- **Model:** Frobenius as a cycle; orbit lengths by root counting.
- **Literature:** Lidl–Niederreiter, Finite Fields (from memory).
- **Sorries:** 0

### src/Lib/General/NumberTheory/SUnitsAndClassNumber.lean  (chunk C013b)
- **Original exports:** `exists_ideal_pow_eq_span_singleton`, `ThetaTori.exists_pow_eq_span_inv_lt`, `conj_quadGen`, `CMLattice.quadGen_mem_quadInt`, `conj_mem_quadInt`, `exists_valuation_eq_exp_mul`, `SUnit.dirichlet_unit_theorem`, `eq_zero_of_forall_norm_lt_one`, `minkowski_bound_le_two_pow_mul_discr`, `classNumber_le`.
- **New exports:** same names and statements. New: `New.exists_unit_near` (covering radius of the unit lattice), `New.exists_uniformiser_pow`. Imports kept (`Lib.CM.Sigma.Basic` for quadGen/quadInt, `Lib.ClassField.Places.Ideles` for transitive users; its idele lemmas are no longer used here).
- **Model:** unit lattice covering radius; valuation vectors in ℤ^S; class number by counting points in a box.
- **Literature:** Neukirch, Algebraic Number Theory, Ch. I (from memory).
- **Sorries:** 0

### src/Lib/Weil/DualPair/Kronecker.lean  (chunk Q006)
- **Original exports:** `New.kroneckerGL`, `New.U.kroneckerHom`, `New.map_kronecker`
- **New exports:** same names and statements. New: `New.vecEntries`, `New.kronecker_mulVec_vecEntries`, `New.trace_kronecker_eq`, `New.det_kronecker_eq`, `New.inv_mul_gramInv_mul_conjTranspose`, `New.U.kroneckerHom_mulVec_vecEntries`
- **Model:** linear maps on matrices → vector of entries and explicit Kronecker matrices
- **Literature:** none
- **Sorries:** 0

### src/Lib/Analytic/DirichletTheta.lean  (chunk C014, revision 2)
- **Original exports:** unchanged list (see earlier entry).
- **New exports:** same names and statements; `image_inv_const_mul_Ioo` is replaced by `image_inv_const_mul_Ioi` (image of `(r,∞)` onto `(0,r)`); used only inside the file.
- **Model:** as before. Nine proofs flagged as copied were re-argued: `mellin_pow_mul_comp_sq` (`integral_comp_rpow_Ioi`), `mellin_thetaSeries_moebius` (`eq_div_iff`), `two_mul_gaussianTheta` (split ℤ = ℕ ⊔ (−ℕ−1)), `hasSum_invDFT_mul_gaussianMonomial` (weighted `hasSum_sum`), `norm_thetaSeries_inv` (explicit constants), `mellin_gaussianTheta_char` (zero of the difference), `hasMellin_thetaSeries_char`, the folding lemma (direction reversed).
- **Literature:** unchanged.
- **Sorries:** 6 (the three exchange steps of `mellin_gaussianTheta`, the `cpow` identity in `mellin_pow_mul_comp_sq`, two bookkeeping steps in `hasSum_mul_gaussianMonomial_of_classes`).

### src/Lib/Analytic/EntireLFunction.lean  (chunk C014, revision 2)
- **New exports:** as before, plus `integrableOn_pow_mul_exp_neg`. `laplace_pow` re-proved by induction and integration by parts; `quadTwist_apply` re-proved by cases on coprimality.
- **Sorries:** 1 (decay of `t^(k+1) e^{-st}` at infinity in `laplace_pow`).

### src/Lib/Analytic/Landau.lean  (chunk C014)
- **Original exports:** `mem_integrableExpSet_of_summable_taylor`, `exists_mul_exp_le`, `exists_measure_laplace_eq`, `eventuallyEq_of_eq_far_right`, `exists_Ioi_subset_integrableExpSet_of_analyticAt`, `exists_Ioi_subset_integrableExpSet`, `IsPolar.landau` (only `IsPolar.landau` is used elsewhere: `Criterion` has its own copy)
- **New exports:** `IsPolar.landau` (same statement); `expTerm`, `hasSum_expTerm`, `lintegral_exp_neg_eq_tsum`, `mem_integrableExpSet_of_summable_moments`, `taylor_term_eq`, `mem_integrableExpSet_of_holomorphic_disc`, `eventuallyEq_of_eq_on_far_right`, `residue_eq_zero_of_nonneg`, `exists_holomorphic_extension`, `exists_Ioi_subset_integrableExpSet` (now needs `∀ᵐ v ∂μ, 0 ≤ v` instead of `X ≤ 0`), `exists_mul_exp_le` (new signature, threshold `V`), `exists_measure_with_transform` (replaces `exists_measure_laplace_eq`). Removed: `mem_integrableExpSet_of_summable_taylor`, `exists_Ioi_subset_integrableExpSet_of_analyticAt`, `exists_measure_laplace_eq`.
- **Model:** positive measure on `[0,∞)`; `e^{-σv}` expanded around `c` with nonnegative terms; Tonelli in `[0,∞]`; moments = Taylor coefficients.
- **Literature:** Widder 1941; Montgomery–Vaughan MNT I Lemma 15.1 (from memory).
- **Sorries:** 1 (regrouping in `taylor_term_eq`).

### src/Lib/Analytic/QuadraticTwist.lean  (chunk C014)
- **Original exports:** `thetaTailIntegral`, `mollifier`, `three_lines_bound_of_LFunction_eq_zero`, `eventually_rpow_lt_thetaTailIntegral`, `norm_jacobiSym_le_one`, `exists_dirichletCharacter_eq_jacobiSym`, `norm_sum_jacobiSym_le`, `sum_sq_thetaSeries_jacobiSym_le`, `sum_thetaTailIntegral_le`, `legendreSym_eq_jacobiSym_ordCompl`, `isPrimitive_quadTwist`, `IsPrimeWithTwistZero`, `exists_card_zero_quadTwist_le`, `IsBadPrime`, `zero_density_quadTwist`, `exists_entireL_quadTwist_ne_zero` (the last is used by `New.Reduction.Zeros.Criterion`)
- **New exports:** all of these with the same statements, except `exists_dirichletCharacter_eq_jacobiSym` (now `jacobiChar` with `jacobiChar_apply`, `jacobiChar_ne_one`; the existence statement is a one-line corollary not yet stated), `dirichletCharacter_jacobiSym_ne_one` (replaced by `jacobiChar_ne_one`). New helper lemmas: `rpow_interp_le`, `norm_gaussianTheta_le_of_gt`, `summable_log_div_of_count_le`. In `exists_entireL_quadTwist_ne_zero` the type `Primes` is written `Nat.Primes`.
- **Model:** theta series as Mellin transforms; mean over the twist parameter as Gram matrix `G_{n,m} = ∑_v (−v/(nm)°)` of explicit vectors; Gauss sum via Pólya–Vinogradov; dyadic blocks for the final divergence argument.
- **Literature:** Jutila 1975; Heath-Brown 1995; Mathlib three-lines theorem (from memory).
- **Sorries:** 30 lines containing `sorry` (see paper).

### src/Lib/Analytic/Primes.lean  (chunk C014)
- **Original exports:** `New.le_totient_mul_log` (used by `New/Spanning/MainTerm/BadTypes` in the original), `New.exists_prime_modEq_one_log_mem` (used by `New.Reduction.Data.Existence`), plus helpers
- **New exports:** `le_totient_mul_log`, `exists_prime_modEq_one_log_mem` (same statements); `prod_one_sub_inv_ge` (replaces `div_add_card_le_prod_one_sub_inv`, removed), `exists_sq_eq_of_sub_one_mem`, and the original helpers under the same names with the same statements
- **Model:** Newman's method on the tail of the nonnegative series `∑ Λ(n)[n ≡ 1 (q)] n^{-1-z}`; characters of square 1 reduce to modulus `M²`
- **Literature:** Newman GTM 177 Ch. VII; Montgomery–Vaughan Cor. 11.19 (from memory).
- **Sorries:** 7 (see paper).

### src/Lib/Adelic/QuotientMeasure/Basic.lean  (chunk Q001)
- **Original exports:** `Subgroup.IsCocompact`, `FixesLeft`, `quotMeasure`; `New.IsCutoff`, `chosenCutoff`, `orbitMeasure`, `HasCutoff` and all original lemmas about them (same names and statements, additive versions included), `cosetProdEquiv`, `hasCutoff_of_proper`, `hasCutoff_count`, `quotMeasure_bot`, `integral_quotMeasure_tsum`, `isMulRightInvariant_of_finite_covolume`, `isFiniteMeasure_quotMeasure_of_cocompact`, `exists_eq_smul_haar`, `IsContPeriodic`, `quotMean` (+ lemmas), `quotMean_quotMean`, `quotMean_comp`, `average_quotMeasure_eq_quotMean`, `quotMean_tsum_eq_integral`
- **New exports:** `New.IsTile`, `isTile_of_existsUnique`, `existsUnique_of_isTile`, `exists_tile`, `exists_quotMeasure_eq_restrict` (additive `exists_addQuotMeasure_eq_restrict`), `lintegral_eq_tsum_tile`, `integral_eq_tsum_tile`, `setLIntegral_tile_eq`, `setIntegral_tile_eq`, `identDistrib_restrict_tile`, `measure_tile_ne_zero`, `lintegral_cutoff_unfold`, `IsContPeriodic.continuous_out_add`, `quotMean_average_translates`, `continuous_integral_of_compactSpace`, `intLattice`, `unitBox`, `existsUnique_vadd_mem_unitBox`, `integral_eq_tsum_unitBox`
- **Model:** quotient integral = integral over a fundamental domain; `chosenCutoff` is now a `def`: indicator of a domain when one exists, else an epsilon weight. `quotMean` definition unchanged. `quotMean_quotMean` keeps its `SecondCountableTopology A` argument, unused.
- **Literature:** Bourbaki Intégration VII; Kallenberg 2007 (both from memory)
- **Sorries:** 0

### src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean  (chunk Q001)
- **Original exports:** `New.exists_integral_comp_quotMeasure_eq_smul`, `integral_quotMeasure_stages`, `cosetMeasure`, `integral_quotMeasure_eq_integral_cosetMeasure` (+ `_prod`), `dense_eq_zero_…`, `eq_zero_…`, `dense_re_eq_zero_of_integral_cosetMeasure_eq_zero`, `integral_integral_quotMeasure_translate`, `Exchange.exists_integral_stages_eq_mul`, `integral_quotMeasure_eq_zero_of_mean`, `_of_twist` (same statements)
- **New exports:** none
- **Model:** strips and translates of fundamental domains
- **Literature:** none
- **Sorries:** 0

### src/Lib/Adelic/QuotientMeasure/IwasawaUnfolding.lean  (chunk Q001)
- **Original exports:** orbit/block unfolding lemmas, `hasSum_integral_of_lintegral_tsum_lt_top`, `integrable_tsum_of_lintegral_lt_top`, `fixesLeft_map_stabilizer`, `integral_tsum_orbit*`, `lintegral_iwasawa`, `integral_quotMeasure_iwasawa` and helpers (same statements). Removed (no users outside the original file): `tsum_cutoff_smul_mem_eq_one`, `tsum_cutoff_smul_mem_block`
- **New exports:** `New.existsUnique_smul_mem_block`
- **Model:** fundamental domains for `Γ` and `S`; Iwasawa as polar-coordinate change of variables
- **Literature:** none consulted
- **Sorries:** 0

### src/Lib/Weil/Construction/HeisenbergModel.lean  (chunk Q006)
- **Original exports:** `New.Heisenberg` (fields `β,add_left,add_right,self_eq_one,norm_eq_one,cont`), `Rep`, class `IsVacuum`, `MultiplierAction`, `beta_*`, `Rep.moveBy/integrated`, `IsVacuum.Model/modelSubmodule/toL1/heisenbergRep/heisenbergOp/vacElem/valueAt/kernelIntegral/modelInner`, `integrated_eq_smul`, `hom_ext`, `map_eq_integral`, `exists_lift`, Schur (`eq_smul_one_of_commute`, `form_eq_mul_modelInner`, `integral_form_eq_mul_modelInner`), completeness
- **New exports:** all names and statements kept. CHANGED definitions: Model norm is `∫‖v‖` directly (`IsVacuum.l1Norm`; `norm_eq_integral_norm` is `rfl`); `modelInner` is the explicit integral. New: `IsVacuum.twistedShift`, `norm_twistedShift`, `continuous_twistedShift`, `integral_vac_mul_beta_mul_vac`, `integrated_translate_vacElem`, `heisenbergOp_neg_cancel`; namespace `New.HeisenbergRn` (`datum`, `vac`, `isVacuum`, `translate`, `modulate`, `translate_modulate`, `Triple` group, `Triple.act`, `Triple.act_mul`)
- **Model:** functions on W with twisted translations; reproducing space of a Gaussian-like vacuum; ℝⁿ translations/modulations and Heisenberg triples
- **Literature:** Weil 1964 and Folland 1989 (from memory); Woit, Heisenberg notes, https://www.math.columbia.edu/~woit/LieGroups-2023/heisenberg.pdf (search result only)
- **Sorries:** 2, both in `New.HeisenbergRn.isVacuum` (Gaussian convolution identity; integrability). Nothing downstream uses it

### src/Lib/Weil/Construction/WeilOperators.lean  (chunk Q006)
- **Original exports:** `IsVacuum.weilOp/weilRep/cocycleRadical`, composition and unitarity lemmas, `OrthogonalSum` (+ `tmul`, `Rep.left/right`, `weilRep_tmul`, `integrated_tmul`, `exists_restriction`), `wiener_bound`, `IsVacuum.transport` and change-of-variables lemmas
- **New exports:** all names and statements kept. New: `MultiplierAction.integral_comp_smul`, `IsVacuum.sigmaFinite_of_vacuum`, `weilOp_apply_eq_integral`, `weilOp_apply_zero`, `weilOp_heisenbergOp`, `weilOp_inv_weilOp`, `weilOp_inv_weilOp_vacElem_zero`, `modelInner_weilOp_eq_integral`, `modelInner_weilOp_right`
- **Model:** Weil operators as explicit kernel integrals; cocycle by changes of variable and Fubini
- **Literature:** Weil 1964, Lion–Vergne 1980, Kudla's notes (all from memory)
- **Sorries:** 0

### src/Lib/Adelic/Hecke/Basic.lean  (chunk Q002)
- **Original exports:** `rightRegular`, `levelSpace`, `heckeFun`, `heckeCoset`, `classAut`, `DoubleCosets`, `classSum`, `HasFiniteCosets`, `IsHeckeFunction` and their lemmas, volume identities
- **New exports:** all same names and statements; new `New.cosetIntegral` (sum over `G ⧸ K`), `cosetIntegral_eq_sum`, `cosetIntegral_translate`, `cosetIntegral_comp`, `apply_out_mk`, `smul_apply_mul_right`, `finite_support_smul`, `heckeFun_apply`
- **Model:** integral with vol K = 1 = finite sum over cosets; Hecke operator = that integral of `f g • π g v`
- **Literature:** Shimura 1971 ch. 3, Gross 1999 (from memory); Greenberg–Voight arXiv 1209.2460 (search result)
- **Sorries:** 0

### src/Lib/Cohomology/Etale/Basic.lean  (chunk Q010)
- **Original exports:** `H`, `H.map/push`, `freeAb`, `reprBy`, `pointMap`, `cech`, `sigma`, `fibreProd`, `Comparison`, `IsCohomEquiv`, `IsCohomDense`, `IsTest`, `TestRing`, `locConstCoeff`, `HasPartitions`, `abCoker`, `relFreeAb`, `algPoints`, `CongruenceRelation`, `IsGaloisCovering`
- **New exports:** same names; see DEFINITIONS.md (chunk Q010 section). New: `CochainCx`, `Coch`, `cochD`, `resCx`, `IsShortExact`, `H.delta`, `H.deltaSource`, `H.restrict`, `H.comp`, `H.pointClass`, `StepFn`, `SpaceOver`. Removed: `HasAbFunctorExt`, `H.mapExactFunctor_*` (general exact functors), `IsExactFunctor` (now in BijectiveComparisons), `IsGrothendieckAbelian`/`Projective` instances, `specAlg`, `pointsToBase`, `locallyConstant_mem_of_indicator` (now `StepFn.mem_of_indicator`), `toArrowFunctor`, `freeAb.homEquiv`. `H.homReprEquiv` is `homReprEquiv` (argument order `A F`). `IsTangentPoly` uses a matrix on `k^d`.
- **Ext lemmas later files used and their replacements:** `x.comp hS.extClass` -> `H.delta hS N n x`; `hS.extClass.comp x` (source) -> `H.deltaSource hS F n x`; `Ext.mk₀` -> `H.mk₀`; `x.comp y` -> `H.comp x q G y`; `mapExactFunctor (restrictAlong φ)` -> `H.restrict φ n`; `covariant_sequence_exact*`/`contravariant_sequence_exact*` -> fields of `LongExactSeq.covariant/contravariant`; `mapExactFunctor Φ` for other exact Φ (Lib/PadicComparison/HodgeTate/ExtCocycles, Map): not provided.
- **Model:** Ext -> explicit cochains on strings of test maps, cone of the free presentation; locally constant functions -> group-like elements of `A[Λ]`; scheme over R -> rule of points over `h_R`.
- **Literature:** Weibel ch. 1, 8; Baues–Wirsching 1985 (from memory).
- **Sorries:** 61 lines; mainly long exact sequence chases, `bijective_cochToRes`, `bijective_resToKer`, vanishing for representable/coinduced rules, projectivity of subgroups of free groups, step-function identities, routine linearity goals.

### src/Lib/Cohomology/Etale/BijectiveComparisons.lean  (chunk Q010)
- **Original exports:** `witnessed`, `cocycleClass`, `IsClosedClass`, `Devissage`, `cech_descent_step`, `IsCover`, `Comparison.IsBijective`, `isBijective_of_fibres`, `IsUnivPoint`, `HasUniversalPoints`, `isBijective_of_adj`
- **New exports:** same names, plus `LongExactSeq.contravariant/covariant`, `Comparison.pull_hom_contravariant`, `isCohomEquiv_iff_subsingleton`, `isCohomEquiv_quotient_of_acyclic`, `H.sigma_bijective`, `H.pi_bijective`, `exists_acyclic_cover`, `IsExactFunctor`, `restrictAlong`, `IsPointPullback`, `cech.tail`. Removed: `witnessed.map_cocycleClass`, `exists_map_extClass_comp` (used by Lib/Cohomology/Hodge/GrothendieckSymbol), `H.subsingleton_of_id_eq_zero` (now `H.subsingleton_of_subsingleton`), `pointMap_id_bijective_of_fullyFaithful`, `Comparison.pull_hom_covariant`.
- **Model:** short exactness at each object; pull-back squares on points.
- **Literature:** Godement; Stacks 01ED (from memory).
- **Sorries:** 16 lines; including `cech_descent_step`, `bijectiveUpTo_of_cech_pred`, `isBijective_of_fibres`, `isBijective_reprBy_iff`, `pull_cocycleClass`.

### src/Lib/Cohomology/Etale/DenseSubfunctors.lean  (chunk Q010)
- **Original exports:** `mayer_vietoris_shortExact`, `IsCohomDense.*`, `IsClosedClass.freeAb_iSup/comap`, `relationLocus`, `HasPartitions.*`, `H.map_map`, `hasPartitions_locConstCoeff`
- **New exports:** same names; Mayer–Vietoris is `IsShortExact (mvLeft U V) (mvRight U V)` with `prodAb`; `isCohomEquiv_iff_range` takes injectivity on points instead of `Mono`.
- **Model:** pairs of rules, idempotents.
- **Literature:** Stacks 00EC (from memory).
- **Sorries:** 12 lines; including Mayer–Vietoris exactness, `IsCohomDense.isCohomEquiv`, `trans`, partition density, Zariski descent.

### src/Lib/Adelic/Hecke/ClassSums.lean  (chunk Q002)
- **Original exports:** `rightStabilizer`, `classIntegral`, `HasFiniteType`, `smoothInvariants`, class-sum lemmas (change of level, linearity, positivity, orbit unfolding `classSum_card_orbit`), `smoothFunctions`, `IsUnitary`, `IsSmoothRep`, `compactMean` + lemmas, `sum_mul_out`
- **New exports:** all same names and statements; new `sum_inv_eq_card_div_of_orbits`, `sum_inv_card_classAut_fibre`, `classSum_mk_eq_relIndex_smul`, `classSum_comp_mul_right`, `classSum_eq_sum`, `mk_out_of_le`, `cosetMean`, `meanLevel`, `compactMean_eq_cosetMean`
- **Model:** class sum = orbit count weighted by 1/#stabiliser (mass formula); compactMean = average over cosets of a finite-index level (NEW definition)
- **Literature:** Shimura 1971, Gross 1999, Serre Trees (from memory); Greenberg–Voight arXiv 1209.2460 (search result)
- **Sorries:** 0

### src/Lib/GLn/SchurModule/Basic.lean  (chunk Q019)
- **Original exports:** `nabla`, `jet`, `fockPairing`, `minor`, `tableauPoly`, `IsTableauBasis`, `nablaBasis`, `rowSubst`, `linSubst`, `schur`, `weylKernel`, `weylGram`, `weylEval`, `toPoly`, ... — objects of the Schur module theory and their basic lemmas
- **New exports:** same names and statements; `nabla` is now a `Submodule` with an explicit carrier (`mem_nabla` is `Iff.rfl`), `jet` is `LinearMap.mk₂` of the coefficient sum (`jet_eq_sum` is `rfl`)
- **Model:** shear/stretch identity over all algebras; coefficient inner product with adjoint = transpose (chain rule)
- **Literature:** arXiv 2403.10400, 2403.10584 (search results only)
- **Sorries:** 0

### src/Lib/GLn/SchurModule/MinorBasis.lean  (chunk Q019)
- **Original exports:** `HasLeadingTerm` API, `rowExpansion`, `interlacing`, `exists_bordering`, `alternant_succ`, `IsStdMinorFamily`, `exists_isStdMinorFamily`, ... — the basis by products of minors, one row at a time
- **New exports:** same names and statements
- **Model:** leading terms in one row; interlacing bound = degree in one column shear; triangular independence
- **Literature:** De Concini–Eisenbud–Procesi 1980, Doubilet–Rota–Stein (from memory); arXiv math/0506088, 1210.8206 (search results only)
- **Sorries:** 0

### src/Lib/GLn/SchurModule/SchurMatrix.lean  (chunk Q019)
- **Original exports:** `linearIndependent_nablaBasis`, `range_nablaCombination`, `schur_*`, `weyl_character`, `weylRep`, `isRegular_detPow`, `continuous_schur`, ... — the Schur matrix and its properties
- **New exports:** same names and statements
- **Model:** matrix of f(y) -> f(zy); diagonal case by eigenvalues and trace; integer left inverse for integrality
- **Literature:** Green LNM 830 (from memory); Akin–Buchsbaum–Weyman 1982 (search result only)
- **Sorries:** 0

### src/Lib/GLn/SchurModule/TensorModel.lean  (chunk Q019)
- **Original exports:** `ColumnFilling`, `fillingPoly`, `minorsMatrix`, `fillingMatrix`, `fillingMatrixOver_mul_schur`, `exists_fillingMatrix_leftInverse`, `range_fillingMatrixOver_eq_span`, ... — the Weyl module inside tensors
- **New exports:** same names and statements
- **Model:** one integer matrix with explicit left inverse (minors of the identity); Cauchy–Binet per column
- **Literature:** Cauchy–Binet (from memory); Akin–Buchsbaum–Weyman 1982 (search result only)
- **Sorries:** 0

### src/Lib/Cohomology/Etale/{Basic, BijectiveComparisons, DenseSubfunctors}.lean  (chunk Q010b, interface repair)
- **Original exports restored:** `mapExactFunctor` for all exact functors (with `mk₀`, `δ`, product, naturality, identity, composition), laws of the Yoneda product, `extClass`, `map_cocycleClass`, `exists_map_extClass_comp`, `pull_hom_covariant`, `subsingleton_of_id_eq_zero`, `pointMap_id_bijective_of_fullyFaithful`, `freeAb.homEquiv`, `toArrowFunctor`, `pointsToBase`, `specAlg`, `fst_surjective_and_kerIdeal_sq_eq_bot`, `locallyConstant_mem_of_indicator`. See the Q010b list in DEFINITIONS.md.
- **New exports:** `H.yoneda`, `H.push_delta`, `H.restrict_delta`, `H.deltaSource_eq`, `coindMap`, `algPointsEquiv`. `IsExactFunctor`, `restrictAlong`, `prodAb` moved to Basic.
- **Fix:** `Cogen` was not injective (double character group), which made `H.subsingleton_coind` false and `H.comp` rest on a false surjectivity; redefined as maps `CharacterModule M → ℚ/ℤ`. Correction to the Q010 entry: `hS.extClass.comp x` (source) is `(-1)^(n+1) • H.deltaSource hS F n x`.
- **Also proved:** `pull_cocycleClass`, `pull_hom_contravariant.comm_delta`, `H.map_id`, `H.map_comp`, `H.push_mk₀`, `H.map_mk₀`, additivity of `pushHom`, the module axioms, three facts on `coindUnit`.
- **Model:** exact functor on classes = dimension shifting along the coinduced sequence (restriction also has its cochain formula).
- **Literature:** Stacks 010P; Martsinkovsky–Russell arXiv 1701.00268 (both seen as search summaries only).
- **Sorries:** Basic 52 (was 62), BijectiveComparisons 14 (was 16), DenseSubfunctors 12 (was 12). New: `H.deltaSource_eq` (sign formula, derived by hand in degree 0), `H.delta_delta_anticomm`.

### src/Lib/Adelic/Adeles/Basic.lean  (chunk Q002)
- **Original exports:** 𝔸f, Ô, FinPlace, LocField, LocInt, ResField, toAdele, adeleMap, idem, density, StarRing instances, adeleCombination, adeleBasis, mem_range_finAdeleIncl_iff and their lemmas.
- **New exports:** all original names with the same statements; new helpers v_natCast_le_one, v_q_le, exists_exp_neg_subset, exists_natCast_mul_mem_of_mem_nhds, hasBasis_nhds_zero_finAdele, subset_of_forall_coords, exists_natCast_mul_coord_mem_Ô, sum_adeleMap_mem_range.
- **Model:** adeles as coordinate vectors (Mathlib types kept); basis N·Ô of neighbourhoods of 0; base change as change of coordinates with bounded inverse; descent by trace averaging.
- **Literature:** Sutherland 18.785 lecture 25; Cassels "Global fields"; Weil, Basic Number Theory ch. IV.
- **Sorries:** 0 (not compiled).

### src/Lib/Adelic/Adeles/AdditiveCharacter.lean  (chunk Q003)
- **Original exports:** `exists_fundDomain_prod`, `fourierChar_eq_one_iff`, `volÔ`, `ψf`, `stdAddChar`, `volume` on LocField/𝔸f, `ratAdeles`, `ratVectors`, `ratMatrices`, `HasFundDomain`, `IsCovolOneLattice` and their lemmas
- **New exports:** all same names and statements. `ψf` is now `𝐞 (tr (ratPart x))`; `stdAddChar` a product of two AddChars (`infPhase`). New: `ratPart`, `sub_ratPart_mem`, `ψf_eq_of_sub_mem`, `fourierChar_trace_eq_of_sub_mem`, `infPhase`, `compactÔ`, `HasFundDomain.injective`, `HasFundDomain.finite_setOf_mem`
- **Model:** rational-plus-integral decomposition; half-open parallelepiped times Ô; packing count
- **Literature:** Sutherland 18.785 lecture 25; Tate thesis (memory)
- **Sorries:** 0 (not compiled)

### src/Lib/Adelic/Unitary/Defs.lean  (chunk Q003)
- **Original exports:** `singleGL`, `Gf`, `stdLevel`, `GInf`, `G`, `stdForm`, `localLevel`, `ofSplitPlace`, `IsLevel`, `mkAdelicGL`, `G.toUnitary`, `adeleMatrix`, `Space` (+ `ratEmbed`, `embFin`, `Γ`, `Γf`, `baseLattice`), `stdSpace`, `mass`, topology of `intGL`/`congruenceGL`
- **New exports:** all same names and statements. New: `placeMatrix` (+ component lemmas), `commute_singleGL_star_singleGL`, `mem_U_one_iff_star_mul`, `stdForm_map_evalInf`, `stdForm_map_snd`, `stdForm_one`
- **Model:** matrices determined by components; Gram-matrix conditions; entry conditions
- **Literature:** Platonov–Rapinchuk ch. 5, Gross 1999 (both from memory)
- **Sorries:** 0 (not compiled)

### src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean  (chunk Q032)
- **Original exports:** `New.exists_expU_eq_maxCompactU`, `exists_eq_expU_mul_expU`, `lowerMask`, `lowerLiePart(_mem_unitaryLie)`, `exists_borel_chart`, `hasFDerivAt_of_rays`, `exists_analytic_path`, `IsHolOfWeight.continuous/apply_mul_diagTorus/circle_mean_weightMinors/integral_mul_conj_weightMinors`, `isHolOfWeight_weightMinors`, `IsBorelMatrix.exists_eq_diagonal_exp`, `HCParam.IsKHighest.*`, `IsCircleFactorization`, `eventually_exists_isCircleFactorization`, `circle_mean_of_isCircleFactorization`, `kTypeNormSq_pos`
- **New exports:** all same names and statements; no definition changed. Only additions are private helpers.
- **Model:** frames with Gram matrix diag ε; logarithm via Cayley transform and orthonormal eigenbasis; triangular elements of the group by column orthogonality; circle means by Cauchy's formula
- **Literature:** Koranyi, A simplified approach to the holomorphic discrete series, https://arxiv.org/abs/2312.16350 (search result only)
- **Sorries:** 0

### src/Lib/DiscreteSeries/FlenstedJensen/FlagDensities.lean  (chunk Q032)
- **Original exports:** `New.openOrbit`, `IsFlagDensity`, `lintegral_openOrbit_le`, `abs_det_lowerLiePart`, `integral_*_of_density`, `signBlocks*`, `PosIndex`, `NegIndex`, `twoRho_subtype` and helpers
- **New exports:** all same names and statements; no definition changed. Only additions are private helpers.
- **Model:** frames times triangular matrices; explicit Jacobian matrix in entry coordinates ordered by distance from the diagonal; change of variables in ℝ^(n²) through the Cayley chart; Fubini on U(p)×U(q)
- **Literature:** Knapp 1986 (from memory); Barchini–Gindikin–Wong (search result only)
- **Sorries:** 0

### src/New/Spanning/MainTerm/SieveSystem.lean  (chunk Q080)
- **Original exports:** `dampedPower`, `headWeight`, `headWeight_nonneg`, `SieveSystem` (fields psi_zero, integrable_and_integral_update, posSemidef, continuous, norm_bot_le, norm_le_of_isUnit_sub), `norm_prod_mul_le_prod_mul`, `posSemidef_prod_mul`, `headAt`, `SieveSystem.{integrable_mul_update, integrable_update, integral_update, norm_integral_mul_update_le, pi, integrable_sum_update, integral_sum_update, norm_integral_mul_sum_update_le, integrable_and_integral_sum_update, sum_nonneg, lowerSemicontinuousAt_sum, sum_nonneg_and_lowerSemicontinuousAt}`
- **New exports:** all kept with the same definitions and statements. New: `dampedPower_nonneg`, `dampedPower_le_pow`, `headWeight_succ`, `posSemidef_mul_entrywise`, `integrable_and_integral_prod_mul_snd`, `headAt_update`, `continuous_headAt`, `sum_entries_nonneg_of_posSemidef`, `lowerSemicontinuousAt_lintegral_of_aemeasurable`
- **Model:** chain of kernels = iterated integrals; products = product integrals (Fubini); entrywise product of kernels = square-root Gram expansion; positivity = quadratic form at (1,…,1); lower semicontinuity = Fatou along sequences
- **Literature:** Schur product theorem, https://en.wikipedia.org/wiki/Schur_product_theorem (search result only); Fubini, Fatou (from memory)
- **Sorries:** 0 (not compiled)

### src/Lib/Adelic/Adeles/StrongApproximation.lean  (chunk Q003)
- **Original exports:** `Space.discreteTopology_Gamma`, `Space.coe_embFin`, `forall_ψf_mul_eq_one_iff`, `trace_eq_sum_Φ`, `stdAddChar_toAdele`, `isDualFamily_ratAdeles/ratMatrices`, `strong_approximation`, `denseRange_Φ`, `Exchange.denseRange_rat_matrix_add`, `IsDualFamily.sum_le_of_fourier`, `selfAdjointCodifferent` (+ volume) and their lemmas
- **New exports:** all same names and statements; new `exists_toAdele_eq_add_single` (nonzero λ ∈ E small except at w)
- **Model:** dual lattice; dual basis; pigeonhole in the box for strong approximation; Fourier series on 𝔸/E and tiling
- **Literature:** Cassels ch. II §15, Tate thesis (memory); Sutherland lecture 25
- **Sorries:** 0 (not compiled)

### src/Lib/ClassField/Places/GaloisDefs.lean  (chunk Q004)
- **Original exports:** `Ω`, `ClosurePlace`, `IsComplexConj`, `DiscreteUnits`, `IsProGalois`, `decompGroup`, `valuationVia`, `valRingBelow`, `IsLocalGalois`, `unitsRep`, `IsFrob`, `IsPlaceOver`, `inertiaGroup`, `cyclotomicChar`, `cyclotomicCharIn` and their lemmas
- **New exports:** all the same names and statements; `Ω` is now the algebraic numbers inside ℂ (`algebraicClosure ℚ ℂ`), with `Ω.toComplex`, `Ω.toComplex_injective`, `isComplexConj_of_toComplex`
- **Model:** algebraic numbers in ℂ; place = divisibility by a prime; Frobenius = congruence
- **Literature:** Neukirch ch. II §9 (memory)
- **Sorries:** 0 (not compiled)
### src/Lib/Cohomology/Hodge/CupProduct.lean  (chunk Q092)
- **Original exports:** `abTensor, abTensor_hom_ext, HasFlatValues, TotalH` and its `comp/map/homClass/pullbackAlong/cup` lemmas, `Ext.toTotalH, exact_precomp, exact_triangle, sectionEquiv, Comparison.pull_cup`.
- **New exports:** same names; `Ext.toTotalH` is now `H.toTotalH`; new `abKer, abKer.ι, abKer.shortExact, abTensorObj, abTensorHom, push_cup`. `TotalH` is `Type 1`; `HasFlatValues` is a `Prop`; `addCommGroupH` is an abbrev.
- **Model:** finitely supported families of cochain classes with convolution product; value-wise tensor product.
- **Literature:** Hatcher 3.2; Stacks 06XP.
- **Sorries:** 0.

### src/Lib/Cohomology/Etale/RelativeChains.lean  (chunk Q092)
- **Original exports:** `relFreeAb.*, isCohomEquiv_*, excision, restrict, shortExact_triple, shortExact_restrict_of_inf_eq, exists_transfer_map, LocalIso.isCohomEquiv, eq_zero_and_exists_glued_of_iSup, exists_glued_class`.
- **New exports:** same names, with `IsShortExact` in place of `∃ w, ShortExact`; new `freeAb_map_injective, relFreeAb.lift, lift_mk, addHom_ext, map_mk, isShortExact_of`. REMOVED: private `homOfLe_comp_homOfLe`.
- **Model:** quotient of free abelian groups on points, value by value; Mayer–Vietoris induction for gluing.
- **Literature:** Hatcher 2.1, 3.G; Stacks 01ES.
- **Sorries:** 0.

### src/Lib/Cohomology/Hodge/Site.lean  (chunk Q092)
- **Original exports:** `exteriorMap*, HodgeTest.{withIndex,sqZeroExt,formBasis,repr_withIndex_map,baseProj,hom_ext,scaleModule,existsUnique_lift_away,baseComparison}, semilinearOfBasis, exteriorAlg, hodgeCoeff, mulPairing, HodgeH.{map,scale,baseChange,baseChange_map}, EtaleChart.{univPoint,leftInverse_fst_univPoint,bijective_pointMap_univPoint,exists_univPoint}`.
- **New exports:** same names. CHANGED: morphisms are `HodgeTest.Hom` (`ring`, `mat`, `lin`); `HodgeH : Type 1`; chart statements are about `AffSys`/`EtaleChart d F`, with new `EtaleChart.{coordAlg,coordRing,quotientHom,genericPoint,coordinate,liftHom,coordAlg_hom_ext,tangentTest,univPoint_genericPoint}`; new `HodgeTest.{base,restrictScalars,sqZeroExtRestrict,scaleId,formBasis_eq_iotaMulti,fst_sqZeroExt_map,snd_sqZeroExt_map}`.
- **Model:** algebra map plus matrix; first order Taylor algebra; Newton step for the universal point.
- **Literature:** Stacks 00TH, 00T5.
- **Sorries:** 0.

### src/Lib/Cohomology/LerayHirsch.lean  (chunk Q092)
- **Original exports:** `lerayHirsch, IsLerayHirschBasis, lerayHirsch_single, lerayHirsch_naturality, lerayHirsch_mapRange_comp, degreeTrunc, degreeTrunc_comp_precomp, degreeTrunc_comp_lerayHirsch, truncMap, isLerayHirschBasis_iff_allBijective_truncMap, truncMap.exact_of_exact, truncMap.longExact, lerayHirsch.longExact_hom, lerayHirsch.devissage, isClosedClass_isLerayHirschBasis, Devissage.allBijective_of_allBijective_sigma_reprBy, isLerayHirschBasis_of_reprBy`.
- **New exports:** same names; `degreeTrunc_comp_precomp` keeps its name but is now stated on elements through `compFamily`. CHANGED: `truncMap` takes a class and `n + e = m`; levels of the Leray–Hirsch ladder are `lerayHirsch.trunc`. New `truncBelow*, comp_truncBelow, compFamily, coe_truncMap, degreeTrunc_{single,apply,degreeTrunc}, mem_range_degreeTrunc`.
- **Model:** row matrix in the classes on truncated columns; five lemma.
- **Literature:** Hatcher Thm 4D.1.
- **Sorries:** 0.


### src/Lib/ClassField/Places/Ideles.lean  (chunk Q004)
- **Original exports:** `principalIdele`, `locIdele`, `finIdeleIncl`, `locFullIdele`, `ideleAt`, `idelesUnitOff`, `IsTotallyPositive`, divisor/class-group maps, `exists_sup_idelesUnitOff_eq_top`, `finiteIndex_idele_subgroup_of_isOpen`, `NonarchimedeanGroup (𝔸f K)ˣ` and lemmas
- **New exports:** all same names and statements; `idelesUnitOff` is now the subgroup cut out by the coordinate condition (`mem_idelesUnitOff` is `Iff.rfl`); new `exists_congruence_subset`
- **Model:** coordinate vectors; neighbourhoods of 1 = congruences mod N; divisor = exponent vector; finite index by signs × unit cosets × ideal classes
- **Literature:** Cassels–Fröhlich ch. II, Neukirch VI §1 (memory)
- **Sorries:** 0 (not compiled)

### src/Lib/GaloisRep/BaseChange/Defs.lean  (chunk Q005)
- **Original exports:** `twistedNorm` (+ `_succ`, `_succ'`, `_conj`, `_mem`, `map_twistedNorm`), `IsTameAtLevel`, `IsProfiniteRing`, `U.mapEnd`, `IsRootQuotient`, `IsNormRoot`, `IsMatchingPair`, `CocyclesSplit`, `below_comap`, `bijective_pow_of_ne_one_of_prime_finrank`, `baseChangeGf`, `galoisGf`.
- **New exports:** same names and statements; none removed. New: `iterate_mul_map` (`(y ↦ δ·τy)^[p] x = twistedNorm τ p δ · τ^[p] x`).
- **Model:** twisted norm = transfer matrix of the recursion x ↦ δ·τx; twisted conjugation = change of coordinate.
- **Literature:** Serre, Local Fields Ch. X; Kottwitz, Duke Math. J. 49 (1982) (both from memory).
- **Sorries:** 0 (not compiled). Definitions and their docstring statements are the original ones.

### src/Lib/GaloisRep/Hilbert90/TameActions.lean  (chunk Q005)
- **Original exports:** `IsTameAtLevel.*` accessors, `map_prod_range_eq_self_of_periodic`/`fixed_sum`, `iterate_mul_apply`, `isTameAtLevel_gal`, `isTameAtLevel_one`, `IsTameAtLevel.of_sq_eq_one_of_isUnit_sub`, `isFixedPt_prod_range_pow_apply`, `isProfiniteRing_intAdeles`, `IsProfiniteRing.{of_retract,of_addEquiv_pi,eqLocus,exists_algHom_semiconj,finite_quotient_natCast}`, `IsTameAtLevel.of_semiconj`, `span_natCast_le_comap`, `quotientNatMap`, `isTameAtLevel_quotientNatMap`, `IsTameAtLevel.{exists_algHom_semiconj_quotientNatMap,exists_smul_mem_span_fixedPoints,exists_fixed_separating,exists_fixed_det_notMem,exists_fixed_eq_one_add_smul,hilbert90_gl_of_isArtinianRing,hilbert90_gl,hilbert90_unit,exists_norm_of_finite,exists_prod_range_pow_apply_eq}`.
- **New exports:** all the above with the same statements; none removed or renamed. New: `iterate_map_smul_semilinear`, `apply_sum_range_iterate`, `natCast_dvd_map`, `IsProfiniteRing.exists_limit` (limit ring hom `(ℕ → R) →+* R`), `exists_linearIndependent_of_span_eq_top`, `IsTameAtLevel.exists_sum_mul_pow_apply` (dual coordinates modulo a prime), `smul_eq_sum_average`, `IsTameAtLevel.exists_fixed_norm`, `exists_eq_one_add_smul_iff`.
- **Model:** Dedekind independence of σ^i modulo a prime gives `∑ⱼ bⱼ σ^i(aⱼ) = r δ_{i0}`; vectors are recovered from orbit averages; Artinian case by gluing with fixed norms (CRT), one maximal ideal at a time; profinite case by limits of solutions modulo N!; finite norm theorem by counting.
- **Literature:** Serre, Local Fields Ch. X (seen in search results only); Dedekind–Artin independence; Chase–Harrison–Rosenberg, Mem. AMS 52 (1965) (from memory).
- **Sorries:** 0 (not compiled).

### src/Lib/ClassField/GaloisCohomology/ContinuousCocycles.lean  (chunk Q004)
- **Original exports:** `Z1`, `Z2`, `B2`, `H2`, `coboundaryMap`, `pairMapZ1`, `pairMapH2`, `actionRep`, `charRep`, `QZ` (+`mk`, `fracRep`, `carry`), `QZChar`, `cyclicClass`, local CFT definitions (`IsUniformiser`, `fixedFieldOf`, `cyclotomicCharMod`, `ordRat`, `classOfInvariant`, `IsLocalArtin`, `localArtin`, `placeOver`), `DiscreteModule` and its operations, counting lemmas
- **New exports:** all same names and statements; `QZ.carry` is now `if 1 ≤ fracRep a + fracRep b then 1 else 0` (new `QZ.carry_eq_floor`)
- **Model:** cocycles as functions; `ℚ/ℤ` = [0,1) with carry; counting fibres
- **Literature:** Serre, Local Fields XIV (memory)
- **Sorries:** 0 (not compiled)

### src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean  (chunk Q005)
- **Original exports:** `exists_adjoinRoot_map_comp`, `IsTwistedRoot`, `exists_isTwistedRoot_of_charpoly_eq`, `exists_fixed_orthonormal_frame`, `unitary_hilbert90_at_level`, `adeleMap_gal_pow`, `exists_dvd_dvd_mul_adeleMap_eq`, `hilbert90_finite_idele`.
- **New exports:** same names and statements; none removed or renamed.
- **Model:** polynomials in a matrix (universal ring O[X]/Q) for square roots and frames; finite adeles handled place by place with the idempotent of `{w | |b_w| ≤ |a_w|}`; σ^i on adeles by density of L.
- **Literature:** Jacobowitz, Amer. J. Math. 84 (1962); Scholze, JAMS 2013 Lemma 2.2; Serre, Local Fields Ch. X (all from memory).
- **Sorries:** 0 (not compiled).

### src/Lib/ClassField/Places/ProfiniteGalois.lean  (chunk Q004)
- **Original exports:** instances `IsAlgClosure K Ω`, `IsProGalois Gal(Ω/K)`, closed/open subgroup instances; `Ω.fieldEmb`, `isLocallyConstant_smul`, `isClosed_setOf_smul`, `continuous_of_equivariant_emb`, `toAlgAut_surjective`, `DiscreteUnits.ofBase_bijective`, restriction lemmas, Galois correspondence
- **New exports:** all same names and statements; new `exists_finset_smul_eq_subset`
- **Model:** permutations of roots; finite test sets; orbit polynomial + primitive element + compactness
- **Literature:** Artin, Galois Theory (memory)
- **Sorries:** 0 (not compiled)

### src/Lib/ClassField/Places/DecompositionCyclotomic.lean  (chunk Q004)
- **Original exports:** closedness of `decompGroup`/`inertiaGroup`, `decompGroup.val_smul`, root-of-unity separation, `cyclotomicCharMod_*`, `IsFrob.cyclotomicCharMod_eq`/`cyclotomicChar_eq`, `rootPowHom`, `cycloGalGroup`, `cycloField`, `cyclotomicCharMod_surjective`
- **New exports:** all same names and statements
- **Model:** values on roots of unity; geometric sum for separation mod a prime; conjugate roots
- **Literature:** Washington ch. 2 (memory)
- **Sorries:** 0 (not compiled)

### src/Lib/ClassField/Places/ValuationSubrings.lean  (chunk Q004)
- **Original exports:** `Cohomology.centrePrime` and lemmas, `IsPlaceOver.*`, `ratPlace`, `exists_rat_place_of_prime`, `exists_isPlaceOver_of_val_ne_one`, `finite_ramified`, `placeOfEmb`, `inducedPrime`, `complexToCp`, `placeOfEmbExtension`, `adeleExtension`, `weightEmbedding`, `FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg`
- **New exports:** all same names and statements; new `Cohomology.valuation_le_one_of_monic`, `Cohomology.valuation_le_one_of_isIntegral_int`; `centrePrime` is now defined by its carrier
- **Model:** divisibility by a prime; differences of conjugates for ramification; congruences for the p-adic extension
- **Literature:** Neukirch I §8–9, II §8 (memory)
- **Sorries:** 0 (not compiled)
### src/Lib/Adelic/QuotientMeasure/MovingTheQuotient.lean  (chunk Q204)
- **Original exports:** `New.IsCutoff.integrable_orbitMeasure_iff` — an invariant `f` is integrable for the quotient measure iff `β f` is for `μ`; `New.integral_cutoff_swap` — `∫_{Λ\G} ∫_R F = ∫_{Λ\R} ∫_G F` for `F` invariant under the diagonal action; `New.integrable_mul_comp_inv_mul` — `(s, x) ↦ a s · e (g s⁻¹ x)` is integrable on `R × G`
- **New exports:** the three original names with the same statements; new `New.le_one_of_tsum_eq_one` (a weight of mass one along orbits is `≤ 1`), `New.lintegral_weight_exchange` (`∫ b g = ∫ a g` for two weights of mass one along the orbits of a countable group acting by measure-preserving maps, `g ≥ 0` invariant), `New.identDistrib_weight_exchange` (the two weighted measures give invariant functions the same distribution)
- **Model:** quotient integrals via weights of mass one along orbits ("soft fundamental domains"); moving the quotient = inserting `1 = ∑_l a(T_l y)`, substituting `z = T_l y` in each term and resumming; the diagonal action is the explicit family of translations `T_l(s, x) = (i(l) s, i(l) x)`
- **Literature:** Bourbaki, Intégration VII §2 (from memory)
### src/Lib/Cyclotomic/Voronoi.lean  (chunk Q029)
- **Original exports:** `Nat.ModEq.coprime_of_modEq_one`; `New.OddPart.exists_intCast_eq_factorial_mul_bernoulli` — `(i+1)! Bᵢ ∈ ℤ`; `exists_map_eq_bernoulli_sub_comp` — `(e+1)! N^(e+2) (B_{e+2}(X/N) − B_{e+2})` has integer coefficients; `exists_sq_dvd_factorial_mul_sum_pow_sub` — `(e+2)! ∑_{i<u} (a+iN)^(e+1) ≡ β u (mod u²)`; `IsStickelbergerBound` (structure); `LFunction_neg_nat_eq_zero_iff`; `sum_mul_bernoulli_eq_neg_mul_LFunction` (Hurwitz); `sum_mul_bernoulli_ne_zero`; `voronoi_congruence`; `sum_range_mul_eq_sum_sum`; `voronoi_congruence_bernoulli`; `mulVec_mulChar_eq_sum_smul`; `det_ne_zero_of_forall_sum_mul_ne_zero`; `abs_bernoulliFun_lt`; `exists_modEq_one_coprime_dvd_of_prime`; `mul_sub_one_mul_le_two_pow_of_le`; `exists_isStickelbergerBound` — `∃ X ≠ 0, X ≤ 2^((N+e+3)^6) ∧ IsStickelbergerBound N e X` (the only exports used elsewhere are `IsStickelbergerBound` and `exists_isStickelbergerBound`)
- **New exports:** all original names with the same statements; new `intBernoulli` (explicit integer sequence `(i+1)! Bᵢ`), `intCast_intBernoulli`, `stickCoeff`, `stickPoly` (explicit integer polynomial), `map_stickPoly`, `factorial_dvd_stick`, `int_bernoulli_neg_val` (`β(−a) = (−1)^(e+1) β(a)`), `sum_units_eq_sum`, `pow_le_two_pow_mul`
- **Model:** integer Bernoulli numbers and the integer Bernoulli polynomial written out coefficient by coefficient; power sums by telescoping plus second-order Taylor; vanishing of `L(χ, −e)` for `χ(−1) = (−1)^e` by pairing `a ↔ −a` with `B_n(1−x) = (−1)^n B_n(x)` (the non-vanishing direction still uses the Gamma factor and `Lib/Analytic/ZeroSymmetry`); `det T ≠ 0` from the left kernel and `∑_χ χ(a⁻¹)χ(t) = φ(N)[t = a]`; Bernoulli bound from the Fourier series with terms `≤ 2/n²`; explicit exponent count `3y³ + 9y² + 6y ≤ y⁶`
- **Literature:** Ireland–Rosen 1990 ch. 15; Washington 1997 §4.1, Cor. 5.15; Eberl, Kummer's congruence, AFP 2024; Davenport ch. 9 (all from memory)
- **Sorries:** 0

### src/Lib/Shimura/ComplexTheta/AppellHumbertData.lean  (chunk Q008)
- **Original exports:** `coe_fourierChar_eq_exp`, `FinComplexSpace`, `RealComplexForm`, `IsFullRankLattice`, `ThetaTori.LatticeForm`, `pullForm`, `thetaSpace`, `riemannForm`, `riemannPhase`, `IsAppellHumbert`, `IsPosRiemann`, `thetaShift`, `dualLattice`, `IsAppellHumbert.{poincareTerm, poincareSeries, thetaShiftEnd}` and the lemmas on twisted translations, factors of automorphy, dual lattice and zero-free theta functions
- **New exports:** all public names kept with the same statements. `thetaShift`, `thetaSpace`, `dualLattice`, `riemannForm` are written out directly (`thetaShift_apply` is now the pointwise `rfl` lemma). New: `dualLattice_eq_dualSubmodule`, `exists_mul_norm_sq_le`, `abs_riemannForm_le`, `two_pi_mul_riemannForm_I_smul`, `thetaShift_thetaShift_general`
- **Model:** entire functions on ℂⁿ with an exponential quasi-period rule; all identities are exponent computations; compactness from fractional coordinates; E = 0 in the zero-free case from E(z,iz)=0 and E(iu,iv)=E(u,v)
- **Literature:** Mumford, Abelian Varieties (memory); Birkenhake–Lange (memory); Beauville, Theta functions old and new (search result only), https://math.univ-cotedazur.fr/~beauvill/pubs/thetaon.pdf
- **Sorries:** 0 (not compiled)

### src/Lib/Shimura/ComplexTheta/DimensionFormula.lean  (chunk Q008)
- **Original exports:** `IsAppellHumbert.{summable_and_analyticAt_tsum, poincareSeries_mem_thetaSpace_and_quotMean, linearPart_symm, exists_mem_thetaSpace_ne_zero, finite_dualLattice_quotient, exists_injective_to_dual_quotient, finite_thetaSpace, finrank_thetaSpace_pos, linearIndependent_thetaShiftEnd_out, relIndex_dualLattice_eq_finrank_end, span_range_thetaShiftEnd_eq_top, finrank_thetaSpace_sq, finrank_sq_eq_relIndex, thetaSpace_le_of_thetaShift_mem, schur_lemma, exists_nsmul_mem_of_mem_dualLattice, exists_mem_thetaSpace_nsmul_apply_ne_zero, normalizedShift_normalizedShift}`; `ThetaTori.{eq_zero_of_differentiable_of_mul_eq_zero, canonicalMultiplier, normalizedShift, mem_thetaSpace_iff_normalizedShift, isAppellHumbert_canonicalMultiplier}`; `thetaShift_prod`
- **New exports:** all the same names and statements. Private helpers of the original (`linearPartForm`, `pairingIntegrand`, `pairingMean` and their lemmas) replaced by private `shiftForm`, `pairFun`, `pairing`
- **Model:** Gaussian decay against lattice counting; Poincaré series and its constant Fourier coefficient; a pairing over V/L that is holomorphic and antiholomorphic, hence constant; finite Fourier analysis on dual/L with the trace form
- **Literature:** Frobenius 1884 (memory); Birkenhake–Lange (memory); Mumford Tata III (memory); Bump–Pekker, On the dimension of theta functions, Proc. AMS 130 (2002) (search reference only); Chai, The Riemann theta function (search summary), https://www2.math.upenn.edu/~chai/papers_pdf/riemann-theta.pdf
- **Sorries:** 0 (not compiled)

### src/Lib/Adelic/Adeles/IdeleModulus.lean  (chunk Q007)
- **Original exports:** `ideleAbs`, `finIdeleAbs`, `adeleNorm`, `localNorm` and the lemmas on them (module, product formula, `genIndex`, volume under matrices, norm)
- **New exports:** all names and statements unchanged; none removed or renamed
- **Model:** module = volume factor (determinant at infinity, residue count at finite places); norm = determinant of the multiplication matrix
- **Literature:** Tate's thesis; Weil, Basic Number Theory (from memory); Poonen 786 notes (search result)
- **Sorries:** 0 (not compiled)

### src/Lib/Adelic/Witt/WittTheorem.lean  (chunk Q007)
- **Original exports:** `HasLeftInv`, `colSpan`, `IsPrimitiveMatrix`, `quasiReflection`, `witt*`, `witt_Ô*`, `exists_orthonormal_Ô`, `exists_unit_star_mul_self_eq`, `isPrimitiveMatrix_iff`, Bessel frame lemmas, `eichlerMap`, `exists_mulVec_eq_single_det`
- **New exports:** all names and statements unchanged; none removed or renamed (new helpers are private)
- **Model:** isometries checked on vectors; reflections as rank one matrices; `Ô` handled one residue field at a time
- **Literature:** Taylor, Thm 7.4; Sprehn–Wahl, Witt's lemma (search results); Jacobowitz 1962 (memory)
- **Sorries:** 0 (not compiled)

### src/Lib/Adelic/Unitary/ComponentsAndBlockSums.lean  (chunk Q007)
- **Original exports:** `map_evalAt_cutGL`, `mem_intGL_Ô`, `isOpen/isCompact_localIntGL`, `Set.conjClosure`, `Set.IsConjDisjoint`, the `Gf` support and component lemmas, `Gf.componentOn`, split-place lemmas, `ofSplitPlaces`, `blockGL`, `reindexGL`, `U.{sum,blockSumOne,reindex,block}`, `G.{sum,neg,reindex}`, `gram_mkAdelicGL`, `Weil.normNegOne`, `normNegOneIdele`, `signedSpace`, `Space.{sum,reindex,neg,move}`
- **New exports:** all names and statements unchanged; none removed or renamed (new helpers are private)
- **Model:** components and an idempotent for places; block matrices and relabelling for spaces; sign change by the idele `(1, ε)` with `ε̄ε = -1`
- **Literature:** MIT 18.785 lecture 25 and arXiv 2309.08490 (search results); Scharlau (memory)
- **Sorries:** 0 (not compiled)
### src/Lib/CM/Sigma/Basic.lean  (chunk Q014)
- **Original exports:** all kept with the same names and statements: `PeriodPair.σ` and its API (`differentiable_sigma`, `sigma_neg`, `sigma_eq_zero_iff`, `sigma_add_of_mem_lattice`, `sigma_mem_thetaSpace`), `sigmaSign`, `hermitianForm`, theta-space dimension and span lemmas, `sigma_add_mul_sigma_sub`, `New.sigma_two_mul`, `New.deriv_derivWeierstrassP`, `PeriodPair.exists_weierstrassP_eq_of_cubic`, `weierstrass_disc_ne_zero`, `exists_lattice_of_g₂_g₃`, `CMLattice` with `θ`, `translatedX`, `translatedY`, `sections`, `taylorAtZero`.
- **New exports:** `New.qTail`, `New.thetaProd`, `New.sigmaProd` with their lemmas; `PeriodPair.sigmaScale`, `PeriodPair.sigmaTau`, `New.sigmaScale_spec`; `PeriodPair.eq_apply_zero_of_periodic`, `New.eq_smul_sigma_sq`, `New.deriv_add_of_rule`, `New.surjective_of_levelOne_invariant`. Changed definition: `PeriodPair.σ`.
- **Model:** σ is an explicit q-product; identities by Liouville; uniformisation by open+closed range of g/Δ.
- **Literature:** Silverman, Advanced Topics I.6; Serre, A Course in Arithmetic VII; MIT 18.783 notes 15.
- **Sorries:** 0 (not compiled).

### src/Lib/CM/Sigma/ThetaSections.lean  (chunk Q014)
- **Original exports:** all kept, same names and statements: `theta_mem`, `theta_sq`, `theta_neg`, `weierstrass_equation`, `theta_add_mul_theta_sub`, `sigma_sq_eq_translatedX_mul_theta_sq`, `monomialDeg`, `monomialSection`, `spanningExponents`, `sections_le_span_monomialSection`, `exists_mul_eq_of_mem_sections`, isogeny and multiplier lemmas, `taylorVia` derivative lemmas.
- **New exports:** `New.CMLattice.mul_mem_sections`, `pow_mem_sections`, `θ_eq`, `theta_add_of_mem`, `theta_add_t`, `sigma_add_t`, `sigma_t_pow_four`, `multiplier_mul_self`, `riemannForm_mul_of_isIsogeny`, `two_torsion_cases`, `linearIndependent_of_distinct_orders`.
- **Model:** θ explicit; identities by Liouville; spanning by distinct vanishing orders against the dimension m.
- **Literature:** Silverman AEC VI; Wikipedia, Weierstrass elliptic function.
- **Sorries:** 0 (not compiled).

### src/Lib/ClassField/Places/LocalFields.lean  (chunk Q009)
- **Original exports:** `IsLocalGalois.{frobenius_spec, exists_isFrob, denseRange_frob_pow_mul_inertia, isIntegral_valRingBelow, exists_isUniformiser, ordRat_eq_zero, isLocalExtension, of_finite, isLocalExtension_fixedFieldOf, exists_ordRat_eq_intCast}`, `IsUniformiser.*`, `dvd_iff_valuationVia_le`, `isUniformiser_iff_irreducible`, `Cohomology.exists_val_eq_pow_index`, `valuation_residueCard_lt_one`, `IsRamificationData`, `IsLocalExtension`, `exists_openNormalSubgroup_apply_eq`, `existsUnique_unramified_char`.
- **New exports:** the same names and statements; private helpers renamed/removed.
- **Model:** orbit polynomials; Frobenius from a primitive element of a finite residue field plus compactness; e·f=n by counting O'/πO' twice.
- **Literature:** Serre, Local Fields Ch. I-II; Wikipedia "Weil group".
- **Sorries:** 0. Not compiled.

### src/Lib/ClassField/GaloisCohomology/ShapiroCorestriction.lean  (chunk Q009)
- **Original exports:** `QZChar.{comap, comap_val_apply, comap_apply, exists_ker_eq_of_isCyclic}`, `DiscreteModule.{funModule_apply_one, shapiroZ1, shapiroH2, corestrictH0, exists_coset_section, shapiro_H0, shapiro_H1, shapiroH2_injective, index_smul_eq_sum_const, mapH2_sum_eq_index_smul, cyclicClass_corestrictH0, index_smul_eq_zero_of_resH2, resH2_cyclicClass_eq_zero_of_nsmul_eq, resH2_cyclicClass_eq_zero, HoldsCorestrictions, resH2_subgroupOf_eq_zero_symm, mem_of_prime_step}`.
- **New exports:** the same, plus `DiscreteModule.sum_funModule_apply`.
- **Model:** functions on the finite coset set Γ/U; explicit cochains from coset representatives.
- **Literature:** Neukirch-Schmidt-Wingberg I.5-I.6 (from memory).
- **Sorries:** 0. Not compiled.

### src/Lib/ClassField/GaloisCohomology/KummerCyclicClasses.lean  (chunk Q009)
- **Original exports:** `DiscreteUnits.{ext, ofNeZero, val_ofNeZero, val_unitsRep, val_ofBase, exists_nsmul}`, `unitsModule`, instances (finite Hom, divisible, topology on `A →+ B`), `pairingAnnihilator`, `index_ker_flip_dvd`, `card_pairingAnnihilator_mul_card`, `DiscreteModule.{cartierDual, evalCup}`, `cupProduct`, `cupProduct_flip`, `Period.mem_span_fixed`, `isGalois_fixedFieldOf`, `mk_eq_neg_cyclicClass_ofZModCocycle`, `hilbert90_unitsRep`, `exists_kummer_cocycle`, `IsProGalois.of_fixingSubgroup_eq`, `exists_carry_eq_one_sub_ite`, `QZChar.{exists_eq_cyclicClass_of_resH2_eq_zero, exists_corestrictH0_eq_of_cyclicClass_eq_zero, cyclicClass_spec}`, `corestrictH0_ofBase_eq_norm`, `cyclicClass_eq_zero_iff_norm`.
- **New exports:** the same public names and statements; private `hilbert90_funModule` removed.
- **Model:** explicit cochains: traces over cosets; three normalisations of a 2-cocycle, then a primitive summed along a generator of Γ/ker χ.
- **Literature:** Serre, Local Fields VIII, X, XIV (from memory); ar5iv math/0410536 (search result).
- **Sorries:** 0. Not compiled.

### src/Lib/General/Analysis/GaussianSummation.lean  (task T2, new concept file)
- **Original exports:** none; no original file. It replaces the Hurwitz-kernel Poisson step of DirichletTheta and is meant for the theta series listed in CONCEPTS.md.
- **New exports:** `New.GaussianSummation.hasSum_gaussian` — for positive definite `A : Matrix (Fin n) (Fin n) ℝ`, `∑_m e^{-π(m+a)ᵀA(m+a)+2πi b·m} = det(A)^{-1/2} ∑_k e^{-π(k-b)ᵀA⁻¹(k-b)+2πi a·(k-b)}`; `summable_gaussian`; `tsum_gaussian_shift` (the case `b = 0`); `Q` (the form `xᵀAx`), `term`, `dual`, `zcast`; the Schur complement lemmas `Q_cons`, `schur_posDef`, `det_eq_corner_mul_det_schur`, `Q_inv_cons`; the one-dimensional `hasSum_gaussian_one`, `hasSum_even`, `hasSum_odd` (odd weight by differentiating in the shift).
- **Model:** theta series over `ℤⁿ` as explicit sums of exponentials of a real quadratic form; completing the square in the first coordinate (Schur complement) and induction on `n`.
- **Literature:** Mathlib `Complex.tsum_exp_neg_quadratic`; Horn–Johnson, *Matrix Analysis*, §0.8.5 and Mumford, *Tata Lectures on Theta I*, §II.5 (both cited from memory).
- **Sorries:** 0. Compiled with Lean 4.35 on 2027-01-02.

### src/Lib/Analytic/DirichletTheta.lean  (task T2, revision 3)
- **New exports:** unchanged names and statements.
- **Model:** `poisson_summation_gaussianMonomial` now comes from `New.GaussianSummation.hasSum_even` (`j = 0`) and `hasSum_odd` (`j = 1`, differentiating in the shift) instead of Mathlib's `evenKernel`/`oddKernel`. The file imports `Lib.General.Analysis.GaussianSummation`.
- **Sorries:** 0. Compiled with Lean 4.35 on 2027-01-02.

### T5: compile fixes in 16 files (the Lean chat)
- **Files:** `Lib/Analytic/EntireLFunction`, `Lib/Cyclotomic/Voronoi`, `Lib/Adelic/QuotientMeasure/MovingTheQuotient`, `Lib/ClassField/Places/GaloisDefs`, `Lib/GaloisRep/BaseChange/Defs`, `Lib/Shimura/ComplexTheta/AppellHumbertData`, `Lib/Cohomology/Etale/Basic`, and, once those compiled and showed them, `Lib/Analytic/Landau`, `Lib/Analytic/QuadraticTwist`, `New/Reduction/Zeros/PrimeError`, `Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth`, `Lib/Analytic/PrimeNumberTheorem/Tauberian`, `Lib/ClassField/GaloisCohomology/ContinuousCocycles`, `Lib/GaloisRep/Hilbert90/TameActions`, `Lib/General/LinearAlgebra/IdempotentRadical`, `Lib/Shimura/ComplexTheta/DimensionFormula`.
- **Statements:** unchanged in every file. No sorry added or removed.
- **What changed:** Mathlib renames and changed lemma forms (`Equiv.sum_comp` for permutations, `ZMod.natCast_eq_zero_iff`, `Differentiable.mul_const` in place of `div_const`, `_root_` for names that became ambiguous), `beta_reduce` before rewrites, implicit arguments given where elaboration order changed, and a coercion in `Voronoi` that had put the first factors of a witness in `O` instead of `ℕ`.
- **Two non-local changes:** in `Etale/Basic`, `AbFunctor` and `PointFunctor` are declared in `Type 2`; a functor category from `Type 1` objects into `Type 1` groups or sets cannot live in `Type 1`, so the old annotation could never compile. In `Tauberian`, the main theorem's proof needs `set_option maxHeartbeats 16000000` on that one theorem.
- **Compiled:** all 16 with Lean 4.35 on 2027-01-02. Full build: 80 of 147 files compile; 6 newly shown files fail on their own errors (listed in DOES_NOT_COMPILE.md and QUEUE.md).
