# Lib/Analytic/Landau — Landau's lemma for Laplace transforms of positive measures

## Original goal
If $\mu\ge0$ is carried by $[0,\infty)$ and $F(x)=\int e^{-xv}d\mu$ converges for $x>a$, then $F$ is not analytic at the abscissa of convergence. Applied to the transform of the positive density $Ke^{\beta v}-E(v)e^v$ built from a one-sided bound $E(v)\le e^{(\beta-1)v}$, it shows that a function `IsPolar E r` with residues of nonnegative real part at real points has no pole to the right of $\beta$: `IsPolar.landau`. This is the step that turns a one-sided prime remainder estimate into a zero-free half plane.

## What the rewrite does
The statement `IsPolar.landau` is unchanged. The proof is organised around Tonelli for the exponential series rather than around moment generating functions of an abstract measure.
1. **Tonelli.** For $\sigma\le c$ and $v\ge0$, $e^{-\sigma v}=\sum_k\frac{((c-\sigma)v)^k}{k!}e^{-cv}$ with all terms $\ge0$, hence $\int^{-}e^{-\sigma v}d\mu=\sum_k\int^{-}\mathrm{expTerm}_k\,d\mu$ in $[0,\infty]$ (`lintegral_exp_neg_eq_tsum`).
2. **Moments are Taylor coefficients.** $\tfrac1{k!}(\sigma-c)^kG^{(k)}(c)=\int\mathrm{expTerm}_k\,d\mu$ for $G=F$ near $c$ (`taylor_term_eq`, via `iteratedDeriv_complexMGF`); convergence of the Taylor series of an analytic $G$ on a disc therefore gives finiteness of $\int e^{-\sigma v}d\mu$ (`mem_integrableExpSet_of_holomorphic_disc`).
3. **No pole at the abscissa.** The residue $L$ of $\Psi$ at $a$ is $\lim(x-a)F(x)\ge0$ along real $x>a$ (`residue_eq_zero_of_nonneg`), so $\mathrm{Re}\,L\le0$ forces $L=0$; $\Psi$ is then holomorphic on a disc (`exists_holomorphic_extension`, removable singularity) and one expands at $a+\delta/4$ (`exists_Ioi_subset_integrableExpSet`).
4. **The density.** $K=1+|C|e^{2V}$ makes $K e^{\beta v}-E(v)e^v\ge0$ on $v>0$ (`exists_mul_exp_le`); its transform is $K/(s-\beta)-\Phi(s)$ for $\mathrm{Re}\,s>\beta+2$ (`exists_measure_with_transform`).
5. **Abscissa argument** (`IsPolar.landau`): let $a=\sup(\{\beta\}\cup S^c)$; $\Psi=F$ near every point right of $a$ (identity theorem, `eventuallyEq_of_eq_on_far_right`). If $a=\beta$ the residue of $\Psi$ equals that of the analytic $F$, so $r\rho=0$; if $a>\beta$ the sign hypothesis makes $F$ converge left of $a$, contradicting the choice of $a$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Taylor series of $g$ and `expSeries` inside one lemma | separate `expTerm`, Tonelli equality in $[0,\infty]$, then Taylor coefficients |
| `dslope`/`fslope` for removing the pole | removable singularity through `differentiableOn_update_limUnder_of_isLittleO` |
| growth constant by a case split on `Y` | threshold `V`, constant `K = 1 + |C| e^{2V}` |
| `ofNNReal` density via `toNNReal` | same density, `exists_measure_with_transform` |

Open: none. The pointwise regrouping of the Taylor term in `taylor_term_eq` is now a `ring` step (filled 2027-01-02, not yet compiled).

## Sources
- D. V. Widder, *The Laplace Transform*, 1941, II Thm 5b (from memory).
- H. L. Montgomery, R. C. Vaughan, *Multiplicative Number Theory I*, 2007, Lemma 15.1 (from memory).
- `rewrite/src/New/Reduction/Zeros/Criterion.lean` was read for the overall shape of the argument; not imported.
