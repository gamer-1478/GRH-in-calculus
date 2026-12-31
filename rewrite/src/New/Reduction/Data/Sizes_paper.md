# Sizes: the table of growth rates

## Original goal
Collect the elementary size facts about admissible data used everywhere downstream: $x^{10^6}\le x_1$, $x_1^{10^6}\le b$,
$(\log x_1)^6\le\log b$, $(\log b)^{100}\le x$, $x\le m^2\le4x$, $2^s=m^{22}\le f\le q_1\le x^{12}$, $q_2\le x^{33q_0d}$,
$\log h_E\le x^{30}$, $a/x_1\in[x^{999},b/x^{999}]$, $\Omega\le1$, $20\log b\le\log(M/\Omega)\le23\log b$, $|\log(M\,rd_E/2\pi)|\le23\log b$.

## What the rewrite does
Each statement is an inequality between exponentials of linear forms in $u=(\log x,\log x_1,\log b,\log\log b,\log\log x_1)$
(see `Magnitudes`); the proofs take logarithms or exponentials and apply the five scale inequalities
($10^6\log x\le\log x_1$, $10^6\log x_1\le\log b$, …) with `linarith`. The count of places is the divisibility
$f=\varphi(q_1)=3^c2^s\varphi(q_0)$ with $m^{22}=2^s$ ($m$ is a power of $2$): `f_mem_Icc`, `f_even`.
The class number of $E$ is not a model object; only Minkowski's bound $h_E\le(2^n|\mathrm{disc}|)^{n+1}$ is used, so
`classNumberBound` is defined as that real number, with $n=2f$ and $|\mathrm{disc}|=rd_E^{2f}$.

| original | rewrite |
|---|---|
| `classNumber E` | `classNumberBound` (Minkowski's bound) |
| `bigOmega_le_one` by instance search | from `sandwich_bigOmega` |
Open: `x₁_pow_le_sqrt_b`, `q₁_le`, `log_classNumberBound_le`, `levelPrime_mem_Ioo`, `log_M_div_bigOmega_mem_Icc`, `abs_log_M_mul_rootDisc_le` (exponent comparisons).

## Sources
Minkowski's class number bound: Neukirch, *Algebraic Number Theory*, III.2.
