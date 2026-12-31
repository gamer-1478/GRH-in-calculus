# Lib/Analytic/ZeroSymmetry — reflection of zeros $s\mapsto 1-s$

## Original goal
For a Dirichlet character $\chi$ mod $N$ the Dirichlet series $L(s,\chi)=\sum\chi(n)n^{-s}$ continues
analytically, and its zeros are symmetric under $s\mapsto 1-s$ (with $\chi\mapsto\bar\chi$) apart from the
trivial zeros of the Gamma factor. The original file proved this for *all* characters (not only
primitive ones) by reducing to the primitive character $\psi$ mod $M\mid N$ that induces $\chi$, using that
$L(s,\chi)=L(s,\psi)\prod_{p\mid N}(1-\psi(p)p^{-s})$ and that those Euler factors do not vanish for
$\mathrm{Re}\,s\ne0$. This reflection is what later forces zeros of $L$ to lie on a line.

## What the rewrite does
Same exports (`New.prod_euler_factor_ne_zero`, `exists_isPrimitive_changeLevel_eq`,
`gammaFactor_changeLevel`, `gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero`), proved differently:

1. **Euler factors by absolute values.** At a prime $p\nmid N$ one has $|\chi(p)|=1$ (from
   $\chi(p)\bar\chi(p)=1$ and $|\chi|\le1$); at $p\mid N$, $\chi(p)=0$. A vanishing factor
   $\chi(p)p^{-s}=1$ then gives $p^{-\mathrm{Re}\,s}=1$, i.e. $\mathrm{Re}\,s=0$ (`norm_apply_prime_eq_one`).
2. **Completed function.** New lemma `completedLFunction_one_sub_eq_zero`: for primitive $\psi$,
   $\Lambda(1-s,\psi^{-1})=c\,\Lambda(s,\psi)$ with $c\neq0$, so zeros of $\Lambda$ reflect. The identity is
   the Mellin transform of the theta series under $t\mapsto 1/t$; the derivation (in absolute value) is
   in `Lib/Analytic/DirichletTheta` (`norm_thetaSeries_inv`), which imports this file, so here the
   constant is taken from Mathlib.
3. **Assembly.** Zero of $L$ ⇒ zero of $L(\cdot,\psi)$ (Euler factors) ⇒ zero of $\Lambda$ unless $\Gamma$
   vanishes ⇒ zero of $\Lambda(\cdot,\psi^{-1})$ at $1-s$ ⇒ zero of $L(\cdot,\chi^{-1})$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Euler-factor non-vanishing via $\overline{\chi(p)}=\chi(p)^{-1}$ | modulus $|\chi(p)|=1$ and $p^{-\mathrm{Re}\,s}$ |
| inline functional equation | separate lemma for $\Lambda$; Mellin/theta proof lives downstream |
No sorries.

## Sources
Davenport, *Multiplicative Number Theory* (§9, §12); Montgomery–Vaughan, *Multiplicative Number Theory I*,
Cor. 10.3 and 10.8 (cited from memory, not re-opened).
