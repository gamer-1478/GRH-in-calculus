# Criterion: a one-sided bound forces a zero-free half-plane

## Original goal

Let $8\mid q_0$, $d_0\equiv7\pmod8$ prime to $q_0$, $\beta>1/2$. If for every prime $d\equiv d_0\pmod{q_0}$ one has $R_{q_0}(x)\le x^{\beta-1}$ for large $x$, then $L(\rho,\psi)\ne0$ for all $\psi$ mod $q_0$ and $\rho\ne1$ with $\operatorname{Re}\rho>\beta$. This reduces GRH to an upper bound for a prime sum.

## What the rewrite does

The same theorem, with Landau's argument proved here instead of imported.

1. **Positive density.** For a suitable constant $K$, $f(v)=Ke^{\beta v}-E(v)e^v\ge0$ on $(0,\infty)$, where $E(v)=R(e^v)$. Its transform $F(s)=\int_0^\infty f(v)e^{-sv}dv$ equals $\Psi(s)=K/(s-\beta)-\Phi(s)$ far to the right.
2. **Taylor coefficients are moments.** If a function $G$, holomorphic on a disc of radius $R$ about real $c$, equals $F$ near $c$, then for $\sigma\in(c-R,c]$ the Taylor terms of $G$ at $c$ are $\int\frac{((c-\sigma)v)^k}{k!}e^{-cv}f\,dv\ge0$. Monotone convergence sums them to $\int e^{-\sigma v}f\,dv$, which is therefore finite.
3. **Abscissa.** Let $a\ge\beta$ be the least point with convergence to its right, and suppose $a>\beta$. The residue of $\Psi$ at $a$ is $\lim_{x\downarrow a}(x-a)F(x)\ge0$, while the hypothesis makes it $\le0$; so it is $0$, $\Psi$ has a removable singularity, and step 2 gives convergence left of $a$. Contradiction.
4. **No pole right of $\beta$.** At $\rho=\sigma_0+it_0$ approach horizontally: $|F(\sigma+it_0)|\le F(\sigma)$, bounded near $\sigma_0$. So $(s-\rho)\Psi(s)\to0$: the residue $r(\rho)$ is $0$.
5. **Arithmetic.** Choose a prime $d$ in the class whose twisted $L$-functions have no zero in the box $\operatorname{Re}s\ge\beta$, $|\operatorname{Im}s|\le|\operatorname{Im}\rho|$. There $r(s)=n(s)/(\varphi(q_0)s(1-s))$, $n(s)$ the total order of zeros. This is $\ge0$ for real $s>\beta$. Step 4 gives $n(\rho)=0$, but $L(\rho,\psi)=0$ would give $n(\rho)\ge1$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| Library `IsPolar.landau` | `integrable_exp_neg_of_holomorphic_disc`, `integrable_exp_neg_of_residue_nonpos`, `IsPolar.residue_eq_zero_of_le` |
| Removability through slopes | Riemann's removable singularity theorem |
| Residue at $\rho$ compared with that of an analytic function | Bound $|F(\sigma+it)|\le F(\sigma)$ |

No `sorry`. The choice of $d$ (`exists_entireL_quadTwist_ne_zero`) is imported. `Lib.Analytic.Landau` is no longer imported. Nothing was compiled.

## Sources

- D. V. Widder, *The Laplace Transform*, 1941, II, Theorems 5a, 5b; cited from memory, not opened.
- Montgomery and Vaughan, *Multiplicative Number Theory I*, 2007, Lemma 15.1; from memory, seen quoted in search results.
- MathWorld, *Landau's Oscillation Theorem*, https://mathworld.wolfram.com/LandausOscillationTheorem.html (search result).
- E. Landau, *Über einen Satz von Tschebyschef*, 1905; from memory, not opened.
