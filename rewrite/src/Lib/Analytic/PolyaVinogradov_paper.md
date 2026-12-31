# Lib/Analytic/PolyaVinogradov — Gauss sums and the Pólya–Vinogradov bound

## Original goal
(1) The Gauss sum $\tau(\chi)=\sum_{x\bmod q}\chi(x)e^{2\pi i x/q}$ of a primitive character has
$|\tau(\chi)|=\sqrt q$. (2) A non-principal character mod $q$ has short partial sums:
$\bigl|\sum_{1\le v\le X}\chi(v)\bigr|\le 2\sqrt q(1+\log q)$. Later (theta series, zero density of
quadratic twists) this is the only cancellation input.

## What the rewrite does
Model: $\chi$ is a vector $u=(\chi(a))_a\in\mathbb C^q$ and $F=(e^{2\pi i ab/q})_{a,b}$ is the Fourier matrix.
1. **Parseval.** $F^*F=qI$ (rows orthogonal: $\sum_a e(a(x-y)/q)=q[x=y]$), hence
   $\sum_a|\sum_x f(x)e(ax/q)|^2=q\sum_x|f(x)|^2$ (`sum_norm_sq_fourier`).
2. **Gauss sum.** For primitive $\chi$, $F u=\tau(\chi)\bar\chi$ (Mathlib `gaussSum_mulShift_of_isPrimitive`), so
   $|\tau|^2\sum|\chi|^2=q\sum|\chi|^2$ and $|\tau|=\sqrt q$ (`norm_gaussSum_of_isPrimitive`).
3. **Geometric sums via Jordan's inequality.** With $x=k/q$, $|e(x)-1|=2\sin\pi x\ge4\min(x,1-x)$
   ($\sin\pi y\ge2y$ on $[0,\tfrac12]$), so $|\sum_{v\le X}e(x)^v|\le\frac{q}{2}(\frac1k+\frac1{q-k})$
   (`norm_sum_stdAddChar_pow_le`).
4. **Primitive case.** Inverting step 2: $\chi(v)=\tau(\bar\chi)^{-1}\sum_b\bar\chi(b)e(bv/q)$. Swap sums,
   bound each $b\ne0$ by step 3 and add: $|\sum\chi|\le\sqrt q\,H_{q-1}\le\sqrt q(1+\log q)$, using
   $\frac1{m+1}\le\log(m+1)-\log m$ for the harmonic sum (`sum_inv_Icc_le_one_add_log`).
5. **General character.** If $\chi$ is induced by $\psi$ mod $M$, $q=Mr$: Möbius sieve
   $\chi(v)=\psi(v)\sum_{d\mid(v,r)}\mu(d)$, so $\sum_{v\le X}\chi=\sum_{d\mid r}\mu(d)\psi(d)\sum_{e\le X/d}\psi(e)$; each inner sum is
   $\le\sqrt M(1+\log q)$ and $\#\{d\mid r\}\le2\sqrt r$ (pair $d\leftrightarrow r/d$).

## Original vs. rewrite
| original | rewrite |
|---|---|
| `dft`, Fourier inversion at $-1$ | explicit Fourier matrix, Parseval from row orthogonality |
| sin-concavity chord bound | Jordan inequality `Real.mul_le_sin` |
| `harmonic_le_one_add_log` | induction with $1-1/t\le\log t$ |
| inversion through Fourier coefficients | inverse Gauss sum of $\bar\chi$ |
Sorries: 0 intended (a few `simp` closings may need repair).

## Sources
Pólya 1918, Vinogradov 1918; Davenport, *Multiplicative Number Theory*, ch. 23; Montgomery–Vaughan, *MNT I*,
Thm 9.18 (cited from memory, not re-opened).
