# Heisenberg translations, the integrable reproducing model, Schur's lemma

## Original goal
The Weil representation (the unitary action used to build theta functions) lives on a space on which
"translate and multiply by a phase" acts irreducibly. The original file set this up once for any
abelian group $W$ (real and adelic coordinates alike): a phase $\beta$, a "vacuum" function $e$ (a
Gaussian, or a lattice indicator), the space of integrable functions reproduced by $e$, and Schur's
lemma: a bounded operator commuting with all translations is a scalar.

## What the rewrite does
Data: $\beta:W\times W\to S^1$ multiplicative in each variable with $\beta(x,x)=1$; a continuous
even real integrable $e$ with $e(0)=1$ and
$\int e(z)\,\beta(z,y)\,\beta(z+y,x)\,e(x-y-z)\,dz=e(y)e(x)$.

The model is $\{v\in L^1: v(x)=\int v(y)\beta(y,x)e(x-y)\,dy\}$ with norm $\int|v|$ (the definition,
no longer pulled back from $L^1$ classes) and pairing $\int\bar v w$.

1. Reproduction gives $|v(x)|\le\|v\|$ and continuity of $v$.
2. Completeness: a Cauchy sequence converges uniformly and in $L^1$; the limits agree almost
   everywhere and the reproducing identity passes to the limit.
3. $(\rho_yv)(x)=\beta(y,x)v(x-y)$ is an isometry with $\rho_x\rho_y=\beta(x,y)\rho_{x+y}$; strong
   continuity is Scheffé's lemma.
4. The identity $\int v(y)\,\rho_yw\,dy=w(0)\,v$. For $v=\rho_a e$, $w=\rho_b e$ one substitution
   $y=a+z$ reduces it to the symmetric form
   $\int e(z)\beta(z,a+b)e(a-b-z)\,dz=e(a)e(b)\beta(a,b)$; then by linearity and density.
5. Schur: $Tv=T\int v(y)\rho_ye=\int v(y)\rho_y(Te)=(Te)(0)\,v$.
6. Invariant forms: integrated forms $\int B_z\,d\nu$ are bounded in each variable (closed graph),
   and testing on the vacuum gives $\int B_z(v,w)=\big(\int B_z(e,e)\big)\langle v,w\rangle$.

**On $\mathbb R^n$** (new section): $f(x)\mapsto f(x+a)$ and $f(x)\mapsto e^{2\pi i b\cdot x}f(x)$
commute up to $e^{2\pi i b\cdot a}$; triples $(a,b,t)$ with
$t''=tt'e^{2\pi i b'\cdot a}$ form the Heisenberg group. On $\mathbb R^n\times\mathbb R^n$,
$\beta(u,v)=e^{\pi i(u_2\cdot v_1-u_1\cdot v_2)}$ and $e(a,b)=e^{-\pi(|a|^2+|b|^2)/2}$ is a vacuum.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| norm induced from $L^1$ classes | norm $=\int\lvert v\rvert$ by definition |
| pairing via a general kernel operator | explicit integral $\int\bar v w$ |
| completeness by absolutely summable series | uniform and $L^1$ limits |
| $\int v\rho w=w(0)v$ by expanding operators | one explicit integral on vacuum translates |
| no concrete example here | $\mathbb R^n$ translations, modulations, Heisenberg group, Gaussian |

Open: two `sorry`s, both in `New.HeisenbergRn.isVacuum` (Gaussian convolution identity and
integrability on $\mathbb R^{2n}$).

## Sources
- A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964) (from memory).
- G. Folland, *Harmonic Analysis in Phase Space*, 1989, ch. 1 (from memory).
- P. Woit, notes on the Heisenberg group,
  <https://www.math.columbia.edu/~woit/LieGroups-2023/heisenberg.pdf> (search result only).
- *Time-Frequency Analysis* lecture notes, <https://arxiv.org/pdf/2204.01596> (search result only).
