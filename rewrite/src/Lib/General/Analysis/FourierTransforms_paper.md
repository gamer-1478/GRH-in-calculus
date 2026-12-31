# Fourier series on a compact quotient, and decay of oscillatory integrals

## Original goal
(1) On a compact "torus" $B/B_0$ with phases $\chi_i$ ($|\chi_i|=1$, $\chi_{i+j}=\chi_i\chi_j$, separating points):
orthogonality, and $F(x)=\sum_i\chi_{-i}(x)a_i$ when the coefficients $a_i=\int\chi_iF$ are summable.
(2) For smooth compactly supported $c$: $\big|\int c(x)e^{q(x)/a}e^{-2\pi i\langle x,b\rangle}dx\big|
\le C\max|e^{q/a}|\,/(|a|(1+|b|))^M$.

## What the rewrite does
1. Orthogonality: translation rotates $\int\chi_i$ by $\chi_i(a)\ne1$, so it vanishes.
2. Inversion: the series converges uniformly to a continuous $G$. The difference $D=F-G$ has $\int\chi_jD=0$ for all
   $j$, hence $\int hD=0$ for every trigonometric polynomial $h$, hence (Stone–Weierstrass) for every continuous $h$.
   With $h=\bar D$: $\int|D|^2=0$, so $D=0$.
3. Decay: with $v=b/|b|$ define explicit amplitudes $c_0=c$,
   $c_{m+1}=a(ic_m+\partial_vc_m)+c_m\,\partial_vq$. Integration by parts gives
   $\lambda\,\widehat{c_me^{q/a}}(b)=\widehat{c_{m+1}e^{q/a}}(b)$, $\lambda=a(i+2\pi i|b|)$. Iterate $M$ times and bound
   $c_M$ on a compact parameter set.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Hilbert basis of $L^2$ and $L^2$-to-uniform argument | "orthogonal to a dense set ⇒ length zero" |
| induction on $M$ over all parameter spaces | explicit recursion `ibpAmplitude`, then one compactness bound |

Sorries: 1 (continuity of $h\mapsto\int hD$ in the sup norm).

## Sources
- Fourier analysis / characters: <https://www-users.cse.umn.edu/~garrett/m/mfms/notes_c/fin_ab_fourier.pdf>,
  <https://webhomes.maths.ed.ac.uk/~tl/fa/fa_notes.pdf>.
