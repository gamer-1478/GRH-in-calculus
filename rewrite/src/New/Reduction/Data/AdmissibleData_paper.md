# AdmissibleData: the data $D$ that grow with $x$

## Original goal
Fix $P=(q_0,d)$. The data $D$ carry everything that varies with the length $x$ of the prime sum: three
scales $x\le x_1\le b$ (with $x^{10^6}\le x_1$, $x_1^{10^6}\le b$, $(\log b)^{100}\le x$), ranks $m\in[\sqrt x,2\sqrt x]$,
$r\in[x^5,3x^5]$ (powers of $2$ and $3$), the field $E$ at level $s$ ($2^s=m^{22}$), a sparse set of $b$-places,
weights $\kappa$, three primes $p_0,p_1,N\equiv1\pmod{q_2^2}$ and integers of norm $p_0p_1$ (in $K$) and $N$ (in $E$).
Derived numbers: $k=r+1-m$, $t=5r$, gap $\Delta=2r^8$, $a=xb$, the prime sum $s_{\rm fin}$, the jet size $s_\infty$.
A lemma bounds $\log N_-\in[m\log b,24m\log b]$.

## What the rewrite does
* `New.Data P` is a tuple of reals/naturals/primes. Places are residue classes $\nu\in(\mathbb Z/q_1)^\times$;
  the $b$-places are a finite set of such classes, *sparse*: no $\tau/\sigma\equiv\pm\ell^i$, $\rho/\sigma\equiv\pm\ell^j$ mod $q_1/\ell^{v_\ell}$.
* The integer $\pi_M\in\mathcal O_K$ is stored as an integer point $(A,B)$ of the ellipse $A^2+dB^2=4p_0p_1$, $A\equiv B\ (2)$,
  with value $(A+Bi\sqrt d)/2\in\mathbb C$ (`piMBar`); $\pi_M\bar\pi_M=p_0p_1$ is *proved* (`piMBar_mul_star`).
* $\pi_N$ is a complex number of $E\subset\mathbb C$, integral over $\mathbb Z$, with $|\pi_N|^2=N$.
* $s_{\rm fin}(y,\sigma)=\sum_{\nu\le a}\Lambda_K(\nu)\max(y/\nu-\kappa(-\nu\sigma),0)$ is an explicit finite sum.
* The level estimate is proved by real analysis: with $\mu=\frac1f\sum\log\kappa\in[0,L]$ and $\nu=\log(MR/2\pi)\in[19L,23L]$,
  $\log N_-=m\mu+(m-1)\nu-\frac{15}2L\in[mL,24mL]$ (`sum_log_div_card_mem_Icc`, `log_mul_div_two_pi_mem_Icc`, `logLevelMin_mem_Icc`).

## Original vs. rewrite
| original | rewrite |
|---|---|
| `piMBar : 𝓞 K` with `π star π = p₀p₁` | pair $(A,B)\in\mathbb Z^2$ on $A^2+dB^2=4p_0p_1$ |
| `piN : 𝓞 E` | `piN : ℂ`, in `P.E s`, `IsIntegral ℤ`, $\pi\bar\pi=N$ |
| `InfinitePlace E`, `rootDiscr E` | $(\mathbb Z/q_1)^\times$, covolume (`P.rootDisc`) |
| `Core.numInfPlaces E` | `Fintype.card (ZMod q₁)ˣ` |

Open: `one_le_rootDisc`, `rootDisc_le_conductor` (discriminant is an integer dividing a power of the conductor).

## Sources
* Behrend, PNAS 32 (1946); Green–Wolf, *A note on Elkin's improvement of Behrend's construction*, arXiv:0810.0732 (for the sparse sets, see Existence).
* Neukirch, *Algebraic Number Theory* III.2 (conductor–discriminant).
