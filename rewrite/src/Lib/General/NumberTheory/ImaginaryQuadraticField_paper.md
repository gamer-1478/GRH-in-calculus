# ℚ(√−d) as a lattice in the plane

## Original goal
For $K=\mathbb Q(\sqrt{-d})$ the file supplied the characters entering the zeta function of $K$
($\chi_K(n)=(n/d)$, the twists $\chi\chi_K$, the constant $\gamma-\mathrm{Re}\,L'/L(1,\chi_K)$),
the ring of integers and different, how a prime $p$ splits, and a lower bound for the order of an
integer modulo $2^{s+1}$.

## What the rewrite does
* $u+v\sqrt{-d}$ acts by $\begin{pmatrix}u&-dv\\v&u\end{pmatrix}$: trace $2u$, norm $u^2+dv^2=|x|^2$.
* **Integers** ($d$ prime): $2u$ and $u^2+dv^2$ are integers, so $d(2v)^2\in\mathbb Z$, hence
  $2v\in\mathbb Z$, and $2u\equiv 2v \pmod 2$. So $\mathcal O=\mathbb Z+\mathbb Z\beta$.
* **Different**: the dual of $\mathcal O$ for $\mathrm{Tr}(xy)$ is $(\sqrt{-d})^{-1}\mathcal O$,
  checked on the two basis vectors.
* **Splitting**: $w$ above $p$ has norm $p$ iff $\beta\equiv r$, iff $p\mid r^2-r+\frac{d+1}4$, iff
  $-d\equiv(2r-1)^2 \pmod p$; reciprocity gives $(-d/p)=(p/d)$.
* **Residue degree**: $z^{p^n}=z$ on a field with $p^f$ elements iff $f\mid n$ (root counting).
* **2-adic bound**: with $o=2^km$, $q^{m2^{k}}-1=(q^m-1)(q^m+1)\,2^{k-1}\cdot$ odd for $k\ge1$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| differents and conductor for $\mathcal O=\mathbb Z[\beta]$ | integrality of trace and norm; explicit dual lattice |
| Frobenius on the residue field to decide splitting | solving a quadratic congruence |
| order of Frobenius in the Galois group | counting roots of $X^{p^r}-X$ |
| `emultiplicity` lifting the exponent | telescoping product |
| absolute norm via the infinite place | $2\times2$ determinant |

No sorries. New exports: `entireL_eq_LSeries`, `coordBasis`, `exists_coords`, `leftMulMatrix_coords`,
`trace_coords`, `norm_coords`, `exists_int_coords`, `coe_sqrtNegDInt`, `FinPlace.eq_of_asIdeal_le`,
`legendreSym_neg_eq_chiK`, `exists_odd_pow_two_pow_sub_one`, `q_eq_iff_exists_int`.

## Sources
* K. Conrad, *The different ideal*, https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf
  (located by web search).
* Splitting via $x^2-x+\frac{d+1}4 \bmod p$ is the Dedekind–Kummer criterion (from memory, not opened).
