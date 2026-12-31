# FieldsAndPlaces: the parameters, the field $E=K(\zeta)$ and its places

## Original goal
Fix $q_0$ (a multiple of $18480$) and a prime $d\equiv q_0/2-1 \pmod{q_0}$. Let $K=\mathbb Q(\sqrt{-d})$ and
$E=K(\zeta)$, $\zeta$ a primitive $q_1$-th root of unity, $q_1=q_0\cdot 3^c2^s$. The original file counts the
infinite places of $E$ ($\varphi(q_1)=3^c2^s\varphi(q_0)$), shows they form the group $(\mathbb Z/q_1)^\times$
acting on $\zeta$ by $\zeta\mapsto\zeta^\nu$, shows every root of unity of $E$ is a power of $\zeta$, that the product of the
conjugates $\Phi_v(y)$ is the norm to $K$, and that every prime dividing $q_1$ splits in $K$.

## What the rewrite does
* $K,E,\zeta$ are subfields/elements of $\mathbb C$: $\zeta=e^{2\pi i/q_1}$, $E=\mathbb Q(i\sqrt d,\zeta)$.
* A place is an element $\nu$ of the finite group $(\mathbb Z/q_1\mathbb Z)^\times$; it acts on $y=\sum c_k\zeta^k$
  ($c_k\in K$) by $\Phi_\nu(y)=\sum_k c_k e^{2\pi i k\nu/q_1}$ (`phi`). Complex conjugation is $\nu=-1$
  (`phi_neg_one`), $\overline{\Phi_\nu y}=\Phi_{-\nu}y$.
* The count of places is $\varphi(q_1)$, and the kernel of reduction to $(\mathbb Z/q_0)^\times$ has $3^c2^s$ elements
  (`card_placeClass_eq_one_eq_towerDeg`); the polynomial identity $\Phi_{q_1}(X)=\Phi_{q_0}(X^{3^c2^s})$ is
  `expand_towerDeg_cyclotomic`.
* Pure number theory, proved: $d\equiv7\pmod 8$ from $16\mid q_0\mid 2(d+1)$; $64<d$; every prime $p\mid q_1$
  divides $(d+1)/4$, hence $d\equiv-1 \pmod{4p}$ and $(p/d)=1$ (quadratic reciprocity); no power of $d$ is $\equiv-1 \pmod{q_0}$;
  the place named by an integer $\nu$ prime to $q_0$.
* The root discriminant is read off the covolume of the Minkowski lattice $\{(\Phi_v y)_v : y\in\mathcal O_E\}\subset\mathbb C^{\Phi}$:
  $rd_E=(2^f\,\mathrm{covol})^{1/f}$, $f=\varphi(q_1)$. The class number of $K$ is the number of reduced
  positive definite binary quadratic forms of discriminant $-d$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| `CyclotomicField q₁ K`, `InfinitePlace E` | `IntermediateField ℚ ℂ`, `(ZMod q₁)ˣ` |
| `CMType`, `Φ v : E →+* ℂ` | `phi v` (substitution $\zeta\mapsto\zeta^\nu$ on polynomial representatives) |
| `galOfPlace : Φ ≃* Gal(E/K)` | `galOfPlace` a self-map of $E$; `placeMulEquiv = id` |
| `rootDiscr E`, `classNumber K` | covolume of Minkowski lattice; count of reduced forms |
| `Algebra.norm K E` | $\prod_v\Phi_v$ (`normEK`) |

Open (sorries): well-definedness and multiplicativity of `phi` (needs $\Phi_{q_1}$ irreducible over $K$,
`irreducible_cyclotomic`), $\varphi(q_1)=3^c2^s\varphi(q_0)$, the Jacobi-symbol step, roots of unity of $E$,
norm/determinant identity, Minkowski lattice additivity.

## Sources
* Washington, *Introduction to Cyclotomic Fields*, GTM 83 (Galois action on $\zeta$, conductor of $\mathbb Q(\zeta)$).
* Neukirch, *Algebraic Number Theory*, I.5, III.2 (Minkowski embedding, covolume $2^{-r_2}\sqrt{|\mathrm{disc}|}$).
* Gauss, *Disquisitiones*, reduced forms and class number; Cox, *Primes of the form $x^2+ny^2$*.
