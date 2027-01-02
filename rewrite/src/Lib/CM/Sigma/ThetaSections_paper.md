# The functions theta, x, y of a CM lattice and the sections of degree m

## Original goal

Fix a lattice $\Lambda$ with complex multiplication and a point $t$ of order two. Study
$\theta$ (the translate of $\sigma$ by $t$, with $\theta(0)=1$), the functions $x(z)=\wp(z+t)-\wp(t)$ and $y$,
the curve $y^2+a_1xy=x^3+x$ with its Taylor series at $0$, the spaces $V_m$ of theta functions of
degree $m$ ("sections"), how isogenies act on them, and the multiplier identities for primes
$d\equiv7\pmod 8$.

## What the rewrite does

**Model.** With $H(u,z)=\pi\bar uz/\mathrm{area}$ everything is explicit:
$$\theta(z)=e^{-H(t,z)}\,\frac{\sigma(z+t)}{\sigma(t)},$$
and $F\in V_m$ means $F$ entire with
$F(z+l)=\bigl(\chi(l)e^{H(l,z)+H(l,l)/2}\bigr)^mF(z)$, where $\chi(l)=-\varepsilon(2t+l)$ and
$\varepsilon(w)=\pm1$ according to whether $w/2\in\Lambda$. Hence $\chi(l)^2=1$.

Main steps, in order:

1. **Liouville.** $\theta^2=(\wp-\wp(t))\,\sigma^2$: the difference has the quasi-periods of $\sigma^2$ and a
   double zero at $0$, so it is $c\,\sigma^2$; its value at $t$ gives $c=0$.
2. $g_3$ and the discriminant follow from $\wp'(t)=0$; $g_2^3-27g_3^2=a_1^4-64$.
3. The equation $y^2+a_1xy=x^3+x$ is the cubic for $(\wp,\wp')$ after substituting.
4. $\sigma(t)^4=e^{2H(t,t)}$: differentiate $\sigma(2w)=-\wp'(w)\sigma(w)^4$ at $w=t$. With step 1 at $z+t$ this
   gives $\sigma^2=x\,\theta^2$, and $x(z)\,x(z+t)=1$.
5. Differentiating $\sigma^2=x\theta^2$ shows that the entire function
   $G=\sigma(\sigma'\theta-\sigma(\theta'+\tfrac{a_1}{2}\theta))$ equals $y\theta^3$.
6. **Addition formula** $\theta(z+w)\theta(z-w)=\theta(z)^2\bigl(\theta(w)^2-x(z)\sigma(w)^2\bigr)$: Liouville in $w$ again.
7. **Isogenies.** If $a\Lambda\subset\Lambda'$ with degree $N$ then $H'(au,av)=N\,H(u,v)$; pullback multiplies
   degrees by $N$, using $\chi'(al)=\chi(l)^N$ (for $d\equiv7\pmod8$).
8. **$d\equiv7\pmod 8$.** For $\omega=(1+\sqrt{-d})/2$, $\omega\bar\omega$ is even. This gives $\chi(\omega z)=1$,
   hence $\chi(z)=e^{\pi iE(\bar\omega z,z)}$, and $T_l\theta=(-1)^n\theta$ with
   $n=|l|^2\sqrt d/(2\,\mathrm{area})$. The statement on classes of order two is a parity check.
9. **Division.** If $g$ has only simple zeros and they are zeros of $f$, then $f/g$ (with $f'/g'$ at
   the zeros) is entire.
10. **Spanning.** The monomials $\theta^a\sigma^{2b}G^c$ with $c\le1$ and $a+2b+3c=m$ vanish at $0$ to order
    $2b+c$. Taking the orders $0,1,\dots,m-2$ and then $m-1$ or $m$ gives $m$ independent elements of
    the $m$-dimensional space $V_m$.
11. Taylor series at $0$ give the power series form of the curve and of $x'$, $y'$.

## Original vs. rewrite

| Abstract object | Concrete model here |
|---|---|
| twisted translate of $\sigma$ | $e^{-H(t,z)}\sigma(z+t)/\sigma(t)$ |
| identities from bases of theta spaces | Liouville for $N/\sigma^2$ |
| spanning of $V_m$ by induction and division | triangular Taylor coefficients against $\dim V_m=m$ |
| character argument for classes of order two | parity of coordinates in $\tfrac12\Lambda/\Lambda$ |

No sorries. The file has not been compiled.

## Sources

- [Weierstrass elliptic function, Wikipedia](https://en.wikipedia.org/wiki/Weierstrass_elliptic_function) (Liouville arguments).
- [MIT 18.783, Lecture 15](https://math.mit.edu/classes/18.783/2025/LectureNotes15.pdf).
- From memory, not re-checked: Silverman, *The Arithmetic of Elliptic Curves*, Ch. VI.
