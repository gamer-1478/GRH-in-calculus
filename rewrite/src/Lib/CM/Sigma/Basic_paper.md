# The sigma function, theta functions of degree one and two, lattice invariants

## Original goal

Build the classical toolkit for a lattice $\Lambda\subset\mathbb C$ with complex multiplication:
a Weierstrass sigma function normalised so that it is a theta function of degree one; the spaces of
theta functions of degree one and two; the addition and duplication formulas; the cubic
$y^2=4x^3-g_2x-g_3$ and its parametrisation; $g_2^3-27g_3^2\ne0$ and the existence of a lattice
with prescribed $g_2,g_3$; and the notation (functions $\theta$, $x$, $y$ and their Taylor series)
used by the later CM arguments.

## What the rewrite does

**Model for $\sigma$.** Write $\Lambda=a(\mathbb Z\tau+\mathbb Z)$ with $\operatorname{Im}\tau>0$, and put
$q=e^{2\pi i\tau}$, $w=z/a$, $u=e^{2\pi iw}$, $F(u)=\prod_{n\ge1}(1-q^nu)$. Then

$$\sigma(z)=\frac{a}{2\pi i\,F(1)^2}\;e^{\pi w^2/(2\operatorname{Im}\tau)}\,
\bigl(e^{\pi iw}-e^{-\pi iw}\bigr)\,F(u)\,F(1/u).$$

This is an explicit entire function. It differs from the textbook Weierstrass $\sigma$ by a factor
$e^{cz^2}$, chosen so that the quasi-period rule uses the hermitian form
$H(l,z)=\pi\,\bar l z/\mathrm{area}$:

$$\sigma(z+l)=\pm\exp\!\bigl(H(l,z)+\tfrac12H(l,l)\bigr)\,\sigma(z),\qquad l\in\Lambda,$$

with sign $+1$ exactly when $l/2\in\Lambda$.

Main steps, in order:

1. $F(u)=(1-qu)F(qu)$ gives the behaviour under $w\mapsto w+\tau$; $w\mapsto w+1$ is clear. The zeros
   are read from the factors: $\sigma(z)=0$ iff $z\in\Lambda$, all simple, $\sigma'(0)=1$.
2. The form $H$ and the signs form Appell-Humbert data. The dual lattice of $mH$ has index $m^2$ over
   $\Lambda$, so by the dimension formula the theta space of $mH$ has dimension $m$. Hence degree one is
   spanned by $\sigma$ (or a translate of it), and degree two by $\sigma^2$ and $\wp\sigma^2$.
3. **Liouville.** If $N$ is entire, transforms like $\sigma^2$, and $N(0)=N'(0)=0$, then $N=c\,\sigma^2$.
   The quotient $N/\sigma^2$ is periodic with removable singularities, hence constant.
4. **Addition formula.** Applying step 3 in $u$ gives
   $\sigma(u+v)\sigma(u-v)=-(\wp u-\wp v)\,\sigma(u)^2\sigma(v)^2$.
5. **Duplication.** Differentiate step 4 in $u$ at $u=v$: $\sigma(2z)=-\wp'(z)\sigma(z)^4$.
6. **The cubic.** Given $y^2=4x^3-g_2x-g_3$, if $\wp$ never took the value $x$ then
   $\sigma^2/(\wp\sigma^2-x\sigma^2)$ would be a bounded entire function; this is impossible. Choosing the
   sign of $z$ fixes $y$.
7. $\wp''=6\wp^2-g_2/2$: differentiate $\wp'^2=4\wp^3-g_2\wp-g_3$ where $\wp'\ne0$, then use density.
8. **Discriminant.** The three half periods give three different roots of the cubic, so
   $g_2^3-27g_3^2\ne0$. In terms of modular forms $g_2=(2\pi/a)^4E_4/12$,
   $g_3=(2\pi/a)^6E_6/216$, using $\zeta(4)=\pi^4/90$ and $\zeta(6)=\pi^6/945$.
9. **Uniformisation.** For a level-one form $g$ of weight 12 with $g\to1$ at $i\infty$, the range of
   $g/\Delta$ is open (open mapping theorem) and closed (fundamental domain is compact away from the
   cusp, where $g/\Delta\to\infty$), hence all of $\mathbb C$. This yields a lattice with
   given $g_2,g_3$.
10. Multiplication by a number preserving a lattice is an integer $2\times2$ matrix; the degree of the
    isogeny is the absolute value of its determinant.

Finally the CM data are defined: $\theta(z)$ is the normalised translate of $\sigma$ by a chosen point
$t$, $x(z)=\wp(z+t)-\wp(t)$, $y=(\wp'(z+t)-a_1x)/2$.

## Original vs. rewrite

| Abstract object | Concrete model here |
|---|---|
| $\sigma$ chosen from an existence theorem | explicit $q$-product |
| zeros by counting divisors | zeros of the factors of the product |
| identities between theta functions via linear algebra in theta spaces | Liouville's theorem for $N/\sigma^2$ |
| uniformisation of elliptic curves | open and closed range of $g/\Delta$ |
| degree of an isogeny | determinant of a $2\times2$ integer matrix |

No sorries. The file has not been compiled.

## Sources

- [Weierstrass elliptic function, Wikipedia](https://en.wikipedia.org/wiki/Weierstrass_elliptic_function) (Liouville arguments for elliptic functions).
- [MIT 18.783, Lecture 15](https://math.mit.edu/classes/18.783/2025/LectureNotes15.pdf) (surjectivity of $\wp$).
- [Watson, AWS 2021 lecture notes](https://swc-math.github.io/aws/2021/2021WatsonLecture4Notes.pdf) (surjectivity of $j$).
- From memory, not re-checked: Silverman, *Advanced Topics*, I.6 (product for $\sigma$); Serre, *A Course in Arithmetic*, VII.
