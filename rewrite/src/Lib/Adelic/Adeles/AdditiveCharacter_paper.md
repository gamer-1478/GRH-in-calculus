# The additive character and the lattice E in its adeles

## Original goal
The original file set up Fourier analysis on the adeles of a totally complex field $E$: a character
$\psi$ trivial on $E$, Haar measures, and the fact that $E$ (also $E^n$ and matrices over $E$) is
discrete in the adeles with compact quotient of volume one. Poisson summation, theta series and the
mass formula in the GRH proof all use this.

## What the rewrite does
**Character.** A finite adele $x$ can be written $x=a+o$ with $a\in E$ and $o$ integral. Put
$\psi_f(x)=e^{2\pi i\,\mathrm{Tr}\,a}$. Two choices of $a$ differ by an algebraic integer, whose trace is
an integer, so $\psi_f$ is well defined; additivity is read off by adding the choices. At infinity
multiply by $e^{-2\pi i\sum_w 2\,\mathrm{Re}\,x_w}$.

**The box.** Take a $\mathbb Z$-basis $\beta_i$ of a fractional ideal $J$. Its images form a real basis
of $\mathbb C^{r}$, and $F=\{v: \text{all coordinates in }[0,1)\}$. The unique translate into $F$
subtracts the integer parts of the coordinates. For $E$ in $\mathbb C^r\times\mathbb A_f$: first
translate so that the finite part is integral, then use $J$ in the infinite part. The volume of $F$
is $N(J)2^{-r_2}\sqrt{|d_E|}$ (Mathlib's determinant computation), and $\hat{\mathcal O}$ is given mass
$2^{r_2}/\sqrt{|d_E|}$, so the box has volume one.

**Lattice.** (1) Products of boxes are boxes, which handles vectors and matrices (Fubini).
(2) *Packing count*: the translates $a+D$ are disjoint of volume one; those with $a$ in a compact $K$
lie in $K+C$, so there are finitely many. This gives discreteness. (3) The box lies in a compact set,
so the quotient is compact. (4) The quotient measure is the restriction to a fundamental domain, and
all fundamental domains have the same volume, so the total mass is one.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| character obtained by descending along $E\to\mathbb A_f/\hat{\mathcal O}$ | formula on a chosen rational part (`ratPart`) |
| Mathlib fundamental-domain uniqueness for $\mathbb Z$-spans | explicit integer parts of coordinates |
| discreteness by the Steinhaus theorem | disjoint-translate volume count |
| mass by unfolding an integral | independence of the fundamental domain |

No step is left open (nothing compiled).

## Sources
- A. Sutherland, MIT 18.785 lecture 25 (ring of adeles), https://math.mit.edu/classes/18.785/2025/LectureNotes25.pdf (search result)
- J. Tate, thesis, in Cassels–Fröhlich ch. XV (from memory)
- B. Poonen, notes on Tate's thesis, https://math.berkeley.edu/~poonen/786/notes.pdf (search result)
