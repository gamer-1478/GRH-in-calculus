# Self-duality, strong approximation and one-sided Poisson summation

## Original goal
For a totally complex field $E$: rational points of unitary groups are discrete; the standard character
$\psi$ makes $E$ its own annihilator in the adeles $\mathbb A$; $E$ plus adeles supported on a set $S$
of finite places is dense (strong approximation); and $\sum_{t\in T}F(t)\le S$ whenever $F\ge0$ and $S$
bounds the sum of $|\hat F|$ over $E$. These feed theta series, Hecke operators and the mass formula.

## What the rewrite does
1. **Discreteness.** The entries of $x\gamma x^{-1}-1$ lie in a discrete lattice; a neighbourhood of $0$
   meeting it only in $0$ isolates $\gamma=1$.
2. **Dual lattice.** Write a finite adele as $x=a+o$. Then $\psi_f(ux)=1$ for all integral $u$ iff
   $\mathrm{Tr}(ba)\in\mathbb Z$ for all algebraic integers $b$ ($u=b-No$), i.e. $a$ lies in the inverse
   different.
3. **Annihilator.** If $\psi(bx)=1$ for all $b\in E$, the traces $\sum_w 2\mathrm{Re}(\Phi_w b\,x_w)$ are
   rational; the trace-dual basis gives $a\in E$ with the same traces, the difference $y$ pairs to zero
   with a real basis, hence with $\bar y$, so $\sum 2|y_w|^2=0$. The finite part then follows from
   $t=Nb+(c-b)N$.
4. **Strong approximation.** Let $C$ = ball $\times\hat{\mathcal O}$, so $E+C=\mathbb A$. Put poles
   $\varpi_w^{-j-1}$ at one place $w\in S$, move them into $C$, and take a convergent subsequence: a
   difference $\lambda\in E$, $\lambda\ne0$, is small everywhere except at $w$. Writing
   $x/\lambda=a-c$ with $c\in C$ gives $\lambda a\approx x$ away from $w$.
5. **Density at infinity** from rational coordinates in a basis.
6. **One-sided Poisson.** Take a bump $\eta$ on $\mathbb A/E$. Upper bound: $G(z)=\int\eta(z+x)F(x)dx$
   has Fourier coefficients (coefficient of $\eta$) $\times\hat F(\xi)$, absolutely summable, so
   $|G(0)|\le S\int\eta$. Lower bound: cut $\int_{\mathbb A}\eta F$ into translates of a fundamental
   domain $D$, $\int_D\sum_{a\in E}\eta(x)F(a+x)\ge m\int_D\eta$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| strong approximation by Fourier theory on $\mathbb A/E$ | pigeonhole in a compact box (Cassels' argument) |
| real coordinates paired with the dual basis | dual basis, then pairing with $\bar y$ |
| continuity and density to test $\psi_f$ | decomposition $u=b-No$ |
| folding via the orbit measure | tiling by a fundamental domain, Tonelli |
| discriminant / different norm to bound | one nonzero element of the different |

No step is left open (nothing compiled).

## Sources
- J. W. S. Cassels, *Global fields*, ch. II §15 in Cassels–Fröhlich (strong approximation; from memory)
- J. Tate, thesis, Cassels–Fröhlich ch. XV (from memory)
- A. Sutherland, MIT 18.785 lecture 25, https://math.mit.edu/classes/18.785/2025/LectureNotes25.pdf (search result)
- B. Poonen, notes on Tate's thesis, https://math.berkeley.edu/~poonen/786/notes.pdf (search result)
