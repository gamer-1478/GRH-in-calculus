# Lattice points, units and class numbers

## Original goal
Every ideal has a principal power, with a generator that can be taken large in every complex
embedding; Dirichlet's $S$-unit theorem; an algebraic integer small at every infinite place vanishes;
and $h_F\le(2^n|d_F|)^{n+1}$.

## What the rewrite does
* **Balanced generators.** Units are a full lattice in the hyperplane of logarithm vectors, so it has a
  finite covering radius $R$. Take $I^k=(x)$ with $\log|N x|$ huge and a unit lattice point near
  $t_w=m_w(\log|Nx|/n-\log|x|_w)$. Then $\log|ux|_w$ is within a constant of $\log|Nx|/n$ at every
  $w\ne w_0$, and at $w_0$ by the product formula.
* **$S$-units.** $\mathfrak p_v^h=(\pi_v)$ gives $\prod\pi_v^{-e_v}$ with valuation vector $he$, so the
  image in $\mathbb Z^S$ has full rank; the kernel is $\mathcal O^\times$ (integral with integral
  inverse). Rank–nullity finishes. No ideles are used.
* **Small integers.** A nonzero one has $|N x|=\prod|x|_w^{m_w}<1$ but $N x\in\mathbb Z\setminus\{0\}$.
* **Class number.** Each class has an ideal $(k,\alpha)$ with $k\le B=2^n|d|$ and the coordinates of
  $\alpha$ reduced into $[0,k)$: at most $B\cdot B^n$ points.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| fundamental cone, norm-one region | covering radius of the unit lattice |
| ideles realising prescribed valuations | generators of $\mathfrak p_v^h$ |
| house of an algebraic integer | product formula |
| pairs $(k,\alpha \bmod k)$ in a quotient ring | integer points in a box |

No sorries.

## Sources
* Geometry of numbers for units and class groups: J. Neukirch, *Algebraic Number Theory*, Ch. I §5–7
  and §11 (from memory, not opened).
