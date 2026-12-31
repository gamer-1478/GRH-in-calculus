# Fixing volumes: Gaussians on ℝⁿ and ℂⁿ, counting modulo $p^k$

## Original goal
A translation-invariant volume is determined up to a constant. The file fixes constants, evaluates integrals over subgroups (where characters integrate to volume or zero), and records $\int e^{-tq}=(\pi/t)^a$ and the resulting power integrals, used for Sobolev-type bounds and Archimedean densities.

## What the rewrite does
- Two Haar measures giving one function integral $1$ coincide. In particular a Haar measure on $\mathbb R^n$ with $\int e^{-\pi|x|^2}=1$ is Lebesgue measure (`eq_volume_of_gaussian`), and Lebesgue measure does give $1$ on $\mathbb R^n$ and $\mathbb C^n$.
- On $\mathbb Z_p$ with total mass $1$: the $p^k$ residue classes are translates, so each has volume $p^{-k}$, and
$$\int_{\mathbb Z_p}F(x\bmod p^k)\,dx=p^{-k}\sum_{a\in\mathbb Z/p^k}F(a)\qquad(\texttt{integral\_padicInt\_toZModPow}).$$
- Over a subgroup $M$: translation by $m\in M$ multiplies $\int_M\chi$ by $\chi(m)$, so it vanishes unless $\chi=1$. A locally constant function integrates to (volume of one coset) × (sum over cosets), by cutting $M$ into disjoint coset pieces.
- `HasGaussianIntegral`: holds on $\mathbb R$ ($a=\tfrac12$) and $\mathbb C$ ($a=1$), adds under products. Then $\int(c+q)^{-s}=\frac{\pi^a}{\Gamma(s)}c^{a-s}\Gamma(s-a)$ from $\Gamma(s)(c+q)^{-s}=\int_0^\infty t^{s-1}e^{-(c+q)t}dt$ and Tonelli.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| normalised Haar measure | Gaussian mass 1 (real, complex); residue classes of volume $p^{-k}$ (p-adic) |
| indicator-function sum over cosets | disjoint decomposition into coset pieces |

No open steps. All original statements are kept at full strength (general topological groups); the $\mathbb Z_p$ and $\mathbb R^n$ forms are new.

## Sources
- J. Tate, thesis (1950), in Cassels–Fröhlich, *Algebraic Number Theory* (cited from memory).
- Zelenov et al., *Symplectic group and Heisenberg group in p-adic quantum mechanics*, [arXiv:1502.01789](https://arxiv.org/pdf/1502.01789) (search result only; normalisation of $p$-adic Haar measure).
