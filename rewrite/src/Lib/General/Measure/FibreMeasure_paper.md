# Fibre densities as limits of slabs

## Original goal
For a map $\pi:X\to B$ and measures $\mu$ on $X$, $\nu$ on $B$, the densities $d\mu/d\nu$ on the level sets $\pi^{-1}(b)$ enter the proof wherever an integral is computed level set by level set (orbital integrals, Siegel–Weil). The original file defines "$l$ is at most the fibre density over $b$" and shows that the property survives coordinates, composition of maps, families and push-forward.

## What the rewrite does
The calculus model is the thin slab: for continuous $A$,
$$\frac{1}{2\varepsilon}\int_{b-\varepsilon}^{b+\varepsilon}A(t)\,dt\to A(b)\qquad(\texttt{tendsto\_slab\_average}),$$
proved from the fundamental theorem of calculus by averaging the left and right difference quotients.

The general relation `LeFibreMeasure μ ν π b l` says: if $\int_{\pi^{-1}S}K\,d\mu\le C\,\nu(S)$ for all small open $S\ni b$, then $\int K\,dl\le C$, for $K\ge0$ lower semicontinuous.

1. $x\mapsto\int F(x,p)\,d\rho$ is lower semicontinuous: Fatou along a sequence.
2. A lower semicontinuous density with slab averages $\le C$ has $A(b)\le C$: otherwise $A>c>C$ on a small open set.
3. Coordinates $\psi(t,p)$ with weight $w(t,p)$: the parametrised mass over $S$ lies inside the slab $\pi^{-1}S$, so (1) and (2) apply. Exact product coordinates are the case $w=1$.
4. Monotonicity, scaling, null-set changes of $\pi$, change of base variable, two successive slab limits, averaging over a family (Tonelli), push-forward.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| fibre measure $d\mu/d\nu$ (Weil) | limit of slab mass / slab volume |
| Fatou with a parameter via liminf of a filter | Fatou along a sequence |

No open steps (no `sorry`). All statements have the original strength.

## Sources
- A. Weil, *Sur la formule de Siegel dans la théorie des groupes classiques*, Acta Math. 113 (1965), no. 6 (cited from memory, not opened).
- L. Nicolaescu, *The coarea formula*, [notes](https://www3.nd.edu/~lnicolae/Coarea.pdf) (search result only).
