# Base change of cohomology

## Original goal
Show that for flat coefficients $M$ the natural map $M\otimes H^n(N,\Phi)\to H^n(N,M\otimes\Phi)$ is bijective, and compare pulled-back cohomology.

## What the rewrite does
* A complex is a list of matrices with $d_{n+1}d_n=0$; base change applies $S\to T$ to entries.
* The map $m\otimes z\mapsto(z_im)_i$ sends cycles to cycles with coefficients in $M$.
* Over fields $\dim\ker d_n=r_n-\mathrm{rk}\,d_n$, and rank is unchanged by field extension, so cycle dimensions are unchanged.

## Original vs. rewrite
| original | rewrite |
|---|---|
| Ext with module-valued sheaf coefficients | kernels of matrices |
| dévissage over acyclic covers | exactness of $M\otimes-$; minors |

Open: flat bijectivity; rank invariance. The map is stated on cycles (not on the quotient by boundaries).

## Sources
[Stacks, flat base change, tag 02KH](https://stacks.math.columbia.edu/tag/02KH).
