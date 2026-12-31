# Class sums, orbit counting and means over compact subgroups

## Original goal
For subgroups $\Gamma,K\subset G$ with finitely many classes $\Gamma\backslash G/K$ and finite
stabilisers $S_g=\Gamma\cap gKg^{-1}$: define $\Sigma_K f=\sum_c f(g_c)/\#S_{g_c}$ and the integral
over $\Gamma\backslash G$ with $\mathrm{vol}\,K=1$ without measure theory; prove change of level
$\Sigma_{L}=[K:L]\,\Sigma_K$, additivity of the integral, the "unfolding" of an orbit count, and
build the mean of a smooth representation over a compact group with its projection properties.

## What the rewrite does
1. **One counting lemma.** A finite group $S$ acts on a finite set $X$, $\varphi:X\to T$ has the
   orbits as fibres, $w(\varphi x)=\#\mathrm{Stab}(x)$. Then $\sum_{y\in T}1/w(y)=\#X/\#S$.
2. **Change of level.** Apply it to $S=S_g$ acting on $X=K/L$ by $s\mapsto g^{-1}sg$: the weights of
   the classes of level $L$ above one class of level $K$ add up to $[K:L]/\#S_g$
   (`sum_inv_card_classAut_fibre`). Conjugation is the substitution $g\mapsto ga$
   (`classSum_comp_mul_right`).
3. **Integral.** $I(f)=[K:K\cap\mathrm{Stab}f]^{-1}\Sigma f$; additivity by choosing one common level.
4. **Orbit unfolding.** Apply the counting lemma to $X=\Gamma e\cap gKe$ with $S=S_g$: orbits are
   the classes of $\Delta\backslash H/L$ above $\Gamma gK$, stabilisers are $\Delta\cap hLh^{-1}$.
5. **Mean.** Let $M_x$ be the largest normal subgroup of $H$ fixing $x$ (finite index, open). Define
   $P x=[H:M_x]^{-1}\sum_{g\in H/M_x}\rho(g)x$; any finite-index level fixing $x$ gives the same
   value. Then $\rho(h)P=P=P\rho(h)$ by permuting cosets, $P$ fixes $H$-invariant vectors, and
   $B(Px,y)=B(Px,Py)=B(x,Py)$ for an invariant scalar product: the orthogonal projection.

## Original vs. rewrite
| original | rewrite |
|---|---|
| change of level by double counting finite transporter sets | orbit-stabiliser mass formula over each class |
| orbit unfolding through indicator functions and point masses | the same counting lemma on the set of points |
| mean defined as a class integral over $H\times H$ | average over $H/M_x$; `map_compactMean` recovers the $H\times H$ integral |

`classSum`, `classIntegral`, `HasFiniteType`, `smoothInvariants` keep their definitions (they are
already weighted finite sums and later files unfold them). `compactMean` has a new definition. The
three lemmas `card_filter_smul_eq_ite_card_classAut`, `classSum_ite_card_classAut`,
`indicator_orbit_eq_sum` are kept although the new proof of `classSum_card_orbit` no longer needs
them. No sorries.

## Sources
* G. Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions* (1971), ch. 3
  (from memory).
* B. Gross, *Algebraic modular forms*, Israel J. Math. 113 (1999) (from memory).
* M. Greenberg, J. Voight, *Lattice methods for algebraic modular forms on classical groups*,
  <https://arxiv.org/pdf/1209.2460> (search result only).
* J.-P. Serre, *Trees*, II.1 / the orbit mass formula $\sum 1/\#\mathrm{Stab}$ (from memory).
