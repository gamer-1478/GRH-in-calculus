# Adelic unitary groups

## Original goal
Define the unitary groups on which the automorphic forms of the GRH proof live: the finite adelic
unitary group $G_f$ ($g^*g=1$), its integral subgroup $K_0$, levels, $G=G_\infty\times G_f$, rational
points attached to a hermitian space with a frame, and the mass $\sum 1/\#\mathrm{Stab}$.

## What the rewrite does
Everything is a matrix condition: $U(J)=\{g: g^*Jg=J\}$, levels are conditions on entries.

1. **One place.** A finite adelic matrix is determined by its components. The matrix
   $M\cdot\delta_w+(1-\delta_w)\cdot 1$ has component $M$ at $w$ and $1$ elsewhere, which gives the
   embedding $b=\iota_w(g)$ of $GL_n(E_w)$; multiplicativity is checked component by component.
2. **Split places.** If $\bar w\ne w$, then $\iota_w(g)$ and $\iota_w(k)^*$ live at different places and
   commute. Hence $a=b\,(b^{-1})^*$ satisfies $a^*a=b^{-1}b^*b\,(b^{-1})^*=1$, and $g\mapsto a$ is a
   homomorphism.
3. **Topology.** $GL_n(\mathcal O)$ is open because it is a finite intersection of entry conditions on
   $g,g^{-1}$, and compact because it is the preimage of a box under $g\mapsto(g,g^{-1})$. Congruence
   subgroups of shrinking level shrink to $1$: a neighbourhood of $1$ contains all $g$ with $g-1$ and
   $g^{-1}-1$ small entrywise.
4. **Rational points.** $\gamma\mapsto x^{-1}\gamma x$ with $x^*Jx=\mathrm{diag}(s)$ (at infinity),
   $1$ (finite places); the lattice is $\{y: x^{-1}y\ \text{integral}\}$; the mass is a finite sum over
   double cosets.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| element at $w$ written $1+(g-1)$ placed at $w$ | components prescribed with an idempotent (`placeMatrix`) |
| unitarity of $b(b^{-1})^*$ checked place by place | commutation of elements at $w$ and $\bar w$ |
| congruence subgroups followed along a filter | explicit box neighbourhood of $0$ |

The definitions of the groups themselves are unchanged. No step is left open (nothing compiled).

## Sources
- V. Platonov, A. Rapinchuk, *Algebraic Groups and Number Theory*, ch. 5 (from memory)
- B. Gross, *Algebraic modular forms*, 1999 (from memory)
