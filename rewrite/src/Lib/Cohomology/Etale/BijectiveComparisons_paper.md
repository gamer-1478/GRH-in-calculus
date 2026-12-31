# When comparison maps of cochain cohomology are bijective

## Original goal

Given a map of spaces and coefficients between two test settings, decide when $H^n(Y,F)\to H^n(Y',F')$ is bijective for every $n$: it suffices to check covers, fibres, or "universal points". It also builds a cohomology class from a cocycle on tuples of witnesses.

## What the rewrite does

* **Long exact sequences** in source and coefficients (from `Basic`), and two consequences: $\alpha:M_1\to M_2$ is an equivalence iff the quotient has no cohomology; if the subobject has none, the quotient map is an equivalence. Both proved from the sequence.
* **Witnesses.** For a relation $R\subseteq V\times L$, $C_m=\mathbb Z[\{(x,l_1,\dots,l_m): (x,l_i)\in R\}]$ with $\partial=\sum(-1)^j(\text{forget }l_j)$. The sequences $0\to C_{m+1}/\partial\to C_m\to C_m/\partial\to0$ are exact; $n$ connecting maps applied to $x\mapsto[x]$ give the universal class, and a cocycle $y$ gives its push-forward.
* **Five and four lemmas** for comparison maps along short exact sequences (`Comparison.devissage`), using the four/five lemmas of `LongExactSequences`.
* **Čech descent** from the fibre powers $E\times_Y\cdots\times_YE$ to the image of $p:E\to Y$ (stated).
* **Fibres and universal points.** If over every $y$ there is a point $(x,s)$ representing the fibre with the same coefficients, the comparison is bijective. Proved from the fibre criterion: the fibre is represented, so it has no higher cohomology and degree 0 is evaluation at $(x,s)$. Adjunctions are the special case where the universal point is the unit.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| short exact sequence of functors | exactness at each object |
| `IsPullback` | pull-back of point sets |
| Ext long exact sequences | `H.sourceSeq`, `H.coeffSeq` |
| composing extension classes | iterated "lift and apply d" |
| exact functor transport of classes | `H.mapExactFunctor` (dimension shifting) |

**Exact functors and extension classes.** `map_cocycleClass`: maps $q_m$ of witness tuples into $\Phi$ of the old ones commute with $\partial$, so they induce maps $k_m$ of the quotients; by induction on $n$, $\alpha^*\Phi(u_n)=(k_n)_*u_n'$ for the universal classes. `pull_cocycleClass` is the case where $\Phi$ is restriction of tests. `exists_map_extClass_comp`: for a map $(\gamma,y)$ on the quotient parts of two sequences, $y_*x\cdot\beta_*e_T=z_*\delta_Sx$, where $z=\beta\circ z_1$ and $z_1:S_1\to T_1$ is the induced map; all proved. Also restored: the coefficient ladder `Comparison.pull_hom_covariant`, vanishing for a zero source, and representability $h_c\cong\mathrm{Hom}(\psi c,\psi-)$ for fully faithful $\psi$.

**Open (sorries).** $\partial\partial=0$, the contraction giving injectivity, one face computation; `cech_descent_step`, `bijectiveUpTo_of_cech_pred`, `isBijective_of_fibres`; Yoneda transport for represented spaces; disjoint unions, products, acyclic covers; one naturality step in the adjunction case.

## Sources

Cited from memory: R. Godement, *Topologie algébrique et théorie des faisceaux* (Čech complexes); Stacks Project, Čech cohomology and hypercoverings, https://stacks.math.columbia.edu/tag/01ED (a search did not confirm that this tag number is the right one; the related Čech-to-cohomology spectral sequence is tag 01ES, https://stacks.math.columbia.edu/tag/01ES ) ; C. Weibel, *Homological Algebra*, ch. 1.
