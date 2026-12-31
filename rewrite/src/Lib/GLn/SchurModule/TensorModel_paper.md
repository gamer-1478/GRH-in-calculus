# The Weyl module inside tensors

## Original goal

Embed the Weyl module in the space of vectors indexed by column fillings (increasing row sequences in each column), integrally split, compatibly with the action of matrices, and identify its image.

## What the rewrite does

Matrix algebra with one integer matrix $E$, whose row $T$ holds the coordinates of the product of minors $\Delta_T$ in the standard basis $b_i$.

- Cauchy–Binet in each column, then multilinearity over columns, heights and places:
$$\Delta_U(zy)=\sum_T M(z)_{UT}\,\Delta_T(y),\qquad M(z)_{UT}=\prod_{\text{columns}}\det z_{U T}.$$
- Comparing the two expansions gives $E\,S_\kappa(z)=M(z)\,E$.
- **Explicit left inverse.** Taking $z=1$ with $U$ a standard filling gives $b_i=\sum_T Q_{iT}\Delta_T$ with $Q_{iT}$ the minors of the identity, so $QE=1$ by independence of the $b_i$.
- **Image over an infinite field.** A linear form vanishing on all evaluation vectors $(b_i(y))_i$ gives a polynomial $\sum c_ib_i$ vanishing everywhere, so it is zero; hence those vectors span, and their images span the image of $E$.
- **Integrality.** If $v\in\mathbb Z^{T}$ equals $E\eta$ with $\eta$ rational, then $\eta=Qv$ is integral.

## Original vs. rewrite

| Object | Concrete model | Open sorries |
|---|---|---|
| Weyl module in tensors | column space of the integer matrix $E$ | 0 |
| equivariance | $E\,S(z)=M(z)\,E$ | 0 |
| saturation | explicit integer $Q$ with $QE=1$ | 0 |

All exported names and statements are unchanged. Nothing has been compiled.

## Sources

- Cauchy–Binet formula (classical, from memory); the project's `New.det_mul_eq_sum_minors`.
- [Akin, Buchsbaum, Weyman 1982](https://jerzyweyman.com/wp-content/uploads/2022/11/Publ1-Schur-Functors-and-Schur-Complexes.pdf) (search result only): Schur modules inside tensor products of exterior powers, background.
