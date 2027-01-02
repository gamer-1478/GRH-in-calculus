# Coordinates of adelic unitary groups: places and blocks

## Original goal
Let `E` be a CM field and `G_f = {g ∈ GL_n(𝔸_f) : gᴴ g = 1}`. The file records how an element is
determined by its components `g_w`, which elements are supported at a set of places, how `GL_n(E_w)`
embeds at a split place, and how hermitian spaces with a point are summed, relabelled, negated and
moved.

## What the rewrite does
Everything is read in coordinates.

**Places.** Unitarity says `g = (g⁻¹)ᴴ`, so `g_w̄` is the conjugate transpose of `g_w⁻¹`. Hence
`g_w̄` is integral (or trivial) exactly when `g_w` is, and supports are stable under conjugation.
Keeping the components on `S ∪ S̄` is `g ↦ e g + (1-e)` with `e` the indicator idempotent of `S ∪ S̄`.

- Two elements supported on `S ∪ S̄` that agree on `S`: their quotient `g⁻¹k` is both supported on
  `S ∪ S̄` and trivial on `S`, so every component is `1`.
- Generation by `K_0` and local elements: first, induction on a finite set `S` shows that everything
  supported on `S ∪ S̄` lies in `H` (split off one pair `v, v̄`). Then for any `g`, take `T` the
  finite set of non-integral places: `g = g_T · (g_T⁻¹ g)` with `g_T⁻¹ g ∈ K_0`.
- The embedding of `∏_{w∈S} GL_n(E_w)`: identities about it are identities of homomorphisms from a
  finite product, checked on one factor at a time.

**Blocks.** `diag(g,h)` is a matrix identity; relabelling is `submatrix` along a bijection; the adelic
Gram condition is checked at infinity and at the finite places separately.

**Signed spaces.** Pick `ε ∈ Ô^×` with `ε̄ε = -1` (a norm; from the previous file). The idele
`ν = (1, ε)` has `ν̄ν = (1,-1)`, so scaling a coordinate by `ν` changes the sign of the form at the
finite places while leaving infinity alone. This gives the spaces `diag(s)` and `-J`.

## Original vs. rewrite

| Step | Original | Rewrite |
|---|---|---|
| equality of supported elements | case split on places | quotient is supported and trivial |
| generation | induction on non-integral places | induction on supports, then one integral cut |
| products of local groups | remove one factor from a `noncommProd` | compare homomorphisms on factors |
| unit of norm `-1` | built from an element and its inverse | the chosen unit itself |
| `blockGL` | value and inverse written out | units of a matrix-valued homomorphism |

Statements and names are unchanged.

## Sources
- Restricted products and integral points: MIT 18.785 lecture 25,
  https://math.mit.edu/classes/18.785/2018fa/LectureNotes25.pdf (search result).
- Split places of a unitary group: Bessel periods on U(2,1)×U(1,1), §2.3.2,
  https://arxiv.org/pdf/2309.08490 (search result).
- Scharlau, *Quadratic and Hermitian Forms*, for orthogonal sums and scaling (from memory).
