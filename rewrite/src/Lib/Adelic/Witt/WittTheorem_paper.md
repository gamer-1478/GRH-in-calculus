# Witt's theorem over fields and over the finite adelic integers

## Original goal
Two frames of vectors with the same Gram matrix for a hermitian form $h(u,v)=u^*Jv$ differ by an
isometry, over a field and over $\hat O$ (all finite places at once). Later integrals use this to move a
frame into a standard position. The file also records how the unipotent "Bessel" group acts on the
frame $(e_1,\dots,e_\varrho,z)$, and builds Eichler isometries.

## What the rewrite does
- **Reflections.** $x\mapsto x-\sigma^{-1}h(v,x)v$ with $\sigma+\bar\sigma=h(v,v)$ preserves $h$, checked
  on two vectors. Columns are matched one at a time. If $h(y,y-x')\ne0$, reflect along $x'-y$.
  Otherwise first reflect along a vector $w$ orthogonal to the matched columns with
  $h(y,w)\ne0\ne h(x',w)$: each condition can be met ($w=J^{-1}L^*e_j$ is dual to the columns), so
  both can.
- **Over $\hat O$.** An orthonormal basis of a hermitian unit comes from the Hilbert 90 file; a unit
  fixed by conjugation is then a norm (the $1\times1$ case).
- **A unit adjustment.** For matrices over a field, $a+(1-ax)c(1-ya)$ is invertible for
  $c=\varphi r$, where $r$ retracts onto $\ker a$ and $\varphi$ maps $\ker a$ to a complement of
  $\mathrm{range}\,a$. Doing this over every residue field and lifting gives the same over $\hat O$, and
  hence an invertible $a$ with $aX=Y$, $a^*Y=X$; multiplying by an orthonormal frame of $a^*a$ makes it
  unitary.
- **Frame action and Eichler maps.** Block computations: frame columns of a unipotent element vanish
  outside the frame rows; an Eichler map keeps $h(x,\cdot)$, so it is inverted by another one.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| quasi-reflection identity on entries | form evaluated on two vectors |
| dual linear forms for the degenerate step | orthogonal complement, two linear forms on it |
| Smith form and diagonal idempotents over $\hat O$ | linear algebra at each residue field, then lift |
| norm theorem from $1\times1$ frame over $\hat O$ | same idea through the adelic orthonormal basis |

No sorries. Not compiled.

## Sources
- D. E. Taylor, *The Geometry of the Classical Groups*, Thm. 7.4 (Witt); cited in
  <https://arxiv.org/pdf/0803.4136> (seen as a search result).
- N. Sprehn, N. Wahl, *Forms over fields and Witt's lemma*, <https://arxiv.org/pdf/1811.12219> (search result).
- R. Jacobowitz, *Hermitian forms over local fields*, Amer. J. Math. 84 (1962) (from memory).
