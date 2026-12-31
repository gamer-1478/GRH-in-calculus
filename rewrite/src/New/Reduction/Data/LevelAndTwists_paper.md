# LevelAndTwists: weights, the level $N$, characters of $U(1)$, twists

## Original goal
(i) Bound the weights $\kappa$ and $\kappa_j=\kappa+(j+\tfrac12)\Delta$: $a/x_1\le\kappa\le b$, $\kappa+x^{42}\le2b$,
$\log\kappa_j\le\log\kappa+1/x$. (ii) Define the row parameter of the Harish-Chandra data and bound the level $N$:
$m\log b\le\log N\le30\,m\log b$, $N\equiv1\pmod{q_1d}$. (iii) Define tame characters of $U(1)(\mathbb A)$ of weight $0$,
twists (tame part nontrivial on a finite set $Q$ of places), $m$-fold twists (all powers $\vartheta^n$, $1\le n\le m$, twists), the
characters $\mu_j^0=\mu^\flat(\upsilon^{-\Delta}\chi)^j$ and $\mu_j^0\vartheta^j$ of the chain of lifts.

## What the rewrite does
* (i),(ii): explicit real inequalities (floor-free division $a/x_1$, $e^{y}\ge1+y$), plus the proved
  `log_N_mem_Icc` (from $\log N_-\in[mL,24mL]$ and $\sqrt L\le 6mL$).
* (iii) **Model of automorphic characters.** A character of weight $e\in\mathbb Z^\Phi$ and tame part $\psi$ is the pair $(e,\psi)$,
  acting as $(z,u)\mapsto\prod_{v}z_v^{e(v)}\prod_w\psi_w(u_w)$ on $(S^1)^\Phi\times\prod_w(\mathbb Z/\ell_w)^\times$: a power map
  $z\mapsto z^n$ on the circle at each infinite place and a Dirichlet character at each finite place. Group law = pointwise
  (`AutChar` is a product group). Finite places of degree one are triples $(\ell,\sqrt{-d}\bmod\ell,\zeta\bmod\ell)$; conjugation is
  $(\ell,s,r)\mapsto(\ell,-s,r^{-1})$. Automorphy = triviality on the norm-one units $\zeta^k$ (`IsAutomorphic`).
  Powers of a twist act on the weight by multiplication and on the tame part by $\psi\mapsto\psi^n$ (an action on angles).
* The characters $\chi_0,\chi_M$ (Hecke characters from `ChosenPlaces`) enter as the structure `ChosenChars`; the lemma
  `untwistedLiftChar_hasWeight` is then bookkeeping in $\mathbb Z^\Phi\times$ Dirichlet characters.

| original | rewrite |
|---|---|
| `AutChar E`, `HasWeight` | `(Φ → ℤ) × (∀ w, MulChar (ZMod ℓ_w) ℂ)`, `HasWeight` = equality of components |
| `FinPlace E`, `ResField` | triples $(\ell,\sqrt{-d},\zeta)$ mod $\ell$; `ZMod ℓ` |
| `chiZero`, `chiM` (constants of the file ChosenPlaces) | fields of `ChosenChars D` |
Open (sorry): `weight_ge_one`, `sandwich_weight`, `shiftedWeight` bound, `log_shiftedWeight_le`, `sandwich_bigOmega`, `sandwich_rootDisc`,
`conductor_le_b`, `N_modEq_one`, `sandwich_logN`, `TameChar.pow.automorphic`.

## Sources
* Tate, *Fourier analysis in number fields and Hecke's zeta functions* (characters of $\mathbb A^\times/F^\times$ as Fourier analysis on circles × finite groups).
* Weil, *On a certain type of characters of the idèle class group of an algebraic number field* (algebraic Hecke characters = weights + conductor).
