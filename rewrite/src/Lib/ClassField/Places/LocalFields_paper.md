# Local fields inside a large Galois extension

## Original goal

Fix a field $\Omega$, a valuation ring $A\subset\Omega$, and a profinite group $\Gamma$ of automorphisms of $\Omega$ with fixed field $K$, such that $A$ is $\Gamma$-stable, $A\cap K$ is a discrete valuation ring and residue fields are finite (class `IsLocalGalois`). The file provides: a Frobenius element exists and $\{\varphi^n\tau : n\ge 0,\ \tau\in I\}$ is dense in $\Gamma$; uniformisers, the valuation on the units of $\Omega$ normalised by $\mathrm{ord}(\pi)=1$, and $\#A_K/(\pi^a)=q^a$; finite subextensions are again local, with $e f=[K':K]$, $q'=q^f$ and $\mathrm{ord}_{K'}=e\cdot \mathrm{ord}_K$; and for each $r\in\mathbb Q/\mathbb Z$ a unique unramified character with value $r$ on Frobenius.

## What the rewrite does

**Orbit polynomials.** For $x\in\Omega$ the orbit $\Gamma x$ is finite and $P_x=\prod_{y\in\Gamma x}(X-y)$ has coefficients in $K$; if $x\in A$, they lie in $A_K=A\cap K$. Reducing $P_x$ modulo the maximal ideal gives a polynomial over the residue field $k$ of $K$ that kills $\bar x$. Hence the residue field of $A$ is algebraic over $k$.

**Frobenius from one generator.** Take finitely many $x_i\in A$. Their residues generate a finite field, which has a primitive element $\bar z$. The $q$-power map of that field fixes $k$, so $\bar z^{\,q}$ is another root of the minimal polynomial of $\bar z$, which divides $\bar P_z$. The roots of $\bar P_z$ are residues of conjugates $gz$, so some $g\in\Gamma$ has $\overline{gz}=\bar z^{\,q}$, hence $g$ acts as $x\mapsto x^q$ on the $\bar x_i$. The sets of such $g$ are closed and nonempty and any finitely many intersect; compactness gives $\varphi\in\Gamma$ acting as Frobenius on the whole residue field.

**Density.** On a finite field $k(\bar x_i)$ every $k$-automorphism is a power of Frobenius, so each $g\in\Gamma$ agrees with some $\varphi^n$ on the residues, with $n$ below the degree of that field; by taking $n$ in a larger multiple one gets it on any finite set of points of $\Omega$. Thus $\varphi^{-n}g$ is approximately in inertia, and compactness turns "approximately on finite sets" into membership in the closure.

**Normalised valuation.** In a DVR every $x\in K^\times$ is $u\pi^m$. The quotient $A_K/\pi^a$ is filtered by $a$ steps each isomorphic to the residue field, giving $q^a$. For $x\in\Omega^\times$ some power $x^n$ has the valuation of an element of $K$; the ratio $m/n$ is additive in $x$ (compare $x^{n}$, $y^{n'}$ and $(xy)^{n''}$ in a common power), which defines $\mathrm{ord}:\Omega^\times\to\mathbb Q$ directly from numerators and denominators.

**$ef=n$.** Let $O\subset O'$ be the DVRs of $K\subset K'$ and $\pi=u\pi'^{e}$. Then $O'$ is finite free over $O$ of rank $n=[K':K]$, so $O'/\pi O'$ has $(\#k)^{n}$ elements (choose a basis and count coordinatewise). On the other hand it is $O'/\pi'^{e}$, with $(\#k')^{e}=(\#k)^{fe}$ elements. Hence $ef=n$, with no appeal to ideal factorisation.

**Unramified characters.** In the cyclotomic character modulo $q^m-1$, Frobenius maps to the class of $q$, of order $m$. Composing with a homomorphism from the cyclic group $\langle q\rangle$ into $\mathbb Q/\mathbb Z$ gives a continuous character with the prescribed value $r$ of order $m$, trivial on inertia. Uniqueness is density.

## Original vs. rewrite

| Topic | Original | Rewrite |
|---|---|---|
| Frobenius | invariant subring lemmas for valuation rings (Mathlib Frobenius API) | orbit polynomial, primitive element, compactness |
| Density | through an equivalent residue-action predicate | finite residue fields have cyclic Galois groups, plus compactness |
| $\#O/\pi^a$, $\mathrm{ord}$ | index lemmas | filtration count; additive $\mathrm{ord}$ built from $m/n$ |
| $ef=n$ | as in the original's local-extension theorem | count $O'/\pi O'$ two ways |
| Removed private helpers | `isInvariantSubring_valRingBelow_of_forall_mem_decompGroup`, `isFrob_iff_forall_smul_residue_eq_pow`, `ordRat_eq_nsmul_ordRat_of_valuationVia_eq_zpow`, `index_le_of_isFrob_pow_mem` | replaced by private lemmas |
| Sorries | | none (nothing has been compiled) |

All exported statements are unchanged.

## Sources

- J.-P. Serre, *Local Fields*, Ch. I-II (structure of DVRs, $\sum e_if_i=n$): [copy found by search](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Serre-Local.pdf); the chapter content is cited from memory.
- [Weil group](https://en.wikipedia.org/wiki/Weil_group) (density of integral powers of Frobenius times inertia); seen as a search result.
- [Finite extensions of local fields](https://en.wikipedia.org/wiki/Finite_extensions_of_local_fields); seen as a search result.
