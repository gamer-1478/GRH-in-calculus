# Primes of algebraic numbers and of $p$-adic embeddings

## Original goal
Describe the places of an extension of a number field as valuation subrings over primes: they induce
the right valuation, almost all have trivial inertia on a given open subgroup, the Galois group is
transitive on them; a $p$-adic embedding defines a prime and extends to adeles; $g\,e\,f=n$.

## What the rewrite does
- A root of a monic equation with integral coefficients is integral, by comparing the leading term
  with the rest. This gives integrality of algebraic integers and the existence of a prime under a
  nontrivial valuation.
- $A$ over $v$ induces the $v$-adic order: $x=a/s$ with $s\notin v$, or $1/x=a/s$ with $a\in v$.
- **Finite ramification.** An open subgroup contains all $\sigma$ fixing finitely many numbers, which
  may be taken to be algebraic integers $y$. Inertia gives $\sigma y\equiv y$; if $\sigma y\ne y$
  the prime divides one of the finitely many differences of conjugates.
- **Transitivity.** Primes of $\mathcal O_\Omega$ over $v$ are conjugate (Mathlib); two places are
  then compared on the number field $K(x)$.
- **Extension of $\sigma$.** $x\in\mathfrak p^n$ implies $|\sigma x|\le|\sigma\pi|^n$, so $\sigma$
  extends by limits. $|\sigma x|\le1$ passes to limits of integral elements; dividing by $\pi$ and
  inverting gives $|\varphi t|\le1 \iff v(t)\le1$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| localisation is a maximal valuation ring | fractions $a/s$ |
| cluster points of inertia groups in $\Gamma$ | differences of conjugates of finitely many integers |
| equivalence of absolute values as real powers | congruences $\mathfrak p^n$ and closure of integers |
| norm of $v$ as test element | any nonzero element of $v$ |

Existence of a place over $v$ (Chevalley), transitivity and $g\,e\,f=n$ rest on Mathlib theorems.
No sorries.

## Sources
J. Neukirch, *Algebraic Number Theory*, ch. I §8–9 and ch. II §8, cited from memory.
