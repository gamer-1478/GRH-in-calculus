# Frobenius orbits and self-conjugate places

## Original goal
Facts about the map $x\mapsto x^q$ on roots of polynomials over finite fields (used for characters of
$\mathrm{GL}_n$ over finite fields), and about primes of a CM field fixed by conjugation: if the field
contains a 5040-th root of unity, their norm is $r^2$ with $r\equiv3 \pmod 4$, so primes of prime
norm split.

## What the rewrite does
* **Order of Frobenius.** On a field with $Q^f$ elements, $z^{Q^n}=z$ for all $z$ iff $f\mid n$: a
  remainder $0<r<f$ would give $X^{Q^r}-X$ more roots than its degree. Applied to $k(x)$ this gives
  $x^{q^n}=x\iff \deg P\mid n$.
* **One cycle.** $x^{q^a}=x^{q^b}\iff a\equiv b$ by cancelling the injective $z\mapsto z^{q^a}$;
  counting $d$ distinct roots gives all roots with multiplicity.
* **Involution of a residue field.** $z\mapsto\big(\tfrac{z+\bar z}{2},\tfrac{z-\bar z}{2i}\big)$ splits
  $k\cong F\times F$; $-1$ is not a square in $F$, so $|F|\equiv3\pmod4$.
* A self-conjugate place of prime norm has residue field $\mathbb Z/p$, so $y\equiv n\equiv\bar y$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| divisibility criterion for $X^{q^n}-X$ (Mathlib) | root counting on $k(x)$ |
| induction on two exponents | cancellation of one injective map |
| residue class as multiple of $1$ | bijection with $\mathbb Z/p$ |

No sorries.

## Sources
* Standard finite field theory (Lidl–Niederreiter, *Finite Fields*, Thm. 2.14; from memory, not opened).
