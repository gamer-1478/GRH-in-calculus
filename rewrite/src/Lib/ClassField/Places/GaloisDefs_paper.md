# Places, Frobenius and inertia

## Original goal
Fix the vocabulary of Galois theory used throughout the proof: primes of the field of all algebraic
numbers, the symmetries that preserve a given prime, Frobenius elements, inertia, cyclotomic
characters.

## What the rewrite does
- $\Omega=\{z\in\mathbb C : P(z)=0 \text{ for some } P\in\mathbb Q[X]\setminus\{0\}\}$. A symmetry is a
  permutation of these numbers preserving sums and products.
- A place $A\subset\Omega$ contains $x$ or $x^{-1}$ for every $x\ne0$: it records divisibility by one
  prime. $x$ is divisible by the prime iff $x=0$ or $x^{-1}\notin A$.
- That description is visibly unchanged when the same $g$ is applied to $A$ and to $x$; every
  conjugation statement follows.
- $\sigma$ is Frobenius for $q$ when $\sigma A=A$ and $\sigma x\equiv x^q$. The identity
  $\sigma\tau x-x^{qq'}=\sigma(\tau x-x^{q'})+\big(\sigma(x^{q'})-x^{q'q}\big)$
  and the ultrametric inequality give: exponents multiply. With $q=1$ this shows inertia is a group,
  and two Frobenius elements differ by inertia.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| an abstract algebraic closure of $\mathbb Q$ | algebraic numbers inside $\mathbb C$ (`Ω.toComplex`) |
| maximal ideal statements through equivalence of valuations | the test $x=0\lor x^{-1}\notin A$ |

No sorries.

## Sources
J. Neukirch, *Algebraic Number Theory*, ch. II §9 (decomposition and inertia), cited from memory.
Krull topology by finite layers: notes of M. Ruiter,
https://users.math.msu.edu/users/ruiterj2/math/Documents/Notes%20and%20talks/Infinite%20Galois%20Theory.pdf
(seen as a search result only).
