# Decomposition, inertia and cyclotomic characters

## Original goal
Show that decomposition and inertia groups are closed, and compute cyclotomic characters at
Frobenius elements ($=q$) and on inertia ($=1$). These values feed every reciprocity computation.

## What the rewrite does
- A set of automorphisms is closed if each $\sigma$ outside is excluded by its value at one number.
- $\sigma$ preserving $A$ preserves $v(a)\le v(b)$. Some power $\sigma^n$ fixes $x$, so
  $v(x)<v(\sigma x)$ would give $v(\sigma x)\le v(\sigma^n x)=v(x)$. Hence $v(\sigma x)=v(x)$.
- If $x^N=y^N=1$ and $v(x-y)<v(N)$, put $z=x/y$. If $z\ne1$ then $\sum_{i<N}z^i=0$, but each
  $z^i$ is closer to 1 than $N$, so the sum has the size of $N$. So $x=y$.
- Hence $\sigma\zeta=\zeta^q$ at a Frobenius when $v(N)=0$; the $l$-adic character follows level by
  level.
- $\mathbb Q(\zeta_N)$ is the fixed field of the kernel because fixing one primitive $\zeta$ suffices.
  Surjectivity: $\zeta,\zeta^a$ share the irreducible cyclotomic polynomial.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| minimum over a finite orbit of valuations | cycle argument with a power fixing $x$ |
| second-order binomial expansion | geometric sum |
| surjectivity by counting degrees | conjugate roots |

No sorries.

## Sources
L. Washington, *Introduction to Cyclotomic Fields*, ch. 2, cited from memory.
