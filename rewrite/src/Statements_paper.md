# Statements.lean: the targets

**What the file does.** It states four claims about zeros of functions $L(s,\chi)=\sum_{n\ge1}\chi(n)n^{-s}$ (continued to all $s\in\mathbb C$) and of $\zeta(s)=\sum n^{-s}$: all nontrivial zeros of $\zeta$ have $\operatorname{Re}s=\tfrac12$; $L(s,\chi)\ne0$ for $\operatorname{Re}s>\tfrac12$ (except the pole at $s=1$); zeros with $0<\operatorname{Re}s<1$ lie on $\operatorname{Re}s=\tfrac12$; the same for primitive $\chi$. These are the final goals of the whole proof.

**The objects.** $\chi$ is a Dirichlet character: a function on $\mathbb Z/N$ that is multiplicative and zero on non-units. $L(s,\chi)$ and $\zeta$ are Mathlib's analytic continuations.

**The argument.** There is none: the file only states definitions (`Prop`s).

**How the rewrite was made.** Verbatim copy of the original. The statements are already in terms of characters on `ZMod N` and complex functions, and they are the target, so their meaning must not change.

**Sources.** None beyond the original repository (https://github.com/lsernau/grh-lean).
