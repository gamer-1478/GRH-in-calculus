# Ideles, ideal classes and finite index

## Original goal
Set up finite ideles (the bookkeeping of all $p$-adic completions at once), relate them to fractional
ideals and the class group, and show that an open subgroup containing the totally positive numbers
has finite index. This is the finiteness behind ray class groups and class field theory.

## What the rewrite does
An idele is a vector $(a_v)$, $a_v\in K_v^\times$, with $v(a_v)=1$ for almost all $v$ (because
$a_v$ and $a_v^{-1}$ are both integral there and multiply to 1).

1. **Congruence neighbourhoods.** Every neighbourhood of $1$ contains all unit ideles
   $a=1+Ny$, $y$ integral. Then $a^{-1}=1+N(-a^{-1}y)$, so these form subgroups and the group is
   nonarchimedean. A unit idele equal to $1$ at the primes dividing $N$ is of this form, which gives
   the finite set of places needed for closed subgroups and unramifiedness.
2. **Divisor.** $\mathrm{ord}_w(a)=-\log v_w(a_w)$ is additive; $d(a)=\prod w^{\mathrm{ord}_w a}$.
   For $x=a/b$ the exponents of $(x)$ are read from $(x)(b)=(a)$.
3. **Classes.** $\ker(a\mapsto[d(a)])=K^\times\cdot\prod(\text{units})$.
4. **Finite index.** $a=x\,u\,r$ with $r$ a class representative. Replace $x$ by a representative of
   its sign pattern and $u$ by one of the finitely many cosets of $H$ (compactness). So
   $\text{signs}\times\text{units}/H\times\text{classes}$ surjects onto the quotient.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| compactness cover to get finitely many places | explicit modulus $N$ and the primes dividing it |
| chain of three relative indices | one surjection from a finite product |
| nonarchimedean by embedding a compact group | explicit congruence subgroups |
| range-of-kernels definition of units outside $S$ | condition on coordinates |

New: `exists_congruence_subset`. No sorries.

## Sources
Cassels–Fröhlich ch. II (ideles, class group) and Neukirch ch. VI §1, cited from memory.
