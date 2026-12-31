# Moduli, residue functions, and a recurrence lemma

## Original goal
Handle the level modulus $M^cQ$ (chosen places and twist places), express a translate of the vacuum vector through indicator functions of residue classes, and prove: if $\prod(T-a_i)=0$ with $a_i\ne0$ and $\prod(ST^k-\alpha_ia_i^k)=0$ for all $k>0$, then $\prod(S-\alpha_i)=0$.

## What the rewrite does
* A modulus is a finite list of degree-one primes with exponents; $O/\mathfrak m=\prod\mathbb Z/\ell_i^{e_i}$.
* A residue datum is $f$ of the reductions of $\ell$-adic matrices, $0$ on non-integral ones.
* The vacuum translate is the finite Fourier identity $e(x\cdot y/N)=\sum_T e(x\cdot T/N)\,1_{y=T}$.
* Recurrence lemma: the product, as a function of $k$, equals $L(M^kE)$ with $M$ a Kronecker product of companion matrices. $M$ is invertible, so the constant term of its characteristic polynomial is nonzero; Cayley–Hamilton expresses the value at $k=0$ through the values at $k>0$.

## Original vs. rewrite
| original | rewrite |
|---|---|
| ideals of $\mathcal O_E$ | lists of primes with exponents |
| adelic Schwartz–Bruhat function | function of $\ell$-adic matrices |
| Heisenberg operators | additive characters of $\mathbb Z/N$ |
| tensor power of $K[X]/(q)$ | Kronecker product of companion matrices |

Open: CRT for matrices; local constancy and compact support; block computation $D^k$; invertibility of $M$. The original's compatibility with unitary-group reduction and the Weil-operator identity are not reproduced.

## Sources
Cayley–Hamilton and linear recurrences; standard.
