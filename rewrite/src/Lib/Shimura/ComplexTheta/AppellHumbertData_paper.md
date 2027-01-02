# Entire functions with an exponential quasi-period rule

## Original goal
Set up theta functions on a complex torus $V/L$ ($V\cong\mathbb C^n$, $L$ a lattice of rank $2n$): entire $f$ with
$f(z+l)=\chi(l)\,e^{B(l,z)+B(l,l)/2}f(z)$, where $B(u,v)$ is real-linear in $u$, complex-linear in $v$. Define the alternating form
$E(u,v)=\operatorname{Im}(B(u,v)-B(v,u))/2\pi$, the dual lattice, the twisted translations, and prove the facts the theta-function theory rests on. The proof of GRH uses these to build projective models of the Shimura varieties.

## What the rewrite does
Everything is an identity between exponents.
1. Twisted translations $T_af(z)=e^{-(B(a,z)+B(a,a)/2)}f(z+a)$ satisfy, for any $B$, $T_uT_v=e^{(B(u,v)-B(v,u))/2}T_{u+v}$. With $\operatorname{Re}B$ symmetric this is $e^{\pi iE(u,v)}$, giving the commutator $e^{2\pi iE(u,v)}$.
2. Data $(B,\chi)$ add, negate and take powers; $E$ is integral on $L$; theta functions multiply.
3. From constant logarithmic derivatives, the factor of automorphy is integrated; additivity in $l$ follows from comparing $f(z+l+m)/f(z)$ in two steps.
4. $V/L$ is compact: image of the box of fractional coordinates. The dual lattice is spanned by the dual basis; the characters $e^{2\pi iE(x,a)}$ separate points of $V/L$.
5. On a complex line with $E(u,iu)\le0$, $e^{-t^2B(u,u)/2}f(tu)$ is entire and bounded, so constant (Liouville).
6. No zeros: apply 5 to $f$ or $1/f$ on every line. This gives $E(z,iz)=0$; since $E(iu,iv)=E(u,v)$, polarising gives $E=0$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| `thetaSpace` built from a closed-under-combinations helper | submodule of functions given by the two conditions |
| dual lattice as a copy of Mathlib's dual submodule | vectors with $E(v,l)\in\mathbb Z$ |
| Riemann form positivity on the sphere by a filter argument | explicit bound $|E(u,v)|\le\|B\|\|u\|\|v\|/\pi$ and a minimum $c\|u\|^2$ |
| zero-free case by polarising $\operatorname{Re}B(z,z)=\operatorname{Im}B(iz,z)$ | $E(z,iz)=0$ and $J$-invariance of $E$ |

No sorries (not compiled).

## Sources
- D. Mumford, *Abelian Varieties*, §§1–2 (cited from memory).
- C. Birkenhake, H. Lange, *Complex Abelian Varieties*, Ch. 2–3 (cited from memory).
- A. Beauville, *Theta functions, old and new* (seen only as a search result): https://math.univ-cotedazur.fr/~beauvill/pubs/thetaon.pdf
