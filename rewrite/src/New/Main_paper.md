# New/Main.lean — from non-vanishing for Re s > 1/2 to zeros on the critical line

## Original goal
Given that no Dirichlet L-function vanishes for $\operatorname{Re} s>1/2$, show that every zero in $0<\operatorname{Re}s<1$ lies on $\operatorname{Re}s=1/2$, and the same for the nontrivial zeros of $\zeta$. The original quoted Mathlib's functional equation.

## What the rewrite does
* The symmetry is isolated as an explicit theta computation: $\theta_\chi(t)=\sum_{n\in\mathbb Z}\chi(n)n^a e^{-\pi n^2t/N}$ (`thetaChi`) satisfies a $t\mapsto 1/t$ law by Poisson summation (`thetaChi_inv`, sorry: Poisson for the twisted Gaussian).
* $\Gamma_{\mathbb R}(s)=\int_0^\infty t^{s/2-1}e^{-\pi t}dt$ (`gammaR_eq_integral`, sorry: substitution $u=\pi t$ in Euler's integral) is the Mellin kernel; its non-vanishing for $\operatorname{Re}s>0$ transfers zeros.
* `reflect_zero`: a zero $s$ of $L(\cdot,\chi)$ with $\operatorname{Re}s>0$, $s\neq1$ gives a zero $1-s$ of $L(\cdot,\bar\chi)$ (Mellin transform of the theta law; the finite Euler factors of imprimitive characters are taken from Mathlib).
* `re_le_half_of_zero`, `re_eq_half_of_both_le`: the final step is the real inequality pair $x\le\frac12$, $1-x\le\frac12\Rightarrow x=\frac12$. `zeta_zeros_on_line` applies it to $\zeta=L(\cdot,1)$ with $\Gamma_{\mathbb R}$ removing the trivial zeros.

## Original vs rewrite
| original | rewrite |
|---|---|
| Mathlib completed zeta / `gammaFactor` as black box | explicit theta sum + Mellin integral for $\Gamma_{\mathbb R}$ (`thetaChi`, `gammaR_eq_integral`) |
| `linarith` on real parts | named real lemma `re_eq_half_of_both_le` |

Open: `thetaChi_inv`, `gammaR_eq_integral` (2 sorries); `reflect_zero` still calls Mathlib's `gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero` for the Mellin step.

## Sources
* Sutherland, MIT 18.785 Lecture 17, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes17.pdf>
* Conrad, CTNT 2018 notes on Dirichlet L-functions and GRH, <https://ctnt-summer.math.uconn.edu/wp-content/uploads/sites/1632/2018/05/ctnt2018-DirichletLfnGRH-Day1.pdf>
* Riemann (1859); Davenport, *Multiplicative Number Theory*, Ch. 9.
