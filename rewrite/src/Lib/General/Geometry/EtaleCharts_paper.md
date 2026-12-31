# Étale charts, Newton's step and atlases

## Original goal
For a space given only by its solutions in every ring $A$, the original file defined open and
separated spaces and *étale charts*: open pieces carrying $d$ coordinates that behave like local
coordinates. It proved that coordinates are étale exactly when solutions lift uniquely modulo a
square-zero ideal, and that a finite atlas lets one check cohomological statements on small pieces.
This is the local-coordinate calculus used later to differentiate and to compare cohomologies on the
spaces that carry automorphic forms.

## What the rewrite does
A space is the solution set in $A^n$ of finitely many polynomials $F$.

1. **Taylor.** If all products $\varepsilon_i\varepsilon_j$ vanish then
   $p(v+\varepsilon)=p(v)+\sum_i\partial_ip(v)\,\varepsilon_i$ (induction on $p$).
2. **Newton step** (`newton_lift`). If $f(w)=0$ modulo a square-zero ideal and the Jacobian $J$ in the
   unknowns is invertible there, then $w-J^{-1}f(w)$ is the unique solution with the same reduction and
   the same free coordinates. For $\mathbb Z/p^{k+1}\to\mathbb Z/p^k$, $k\ge1$, this is Hensel's lemma
   (`zmod_pow_step_sq_zero` gives the square-zero condition).
3. **Chart.** Choose $m$ equations and $m$ variables; the other $d$ variables are coordinates; a
   multiplier $h$ records that the chosen equations imply the others where $h\ne0$. The chart is where
   $h\det J$ is a unit. `existsUnique_lift` says its coordinates are étale.
4. **Atlas.** If each field-valued solution lies in a chart, the functions $h\det J$ and $F$ generate
   the unit ideal (a maximal ideal containing them would give a solution in no chart), so finitely many
   charts suffice; they cover the points over every local ring.
5. **Closed classes.** A property of unions $\bigcup D(h)$ that obeys the Mayer–Vietoris rule and holds
   on each basic open set holds on every finite union (induction on the number of sets).
6. Coincidence loci are explicit ideals: $(x_i-y_i)$ for affine points, the $2\times2$ minors for
   projective points.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| functor $\mathrm{CommAlg}_k\to\mathrm{Type}$ | solutions of a finite system `AffSys` |
| étale map to $\mathbb A^d$ | invertible Jacobian determinant (`EtaleChart`) |
| formal étaleness | one Newton step |
| open subfunctor | `openLocus`: values generate the unit ideal |
| separated functor | ideals `agreeIdeal`, `minorIdeal` |
| `HasAtlas` | finitely many charts with functions generating $(1)$ |
| classes of $\mathbb Z[V]$ closed under extensions | Mayer–Vietoris classes of finite unions |
| charted scheme | `IsCharted`: an atlas exists |

Open step (1 sorry): the analytic implicit function theorem over $\mathbb C$.

The converse of the lifting criterion (unique lifting implies étale) is not restated: in this model the
Jacobian condition is the definition.

## Sources
- Stacks Project, étale ring maps and the Jacobian criterion, <https://stacks.math.columbia.edu/tag/00U0> (from memory, not opened).
- S. Kelly, *Étale cohomology* lecture notes, <https://www.ms.u-tokyo.ac.jp/~kelly/Course2024EtCoh/2024EtCohNotes02.pdf> (search result only, not opened).
