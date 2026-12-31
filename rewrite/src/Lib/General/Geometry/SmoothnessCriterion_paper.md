# Smoothness near an arc from the Jacobian matrix

## Original goal
To show that a moduli variety $X$ over a normal ring $R$ is smooth of dimension $d$ near an "arc"
(a point with values in a valuation ring $V\subset\mathbb C$, joining characteristic 0 to characteristic
$p$), from two facts: the tangent space at the reduction has dimension $\le d$, and there is a
$d$-dimensional holomorphic family of complex points with no first-order constancy. It is used for the
universal family of the theta moduli problem.

## What the rewrite does
$X$ is a polynomial system $F=0$ in $n$ unknowns; the arc is a solution $a\in V^n$; the tangent space
at the closed point $\bar a=\vartheta(a)$ is $\ker J_F(\bar a)$; the family is an analytic
$\xi:\mathbb C^d\to\mathbb C^n$ with $D\xi(w_0)$ injective, $\xi(w_0)=a$, $F(\xi(w))=0$, and every
polynomial vanishing at $\xi(w_0)$ vanishes nearby.

Result (`exists_landsIn_smoothOfRelativeDimension`): there are $n-d$ equations and $n-d$ unknowns with
a unit Jacobian minor on the arc which generate the whole system after inverting a unit, that is, an
étale chart of dimension $d$ (`EtaleChart`) containing $a$. Smoothness (unique lifting) is then
`EtaleChart.existsUnique_lift`.

Steps:
1. Rank–nullity gives $\mathrm{rank}\,J_F(\bar a)\ge n-d$, so some $(n-d)$-minor is nonzero mod the
   maximal ideal, hence a unit in $V$ and nonzero in $\mathbb C$.
2. Differentiating $f_r(\xi(w))=0$ gives $J\,D\xi\,v=0$. If the other $d$ components of $D\xi\,v$
   vanish, the invertible block forces $D\xi\,v=0$, so $v=0$.
3. By the inverse function theorem these $d$ coordinates of $\xi(w)$ fill a neighbourhood. A polynomial
   $Q$ in them vanishing on the arc therefore vanishes on an open set, so $Q=0$: they are
   algebraically independent.
4. Normality of $R$: the chosen equations generate the rest (**open**, `sorry`).

A version for the chart $X_i=1$ of a projective zero set is `exists_etaleChart_of_projVar`.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| scheme over $R$ | polynomial system (affine chart) |
| tangent bound via dual numbers | kernel of the Jacobian matrix |
| relative differentials, unramifiedness | nonzero Jacobian minor |
| holomorphic immersion into points of a scheme | analytic $\xi:\mathbb C^d\to\mathbb C^n$, $D\xi$ injective |
| dominance of the coordinate map | inverse function theorem |
| étale over a normal domain | the remaining sorry |

## Sources
- Stacks Project, Lemma 01V9 (differential criterion of smoothness), https://stacks.math.columbia.edu/tag/01V9
  (found by search; only the summary seen).
- Stacks Project, étale algebras over normal rings are normal (tag 033C; cited from memory).
