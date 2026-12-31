# Integration on a quotient as integration over a fundamental domain

## Original goal
Give a meaning to $\int_{\Gamma\backslash G} F$ for a $\Gamma$-periodic $F$ on a group $G$, prove that
it does not depend on choices, that $\int_{\Gamma\backslash G}\sum_{\gamma}f(\gamma g)=\int_G f$, that a
group with a discrete subgroup of finite covolume is unimodular, and handle means of periodic
functions over compact quotients. Most of the later proof rests on these facts.

## What the rewrite does
**Fundamental domains.** For discrete $\Gamma$ in a second countable group, take a small open $V\ni 1$
(so $vw^{-1}\in\Gamma$ forces $v=w$) and a dense sequence $x_n$. The set
$D=\bigcup_n\big(Vx_n\setminus\bigcup_{m<n}\Gamma Vx_m\big)$ meets every orbit exactly once
(`exists_tile`). The quotient measure is $\mu|_D$. For $\mathbb Z^n\subset\mathbb R^n$, $D=[0,1)^n$.

**Tiling.** $\int_X f=\sum_{\gamma}\int_D f(\gamma x)\,dx$. From this: a periodic function has the same
integral over any two domains (cut one into translated pieces); $\mathrm{vol}\,D>0$; a domain has
volume at most that of any compact set meeting all orbits; and $Dg$ is again a domain, so
$\Delta(g)\,\mathrm{vol}D=\mathrm{vol}D$, giving unimodularity.

**Non-discrete groups.** $D$ is replaced by a weight $\beta\ge0$ with $\int_H\beta(hx)\,dh=1$. The
substitution $y=hx$ and Tonelli give $\int_X\int_H\beta(x)f(hx)=\int_X f(y)\int_H\beta(h^{-1}y)$.
Existence for proper actions: normalise the positive series
$\sum_n 2^{-n}(1+t_n)^{-1}1_{K_n}$, where $t_n(x)$ is the time the orbit spends in the compact $K_n$.

**Means.** The mean of a periodic $F$ over a compact $B/B_0$ is its average over one period.
Because shifting the period does not change it, two averages of translates can be exchanged; this
gives the two-step mean, pull-back along surjections, and (integrating over a domain and averaging the
shifts) $\frac1{\mathrm{vol}D}\int_D F=$ mean of $F$.

## Original vs. rewrite

| Original | Rewrite |
|---|---|
| arbitrary weight of total mass one (`Classical.epsilon`) | indicator of a fundamental domain when one exists, weight otherwise |
| cutoff for a discrete group from properness | explicit domain from patches and a dense sequence |
| unimodularity from invariance of the quotient law | volume of $D$ and $Dg$ |
| two-step mean by pushing Haar measure forward | exchange of averages of translates |
| mean = average: Haar uniqueness on the quotient | shift the domain, average over shifts |

Open steps: none (no `sorry`).

## Sources
From memory, not consulted here: N. Bourbaki, *Intégration* VII (quotient measures, Weil's formula);
O. Kallenberg, *Probab. Theory Related Fields* 139 (2007) (invariant disintegration by weights).
