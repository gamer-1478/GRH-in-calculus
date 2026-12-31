# ℓ-adic size: algebraicity, limits of powers, divisibility rate

## Original goal
Three tools for the proof of GRH. (1) A complex number whose $\ell$-adic size stays bounded however $\mathbb C$ is identified with $\bar{\mathbb Q}_\ell$ is algebraic. (2) Roots of unity $\zeta\in\mathbb C_p$ with $\zeta^{q}=\zeta$ are limits of integers $\alpha$ of $\mathbb Q(\sqrt{-d})$, with $\alpha\bar\alpha\to\zeta^{p+1}$. (3) Rules for the valuation $v(x)=\max(0,-\log_\ell|x|)$ and for lengths rescaled by it.

## What the rewrite does
**Algebraicity.** $\bar{\mathbb Q}_\ell$ is uncountable, so has a transcendental $z$. Then $y=\ell^{-n}+z$ is transcendental with $|y|\ge \ell^n-|z|$. If $x$ were transcendental, match $x\mapsto y$ by an isomorphism; $|y|$ exceeds the bound.

**Limits of powers.** With $h=u-1$, $|h|<1$, the binomial theorem gives
$$|u^p-1|\le\max(|p|,|h|)\,|h|,$$
so $|u^{p^n}-1|\le\rho^n|h|$ with $\rho=\max(|p|,|h|)<1$. Also $|w^m-1|\le|w-1|$ for $|w|\le1$. Hence $u^{q^n}\to1$ if $p\mid q$, and $x^{q^n}=y\,(x/y)^{q^n}\to y$ when $x\equiv y$, $y^q=y$.

**Lifting residues.** In the inert case $z\in\mathbb F_{p^2}$ is $a+b\delta$ with $\delta=\sqrt{-d}$, $\delta^p=-\delta$, $a=\frac{z+z^p}{2}$, $b=\frac{z-z^p}{2\delta}$, both in $\mathbb F_p$. So $\alpha=a+b\sqrt{-d}$ lifts $z$ and $\bar\alpha$ lifts $z^p$. The powers $\alpha^{q^n}$ are the approximating integers.

**Valuation.** $|x|=\ell^{-w}$, so inequalities for $v$ are inequalities of exponents. $v(\ell^a m)=a$ for $\ell\nmid m$. Over $O$ with uniformiser $\varpi$, the normalised length is $n\mapsto n\,v(\varpi)$ and $v(u\varpi^n)=n\,v(\varpi)$. $O/I$ is finite: $\ell^m\in I$, and every class is $\sum c_ig_i$ with $c\in(\mathbb Z/\ell^m)^n$.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| density of transcendentals | explicit translate $\ell^{-n}+z$ |
| continuous character of $\mathbb Z_p$ | geometric error estimate |
| fixed points of Frobenius, $m+ne$ | half-sum and half-difference coordinates |
| open ideals in a compact ring | finitely many coordinate vectors mod $\ell^m$ |

No sorries. Not compiled.

## Sources
- J.-P. Serre, *Local Fields*, Ch. II (from memory): Teichmüller representatives as limits of powers.
