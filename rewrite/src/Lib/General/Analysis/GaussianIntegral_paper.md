# Matrix length estimates and the complex Gaussian integral

## Original goal
Bounds between matrix entries and the maximal stretching factor $\|A\|$; the inequality
$|\det H|\le2^n|\det\Theta|$ when $0\le H\le\Theta+\Theta^*$; and, for $A$ with $A+A^*>0$,
$$\int_{\mathbb C^n}e^{-x^*A(x-a)}\,\frac{dx}{\pi^n}=\frac1{\det A}.$$
These drive the theta-function (Fock space) computations in the proof of GRH.

## What the rewrite does
1. Norm bounds coordinate by coordinate.
2. **Volume lemma**: if $|Mx|\ge|x|$ for all $x$, then the eigenvalues of $M^*M$ are $\ge1$, so $|\det M|\ge1$.
3. **Ostrowski–Taussky**: write $H=B^*B$, $M=B^{-*}(2\Theta)B^{-1}$. Then $|x|^2\le\mathrm{Re}\,x^*Mx\le|x||Mx|$; apply 2.
4. **Diagonalisation**: $A=H+iK$; in the frame $H=1$ rotate $K$ to a diagonal matrix, giving $A=P^*\,\mathrm{diag}(d)\,P$,
   $d_i=1+i\lambda_i$.
5. **One variable**: $z=x+iy$ splits the integral into two real Gaussians; completing the square the two
   exponential factors cancel, giving $\pi/d$.
6. **$n$ variables**: substitute $y=Px$ (volume factor $|\det P|^2$) and apply Fubini.

## Original vs. rewrite
| original | rewrite |
|---|---|
| eigenvalues of $H^{-1}(\Theta+\Theta)$ via the characteristic polynomial | "lengthening maps enlarge volume" |
| $\det\ne0$ from Ostrowski–Taussky | a null vector would give $v^*(A+A^*)v=0$ |
| 2D Gaussian lemma on $\mathbb R^2$ | product of two 1D Gaussians |
| `one_le_re_of_mem_roots_charpoly_inv_mul` | removed; `one_le_norm_det_of_expanding` |

Sorries: none.

## Sources
- Ostrowski–Taussky for accretive matrices: <https://arxiv.org/pdf/2001.00683>; C. R. Johnson, Trans. AMS 212 (1975),
  <https://www.ams.org/tran/1975-212-00/S0002-9947-1975-0424851-2/>.
