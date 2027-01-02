# The module of an idele

## Original goal
Define $|a|$ for an idele $a$ of a number field, prove that it is multiplicative and continuous, that
$|x|=1$ for $x\neq0$ in the field (product formula), that multiplying vectors by a matrix $A$ changes
volume by $|\det A|$, and that the norm of an extension $L/K$ does not change the module. Almost every
later integral over adeles uses these.

## What the rewrite does
$|a|$ is the factor by which $x\mapsto ax$ stretches volume.

- At a copy of $\mathbb C=\mathbb R^2$ the factor is $\|z\|^2$, the determinant of a $2\times2$ matrix.
- At a finite place it is $1/\#(O/aO)$, a count of residues.
- Product formula: absolute values at infinity multiply to $|N(x)|$, and the finite ones to $1/|N(x)|$.
- Index $=1/$module: an idele is a unit idele times finitely many ideles with one coordinate, and both
  sides are multiplicative. A unit has index 1; at one place, a character equal to $q$ on every
  uniformiser $\pi$ is $\|\cdot\|^{-1}$, since $\pi u$ is again a uniformiser for a unit $u$.
- Matrices: a determinant at infinity (block by block) times the finite index.
- Norm: $\mathbb A_{f,L}\cong\mathbb A_{f,K}^{\,n}$ by coordinates in a basis, and multiplication by $y$
  becomes a matrix $M$ with $\det M=N(y)$. The same map has volume factor $|y|_L$ (computed over $L$)
  and $|\det M|_K$ (computed over $K$); evaluate both on a compact open set. Hence $|N y|_K=|y|_L$.
  The original used the finiteness of the class number here.

## Original vs. rewrite
| Original | Rewrite |
|---|---|
| Haar character of an abstract group | volume factor: determinant at infinity, residue count at finite places |
| norm preserves the module, via class group | determinant of the multiplication matrix, one change of coordinates |
| closed-subgroup argument for index = 1/module | finite product over the non-unit places |
| norm of a scalar by density | determinant of a scalar matrix |

No sorries. Not compiled.

## Sources
- J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions* (1950), in Cassels–Fröhlich ch. XV (from memory).
- B. Poonen, *18.786 notes on Tate's thesis*, <https://math.berkeley.edu/~poonen/786/notes.pdf> (seen as a search result).
- A. Weil, *Basic Number Theory*, ch. I §2 (module of an automorphism) and ch. IV (from memory).
