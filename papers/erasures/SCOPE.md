# How many rows does a moment-curve frame need after erasures?

Jiming Zhang · Version 2

The paper studies the spectral condition number of exact real evaluation matrices of homogeneous forms in two variables. Fix an integer $k\ge2$ and degree $D\ge2$. An erasure leaves $\lceil m/k\rceil$ rows of the original $m$ directions. If $m\le kD$, the retained matrix cannot have full column rank. Below, take $m>kD$, $\ell=\log(D+1)$ and $\gamma=\cot(\pi/(4k))$.

## Timing of the choices

One basis is chosen using the full table, before erasure. For every table and every such basis, some cyclically consecutive block satisfies the lower bound even if the rows can be rescaled after seeing the block. The upper bounds use a single basis simultaneously for all retained sets. Changing the basis after erasure would give a different problem.

## Which rows may be scaled?

- With a choice of directions, equally spaced angles and a continuous mean-square orthonormal basis achieve the upper bound without any row scaling. Proposition 10 uses constants depending only on $k$. Its range cutoff can be chosen independently of any probability parameter.
- In the optimized models, with unit row normalization or without scaling, the limiting exponential base is $\gamma$ exactly when $m/D\to\infty$. A polynomial factor of $\gamma^D$ is attainable exactly when $m=\Omega(D^{3/2}/\sqrt{\ell})$.
- For independent uniform angles and unit row normalization, Theorem 1 gives the upper bound with probability at least $1-D^{-s}$ for each fixed $s>0$. Its constants may depend on $k,s$.
- For independent uniform angles without row scaling, Section 9 pays an additional $O_{k,s}(D\sqrt{\ell/m})$ in the logarithmic upper bound. This gives the limiting base for $m/D\to\infty$ and a polynomial factor for $m=\Omega(D^2/\ell)$. The latter condition is sufficient in this comparison. No necessity at that scale follows from it.

In Proposition 5 the determinants of the interpolated vectors at interior gaps are strictly positive. Mixed terms in their expansion need only be nonnegative and can vanish at the boundary. The results give no guarantee for finite-precision computation or for general point matching. Lean checks concern selected identities and inequalities. The full estimates rely on the written proofs.
