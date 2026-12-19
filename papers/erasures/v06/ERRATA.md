# Correction to “How many rows does a moment-curve frame need after erasures?”

In the English version v02, page 6, immediately before (9), the endpoints are parametrized by tan(c ± β). The hypotheses must include **0 < β and |c| + β < π/2**. The first inequality was omitted.

Indeed, c = 0 and β = −3π/4 give ordered endpoints −1 and 1. The left side of (9) is √2 and the proposed right side is −√2. With the stated positive half-width, both endpoint cosines are positive, the tangent difference is positive and the distances to i are the corresponding secants. Their sum divided by the interval length is cos(c)/sin(β), as required.

The shorter arcs, transformed arcs and symmetric arc used in the proof all have positive half-widths within this chart. The theorem statements and bounds are unchanged. Version v03 also specifies a global minimum with v = 0 in the proof of Lemma 8 and clarifies the scope of the Fourier matrix comparisons.

## Condition numbers in the Fourier comparison

Version v05 restricts the comparison in Section 1 to submatrices with at least as many rows as columns. For an r × q matrix, [Shah and Urschel, v3, Corollary 1.2 and the definition above it](https://arxiv.org/pdf/2604.15135v3#page=2) divide the largest singular value by the singular value of index min(r,q). Our full-column-rank convention gives infinity whenever r < q. In particular, one row and N/2 consecutive columns of a Fourier matrix of even order N ≥ 4 give condition number 1 in their convention and infinity in ours.

For r ≥ q and r/N fixed in (0,1), cyclically contiguous columns and arbitrary rows give an upper bound on the log condition number with an integral main term and an O(1) error. If both index sets are cyclically contiguous, the sharper upper bound subtracts (log N)/2. Square blocks with both index sets cyclically contiguous attain the latter bound up to O(1). These comparisons are background. The proofs use neither estimate.

## Scope of verification

Version v05 corrects the description of the single-term check in v04. The original estimate log(d/(d−e)) ≤ 1/q takes positive real h and q and 0 ≤ e ≤ h. It requires hq ≤ d−e **even when e = 0**. The supplementary check takes d,h > 0 and a positive integer q. It requires this spacing only when e > 0, since a zero distance deficit contributes log 1.

With q = |i−j| and those hypotheses for each i other than the fixed anchor j among D+1 indices, the supplementary verification proves the finite sum of log(dᵢ/(dᵢ−eᵢ)) is at most 2(1 + log D). Obtaining these inputs from the angles and rounded ranks and converting distances to sines remain paper arguments. The numbered conclusions are unchanged.

## Fixed row weights in the single-table comparison

Version v06 clarifies Sections 1 and 9. If B has full column rank and already includes the chosen row weights, the columns of B(BᵀB)⁻¹ᐟ² are orthonormal. This operation keeps the row weights fixed. Requiring unit rows after changing the basis can prevent condition number one.

For example, take degree 2, retention parameter 2 and seven observations. Keep the four angles 0, 0, π/4 and π/2. These rows have rank three. In any new basis, normalizing them gives unit vectors u, u, v and w. The column Gram matrix has trace four and largest eigenvalue at least two by testing u. Its smallest eigenvalue is at most one, so the condition number is at least √2. The common-basis results do not use this single-table comparison.

The Fourier identification in Section 1 takes m ≥ D+1 on the half-turn grid. For an unnormalized contiguous Fourier block H of a matrix of order n, the prolate limit uses H*H/n after centering by phases, first keeping the column count fixed. The original and supplementary grid checks use positions in sorted order. They have different spacing assumptions at zero deficit as detailed above.
