# How many rows does a moment-curve frame need after erasures?

Jiming Zhang · Research preprint · [English v06](en/main.pdf) ([source](en/main.tex)) · [中文译稿 v05](zh/main.pdf) ([源码](zh/main.tex)) · [Corrections and changes](ERRATA.md) · [Earlier English v02](../en/main.pdf)

How much redundancy protects polynomial sampling against the worst possible erasures? Fix an integer $k\ge 2$, a degree $D\ge 2$ and retain $\lceil m/k\rceil$ rows out of $m$. A single column basis must be chosen before the retained set is known. Even a consecutive block can force the lower bound, including when its row weights can be adjusted afterwards.

When the directions are design variables, the threshold for a polynomial factor of $\cot(\pi/(4k))^D$ is $m=\Omega(D^{3/2}/\sqrt{\log(D+1)})$. Equally spaced angles suffice without rescaling. Independent uniform angles with unit row normalization attain this order with high probability. For random angles without that normalization, the separate sufficient condition in Section 9 is not claimed necessary. The results concern exact spectral condition numbers, not finite precision or matching arbitrary point clouds.

## Partial Lean verification

[Sources](lean/) · [ZIP](lean-source.zip) · [Build log](clean-build.log) · [Signatures and axioms](audit.log) · [Checksums](SHA256SUMS)

The three modules contain 18 audited declarations using subsets of the standard Lean axioms. Nine support steps in this version:

- [Median122](lean/Check119/Median122.lean): scaling inequalities (`post`, `frobenius`), arc widths (`widths`), interval averages (`segment`) and combining lower bounds (`absorb`).
- [ScanArc119](lean/Check119/ScanArc119.lean): `harmonic` assumes spacing even at zero deficit.
- [P05Sum126](lean/Check119/P05Sum126.lean): `item`, `side` and `finite` include the zero-deficit exception and the finite logarithmic sum under the stated hypotheses.

The other nine declarations do not certify the main results. Deriving the spacing assumptions, converting distances to sines, the geometric and probabilistic estimates and the final asymptotics use written proofs. Internal AI-assisted reviews are not external peer review.

## Reproduction

Compile each standalone source three times, using pdfLaTeX for English or XeLaTeX for Chinese. The translation numbering is independent: Chinese v05 translates English v06. Run the following from this version directory with Lean 4.24.0 via elan:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) covers the original Lean code only, not the manuscripts or dependencies.
