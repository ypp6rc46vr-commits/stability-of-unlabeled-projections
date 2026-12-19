# How many rows does a moment-curve frame need after erasures?

Jiming Zhang · **[Current paper and proof package](v06/)** · [English PDF](v06/en/main.pdf) · [LaTeX](v06/en/main.tex) · [中文译稿](v06/zh/main.pdf) · [中文源码](v06/zh/main.tex)

## Archived verification package

The notes below describe the earlier proof snapshot in this directory. See the [version archive](../../ARCHIVE.md) for its text and corrections.

We sample a real homogeneous polynomial of degree $D$ in two variables at $m$ directions. Only $\lceil m/k\rceil$ samples survive, with a fixed integer $k\ge 2$. How many directions are needed to keep the worst condition number within a polynomial factor of $\cot(\pi/(4k))^D$?

When the directions can be chosen, the threshold is $m=\Omega(D^{3/2}/\sqrt{\log(D+1)})$. Equally spaced angles suffice without row scaling. For independent uniform angles, the paper distinguishes what can be guaranteed with and without row normalization. These are exact real matrix results, not finite-precision guarantees.

## Scope of formal verification

[Lean sources](lean/) · [Source ZIP](lean-source.zip) · [Audit commands](lean/Audit.lean) · [Signatures and axioms](audit.log) · [Build log](build.log) · [Checksums](SHA256SUMS)

The Lean 4.24.0 audit checks 15 declarations using only subsets of `propext`, `Classical.choice` and `Quot.sound`. Six directly support the paper:

| Source | Local steps |
| --- | --- |
| [Median122](lean/Check119/Median122.lean) | `widths` (arc widths), `post` and `frobenius` (scaling inequalities), `segment` (interval averages), `absorb` (overlapping gains) |
| [ScanArc119](lean/Check119/ScanArc119.lean) | `harmonic` (a logarithmic bound in Proposition 10) |

The other nine declarations are not evidence for the main estimates. The geometric arguments, interpolation, probability bounds and their combination rely on the written proofs. Internal AI-assisted checks are not external peer review.

## Reproduce

Start in this directory. Build the Lean project separately from the one in the repository root.

```sh
shasum -a 256 -c SHA256SUMS
cd en
export SOURCE_DATE_EPOCH=1797609600 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex || exit 1; done
cd ../lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The [MIT license](lean/LICENSE) applies only to the original Lean code, not the paper or third-party dependencies.
