# Stability of unlabeled projections

Exact recovery says that distinct point clouds give different readings. It does not say **how far apart** those readings are. A small separation in the data can make the inverse problem sensitive to measurement error even when reconstruction is unique.

We compare the best global matching of the input clouds with the Euclidean distance between their row-wise sorted projections. The distortion is the ratio of upper and positive lower Lipschitz constants.

## Manuscripts

- **Noise amplification in sorted linear projections: Redundancy, moment curves and real phase retrieval** · [English PDF](papers/stability/en/main.pdf) · [LaTeX](papers/stability/en/main.tex) · [中文译稿](papers/stability/zh/main.pdf) · [中文源码](papers/stability/zh/main.tex)
- **How many rows does a moment-curve frame need after erasures?** · [English v06](papers/erasures/v06/en/main.pdf) · [LaTeX](papers/erasures/v06/en/main.tex) · [中文译稿](papers/erasures/v06/zh/main.pdf) · [中文源码](papers/erasures/v06/zh/main.tex) · [Proofs and scope](papers/erasures/v06/) · [Lean ZIP](papers/erasures/v06/lean-source.zip)
- **Distortion of sorted projections with few spare rows: A dimension bound for pairs and triples** · [English PDF](papers/spare-rows/en/main.pdf) · [LaTeX](papers/spare-rows/en/main.tex) · [Proof scope](papers/spare-rows/) · [Lean ZIP](papers/spare-rows/lean-source.zip)

These are research preprints, not peer-reviewed publications. See the [proof index and limitations](LEAN.md). Compile each standalone source three times in its own directory with pdfLaTeX (English) or XeLaTeX (Chinese).

## Erasures

The [second paper](papers/erasures/v06/) asks how well a polynomial can be recovered when only a fixed fraction of its samples survive. The basis must be chosen before the surviving rows are known. The cost is the worst spectral condition number of a retained matrix, not the distortion of matching two point clouds.

The [current revision](papers/erasures/v06/) includes this correction. See [all changes and examples](papers/erasures/v06/ERRATA.md) and the [archived version 2](papers/erasures/).

**Correction to equation (9) in the second paper (English version 2).** In [line 237](papers/erasures/en/main.tex#L237), require $0<\beta$ as well as $|c|+\beta<\pi/2$. The parameter is the positive angular half-width. With the printed inequality alone, $c=0$ and $\beta=-3\pi/4$ give endpoints $-1,1$ but a negative right-hand side. All applications use positive half-widths. The theorem statements are unchanged.

## Noise amplification: verified results

- `R122Barrier.universal`: for at least two points, dimension d ≥ 2 and m = 2d − 2 + r real rows with r ≥ 1, distortion is at least $((d+r)/r)^{3/2}/(2\sqrt{2}\pi)$. At m = 2d the bound grows as $d^{3/2}$. Uniformly bounded distortion therefore requires r to grow at least linearly in d.
- `R122Barrier.perturb` and `perturbUnit`: when r < d, changes supported on at most r + 1 rows can force a collision, with quantitative energy bounds. The latter version preserves unit row lengths.
- `CS122.s1`: under the weighted degree-D power-image hypothesis and two effective, distinct projective nodes, the distortion is at least $2^{(D-1)/2}$. The hypothesis is essential; this exponential bound is not asserted for arbitrary sensing tables.

These are worst-case bounds, not measurements of average reconstruction error. No exact random-frame exponent is claimed here.

## Formal proof archive

Jiming Zhang · Lean 4.24.0 · [Source archive](lean-source.zip) · [Checked theorem signatures](audit.log)

The [browsable source tree](lean/) and the ZIP contain a pinned mathlib revision, the local source modules and their checksums. With Lean installed via elan, run from a clean checkout:

```sh
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

The audit lists the exact hypotheses and axiom dependencies of 10 selected declarations. This does not certify additional claims outside those statements.

Archive SHA-256: `3e42b55f3f8793c34dd172e2b597b9528442c6844ff02ec76a9fe24457f84398`

The original Lean code is MIT-licensed (see `lean/LICENSE`). This does not license papers or third-party dependencies. AI tools assisted with proofs, Lean code and writing.
