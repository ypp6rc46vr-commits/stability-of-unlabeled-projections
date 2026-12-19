# Distortion of sorted projections with few spare rows: A dimension bound for pairs and triples

Jiming Zhang · English preprint v02 · [PDF](en/main.pdf) · [LaTeX](en/main.tex) · [Checksums](SHA256SUMS)

For $d\ge 3$, the worst-case distortion is at least a constant times $d^{1+\sqrt{3}/2}$ for pairs with $2d-1$ real measurement rows and triples with $2d$ rows. The triple bound uses only centered noncollinear triangles and their reflections for the contraction test, keeping the full upper constant. The paper does not give a matching construction.

With a fixed number of additional rows the lower-bound exponent remains strictly above $3/2$. Constants can depend on that number. **Lemma 6 uses the standing sufficiently-large-dimension assumption preceding it**; inequality (5) alone is not enough. The conditions on full spark matrices near the bound are necessary, not sufficient.

## Partial verification

[Four Lean modules](lean/Check119/) provide 15 local checks for scalar estimates, finite counting and sums. The geometry, passage from point clouds to matrix ratios, integration and the complete theorems rely on paper proofs. The [clean build](clean-build.log) and [audit](audit.log) used the extracted [archive](lean-source.zip) with cached external dependencies.

Compile the English source three times with pdfLaTeX in its directory. For the proofs use elan and run:

```sh
shasum -a 256 -c SHA256SUMS
cd lean
shasum -a 256 -c SHA256SUMS
lake exe cache get
lake build Check119
lake env lean Audit.lean
```

Generative AI tools were used in developing theorem proofs, writing Lean code, and drafting the manuscript. Internal checks are not external peer review. The [MIT license](lean/LICENSE) applies only to original Lean code, not to the paper or dependencies.
