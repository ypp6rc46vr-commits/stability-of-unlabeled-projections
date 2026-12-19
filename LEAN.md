# Formal verification index

The [erasures preprint](papers/erasures/v06/) has its own project and audit, with nine directly relevant local checks. Build it separately. The rest of this index concerns the noise amplification preprint.

See [Audit.lean](lean/Audit.lean) for the exact commands and [audit.log](audit.log) for the resulting types and dependencies. The audit checks the declarations below, not the manuscript text, its references or claims of novelty. Some formal proofs follow different arguments from the written proofs.

## Manuscript scope

- The general sorted measurement barrier and the arbitrary-row and unit-row perturbations are proved for the two-group parameterization m = 2d − 2 + r. The submatrix reductions in `Double122` are separate. The full assembly for larger group counts is a written argument.
- `CS122.s1` is the elementary exponential obstruction under its image and effective-node hypotheses. `CS122.fromBasis` uses an orthonormal evaluation basis as input. The construction of that basis for arbitrary samples is not included in the latter theorem.
- The low-rank residual and sampling reductions have explicit hypotheses. The complete low-rank theorem, the sharp minimax asymptotics and the paper's external analytic inputs are not presented as end-to-end Lean proofs.

## Entry points

| Source | Declarations |
| --- | --- |
| [R122BarrierMain](lean/Check119/R122BarrierMain.lean) | `R122Barrier.universal` |
| [R122BarrierPerturb](lean/Check119/R122BarrierPerturb.lean) | `R122Barrier.perturb`, `R122Barrier.perturbUnit` |
| [CS122S1](lean/Check119/CS122S1.lean) | `CS122.s1` |
| [Double122Iter](lean/Check119/Double122Iter.lean) | `Double122.iter`, `Double122.worst` |
| [CS122Basis](lean/Check119/CS122Basis.lean) | `CS122.fromBasis` |
| [CS122Small](lean/Check119/CS122Small.lean) | `CS122.fewDirections` |
| [CS122Grid](lean/Check119/CS122Grid.lean) | `CS122.s4reduce` |
| [RankCurve122Image](lean/Check119/RankCurve122Image.lean) | `RankCurve122.residual` |
