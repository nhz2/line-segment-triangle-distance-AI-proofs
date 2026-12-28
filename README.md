# line-segment-triangle-distance-AI-proofs

The current Lean proofs cover the distance kernels and cell lists in
**SimplexCellLists.jl 0.3.5**, release commit
[`3a49ac76c4daa890236f99fcee105702a395a66b`](https://github.com/medyan-dev/SimplexCellLists.jl/commit/3a49ac76c4daa890236f99fcee105702a395a66b).
The [cell list contract](cell-lists/README.md) and the
[distance bound](distance-accuracy/README.md#fma-order-revision) both use
`E = 64*eps(T)*ℓ + floatmin(T)^(1/4)` for `Float32` and `Float64`.

## Contents

| Directory | Result | Status |
| --- | --- | --- |
| [distance-accuracy](distance-accuracy) | Claim 4 of `dist_sqr_r_s_t`: `\|sqrt(d²) - d\| ≤ 64*eps(T)*ℓ + floatmin(T)^(1/4)` for `Float32` and `Float64` | Proved in Lean 4, no `sorry` or custom axioms |
| [Reciprocal-and-multiply revision](distance-accuracy/README.md#reciprocal-and-multiply-revision) | Same constant-64 bound for the clamp-and-reproject segment kernel of SimplexCellLists.jl commit `287e746`, with reciprocal/multiply second and third segment solves, including the higher kernels | Proved in Lean 4, no `sorry` or custom axioms |
| [FMA-order revision](distance-accuracy/README.md#fma-order-revision) | Same constant-64 bound for all nine pairings in 0.3.5. The distance kernel is unchanged since `e7f0a8d` | Proved in Lean 4, no `sorry` or custom axioms |
| [cell-lists](cell-lists) | The 0.3.5 `map_nearby` accuracy guarantees for points, line segments and triangles, including callback entries and early stopping | Proved in Lean 4 for the IEEE model, with no `sorry` or custom axioms. Includes 64-bit memory bounds and a counterexample for `2c4ba73` |
| [library-comparison](library-comparison) | Speed and accuracy of `dist_sqr` against CGAL and Geometric Tools in `Float64`, with errors as a fraction of the claim 4 bound | Results of each run in [library-comparison/results/runs](library-comparison/results/runs) |

The Lean proofs in `distance-accuracy` were written by Codex GPT-6 Astra and
independently reviewed by Claude Opus 5.5. The original proof also shows that
the constant 8 originally stated in the source is false, so the source
contract was loosened to 64. See
[distance-accuracy/README.md](distance-accuracy/README.md) for the exact
theorem, what it trusts, and how to check it.

The `cell-lists` proof was independently reviewed by Claude Opus 5.5 on
2026-12-28, which compared the model line by line with the 0.3.5 source,
re-checked both Lean projects with `leanchecker`, and found no discrepancies in
2,400 new differential cases or 180,000 exact-distance queries of the package.

## Layout

- `distance-accuracy/`: the Lean project, natural-language proofs, and
  independent Python and Julia checks.
- `cell-lists/`: a Lean project that builds on `distance-accuracy`, with
  recorded runs of the Julia package to test its model.
- `library-comparison/`: a Julia project that builds CGAL and Geometric Tools
  shims and compares them with `dist_sqr`.
- [Project.toml](Project.toml) and [Manifest.toml](Manifest.toml) pin all three
  Julia projects to `3a49ac7`. The earlier distance proofs retain their original
  targets, version 0.3.0 and commit `287e746`.

## Quick check

With [elan](https://github.com/leanprover/elan), check both 0.3.5 proofs from the repository root.

```sh
(cd distance-accuracy && lake exe cache get && lake build && lake env lean FmaSwapAudit.lean)
(cd cell-lists && lake build && lake env lean Audit.lean && lake env lean Regression.lean)
```

The final theorems should report only the axioms `propext`,
`Classical.choice`, and `Quot.sound`. See the [cell list checks](cell-lists/README.md#scope-and-checks)
for the Julia source checks and fixture replay. The earlier distance audits
are `Audit.lean` for 0.3.0 and `InvMultiplyAudit.lean` for `287e746`, both in
`distance-accuracy/`.
