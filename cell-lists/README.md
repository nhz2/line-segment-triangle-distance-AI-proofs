# Proof of the SimplexCellLists.jl 0.3.5 cell list contract

This Lean 4 project targets **release commit
[`3a49ac76c4daa890236f99fcee105702a395a66b`](https://github.com/medyan-dev/SimplexCellLists.jl/commit/3a49ac76c4daa890236f99fcee105702a395a66b)**.
It proves the [`map_nearby` accuracy guarantees](https://github.com/medyan-dev/SimplexCellLists.jl/blob/3a49ac76c4daa890236f99fcee105702a395a66b/src/pointcelllist.jl#L1-L61)
for an IEEE-word model of `PointCellList`, `LineSegCellList` and `TriangleCellList`
with `Float32` or `Float64` coordinates on 64-bit Julia.

## Review of 0.3.5

The release commit changes only the version. Since the previous proof snapshot
(`182da1e`), upstream added three generic functions and halved the documented
error bound to match the proof. All 33 existing definitions in the three cell
list files match after parsing the Julia source, ignoring docstrings and source
locations, and accounting for the nine method renames. The constructors,
storage, traversal, arithmetic and callback loops are unchanged. The distance
and utility files are identical to those in the
[FMA-order revision](../distance-accuracy/README.md#fma-order-revision).

The following methods correspond to [Model.lean](CellLists/Model.lean).
All three lists use `Grid.clear` for `cell_clear!`.

| Julia 0.3.5 source | `cell_add!` | `map_nearby` | Lean theorem |
| --- | --- | --- | --- |
| [PointCellList](https://github.com/medyan-dev/SimplexCellLists.jl/blob/3a49ac76c4daa890236f99fcee105702a395a66b/src/pointcelllist.jl#L172-L311) | `pointAdd` | `pointQuery` | `points_contract` |
| [LineSegCellList](https://github.com/medyan-dev/SimplexCellLists.jl/blob/3a49ac76c4daa890236f99fcee105702a395a66b/src/linesegcelllist.jl#L76-L273) | `segAdd` | `segQuery` | `segments_contract` |
| [TriangleCellList](https://github.com/medyan-dev/SimplexCellLists.jl/blob/3a49ac76c4daa890236f99fcee105702a395a66b/src/trianglecelllist.jl#L50-L227) | `triAdd` | `triQuery` | `triangles_contract` |

The `SVector` overloads of `cell_add!` pass the vertices to the corresponding
method in order. The older type-specific functions forward to the generic
methods. [check_contract.jl](check_contract.jl) compares stored entries,
callback traces, early stopping and clearing across these entry points.

### Reading the release tests

The [triangle comparison](https://github.com/medyan-dev/SimplexCellLists.jl/blob/3a49ac76c4daa890236f99fcee105702a395a66b/test/test-trianglecelllist.jl#L312-L319)
still describes the error in `sqrt(dist_sqr(...))` as `E/2`. Both published
bounds now allow `E`. The test's `1.5E` tolerance is an extra check on this
implementation. It does not follow from the two public bounds alone.

The [randomized contract test](https://github.com/medyan-dev/SimplexCellLists.jl/blob/3a49ac76c4daa890236f99fcee105702a395a66b/test/test-celllist-contract.jl#L124-L130)
rounds `d + E` up and then steps up again, and does the reverse at `d - E`.
That skips the nearest required cutoff when a threshold lies between floats.
The focused checks here use `nextfloat(F(d + E, RoundDown))` and
`prevfloat(F(d - E, RoundUp))` to test the strict inequalities at the boundary.

## Query results

[Main.lean](CellLists/Main.lean) proves the three contracts for any sequence of
`cell_add!` and `cell_clear!` operations after successful construction.
For these results the grid spacing lies in
`[floatmin(F)^(1/4), floatmax(F)^(1/4)/4]`, each axis has between 1 and
`maxintfloat(F)` cells, and the query coordinates are finite with absolute value
strictly below `floatmax(F)^(1/4)/4`. The cutoff can be any non-NaN word, including
either infinity. Nonpositive cutoffs produce no calls. A NaN cutoff can raise
`InexactError` even on a valid grid and is covered by the memory results only.

For each insertion whose coordinates satisfy the same bound as the query, let
`d` be the exact Euclidean distance to the object as supplied to the add function.
Let `ℓ` be the largest absolute coordinate of that object and the query, and let
`E = 64*eps(F)*ℓ + floatmin(F)^(1/4)`. This is the bound documented for both
`map_nearby` and `dist_sqr_r_s_t` in 0.3.5. The full traversal satisfies all
five rules.

1. If `d < cutoff - E`, the callback runs exactly once for this insertion.
2. If `d > cutoff + E`, the callback never runs for it.
3. In all cases it runs at most once for it.
4. Every returned `sep` is finite and its length differs from `d` by at most `E`.
5. The exact sum `pos + sep` lies within `E` of the object.

[Contract.lean](CellLists/Contract.lean) states the rules in `RulesAt` for every
admissible coordinate bound. [`ObjRules.map_nearby`](CellLists/Main.lean#L90-L113)
uses `ObjRules.within` to specialize them to `pairBound`, the actual maximum
`ℓ`, and states the two comparisons in the form above. The bound is independent
of grid spacing, traversal length and other insertions, even when some of those
insertions are outside the limits.

### Why the documented margin suffices

Write `u = eps(F)/2`, `m = floatmin(F)^(1/4)`, and `M = max(ℓ, m/64)`.
The target is `128*u*ℓ + m`. The proof uses `M` internally to cover underflow,
including at `ℓ = 0`. The lemma `u_big_le` gives `u*M ≤ u*ℓ + m/640000`.
Two separate comparisons must succeed for a required hit.

- **Visiting the cell.** For segments, [Segment.lean](CellLists/Segment.lean)
  bounds the error in the distance to the computed projection by `71*u*M`.
  This includes `59.5*u*M` for projection and `11.4*u*M` for representing
  the segment. The visit test needs another `56*u*M + m/50`. For points and
  triangles the distance used in the visit proof is already at most `d`.
- **Passing the cutoff test.** If `q` is the computed squared distance, each
  list proves `|sqrt(q) - d| ≤ 112*u*M + m/4`. For triangles this uses
  [the point-triangle upper bound](../distance-accuracy/DistanceAccuracy/PointTriangleUpper.lean)
  and a lower bound from the reconstructed endpoint. This leaves room for
  rounding the squared cutoff, including for cutoffs near zero.

[Rules.lean](CellLists/Rules.lean) proves these estimates fit the margin in
`visit_budget` and `cutoff_budget`. The visit and cutoff tests each use the
same hypothesis on `d` and `cutoff`. Their error bounds do not add together.
The proof of a required miss uses the cutoff comparison alone.

### Which entry reaches the callback

`Contract` fixes one list of stored entries per successful insertion since the
last clear, before choosing the query. `Grid.Holds` relates these lists to the
initialized parts of the cell arrays. `PointEmits`, `SegEmits`, and `TriEmits`
specify the entries down to the segment intervals and triangle box bits.

`Visits` fixes the cells in loop order. For each insertion, `objCalls` uses its own
entries in those cells and the corresponding hit test. `mem_objCalls` identifies the
entry, cell and returned separation together. This association holds even for an
out-of-range insertion. The full call list is a permutation of the concatenated
per-insertion lists, preserving multiplicity even for identical objects and IDs.

[Trace.lean](CellLists/Trace.lean) proves that any two queries satisfying the
same contract agree for every callback. `runCalls_prefix` shows that recording
the calls gives the full list or its prefix through the first call that returned
`false`, including that call and its updated accumulator. The order is determined
by this implementation. The Julia API does not promise a particular order.

[Regression.lean](Regression.lean) checks the two margin formulas against the
literal IEEE constants and proves that three altered queries violate the
contract in both formats. One substitutes an extra call on the origin for a
point at infinity. Another changes the direction of a segment sharing its
start and ID with a different segment. The third clears the triangle's box
bits while keeping the vertices, ID and separation.

## Construction and memory

Under the grid limits above, `new_result` and `new_ok_iff` give the exact result
in the model for a total of `n` cells.

| Cell count | Constructor result |
| --- | --- |
| `n < 2^59` | An empty grid, assuming the allocation succeeds |
| `2^59 ≤ n < 2^63` | `ArgumentError` from the byte-size check |
| `2^63 ≤ n` | `OverflowError` from checked integer multiplication |

Each outer cell occupies 16 bytes on 64-bit Julia, one memory reference and
one `Int`. A grid of size `(2^20, 2^20, 2^19)` reaches the byte limit even though
its cell count fits in `Int`. `Grid.allocate` checks the intermediate product too,
which matters when the third axis is zero outside the grid limits.

- `points_add`, `segments_add`, and `triangles_add` prove that an in-range addition
  succeeds under the grid limits and the allocation assumptions below.
- `points_memory`, `segments_memory`, and `triangles_memory` apply to every grid
  returned by the constructor, including empty grids, and all IEEE inputs,
  including NaNs and infinities. In the model an add can fail with `ArgumentError`
  or `InexactError`, and a query can fail with `InexactError`. They terminate
  without an out-of-bounds access or uninitialized read.
- [IntBounds.lean](CellLists/IntBounds.lean) checks ranges for the mathematical
  integers used by the model. Both endpoints of a successfully computed search
  box are in the grid. The floor and shift, faces, strides, segment steps,
  linear indices and one-based array indices fit in a signed 64-bit integer.
  Buffer doubling fits for a valid existing allocation with at least two bytes
  per entry.

### The old constructor

Commit `2c4ba73` allowed a `Float32` grid of size `(2^24+3, 1, 1)` and spacing 1.
Converting its first dimension to `Float32` rounds up to `2^24+4`. The point
`(-8388610, 0, 0)` then gets cell index `-1`, leading to `cells[0]` in Julia.
[Counterexample.lean](CellLists/Counterexample.lean) proves the invalid accesses
for all three lists and rejection by the 0.3.5 constructor. The axis check
reached the main branch in [`32d8051`](https://github.com/medyan-dev/SimplexCellLists.jl/commit/32d8051c37710b8414b8e2c9b8ef7ca720fbf7da).

## Geometry of the proof

A point has one entry. Cell assignment uses rounded coordinates, so the
description of the cell containing a point in [`cell_add!`](https://github.com/medyan-dev/SimplexCellLists.jl/blob/3a49ac76c4daa890236f99fcee105702a395a66b/src/pointcelllist.jl#L73-L85)
needs a rounding qualification. For example, with a `(3, 1, 1)` grid of spacing
`1.5`, the `Float64` point `(prevfloat(-0.75), 0, 0)` lies in the first cell.
Scaling rounds its x coordinate onto the face, so it is stored in the second.
[`rounded_cell`](Regression.lean) proves this and checks that a query at the
point with cutoff 1 still reports it exactly once.

A segment's computed projection selects one interval in
the traversal. [SegFace.lean](CellLists/SegFace.lean) bounds crossing errors
from the start of the segment, so the error does not accumulate across cells.
For a triangle, [Triangle.lean](CellLists/Triangle.lean) selects the cell of the
closest point in its **bounding box**. The distance to that box is at most the
distance to the triangle, which suffices for the visit test in
[Visited.lean](CellLists/Visited.lean).

The triangle kernel uses the [distance-accuracy](../distance-accuracy) bounds.
Rules 4 and 5 control length and endpoint separately. A rounded tie can select
an edge when the exact closest point is in the face. In that case the error
in the vector to the exact closest point can exceed `E` while both rules hold.
[check_contract.jl](check_contract.jl) exercises this case and a case where the
box owner is four cells away along each of two axes from the closest triangle point.

## Scope and checks

Lean verifies [Model.lean](CellLists/Model.lean) and the definitions it uses.
The correspondence to the Julia source is a manual transcription checked with
examples. It assumes IEEE round-to-nearest, ties-to-even, gradual underflow and
the indicated fused operations. It also assumes the following.

- The callback is a total, pure function of the entry, separation and accumulator.
  Exceptions from callbacks and mutation of the grid during a query are excluded.
- Representable outer allocations succeed. Per-cell entry buffer sizes must be
  representable for the actual Julia entry type, and those allocations must
  succeed. The model excludes allocation failures and histories interrupted by them.

With [elan](https://github.com/leanprover/elan), run these commands from this directory.
The project shares the packages of `../distance-accuracy`.

```sh
(cd ../distance-accuracy && lake exe cache get)
lake build
lake env lean Audit.lean
lake env lean Regression.lean
LEAN_NUM_THREADS=1 lake env leanchecker --verbose CellLists
printf '%s\n' Fixtures/*.lean | xargs -P 2 -n 1 lake env lean
```

The audited theorems use only `propext`, `Classical.choice`, and `Quot.sound`.
The eight fixture files each report `45 cases match`. They check insertion
success, query exceptions, early stopping, and exact bits of the entries and
separations for successful queries. They are executable tests separate from
the proofs.

The [Julia workspace](../Project.toml) pins the release commit in the
[shared manifest](../Manifest.toml). With 64-bit Julia 1.13, run the
following commands from this directory. Both scripts check the version and
[SHA256 hashes](upstream.jl) of the module, the three cell list files,
`distances.jl` and `util.jl` before testing or writing fixtures.

```sh
julia --project=. --startup-file=no -e 'using Pkg; Pkg.instantiate()'
julia --project=. --startup-file=no --check-bounds=yes check_contract.jl
# Optional regeneration, followed by a replay of the new files
julia --project=. --startup-file=no --check-bounds=yes generate_fixtures.jl
printf '%s\n' Fixtures/*.lean | xargs -P 2 -n 1 lake env lean
```

The focused cases include the nearest representable cutoffs strictly outside
`[d - E, d + E]` for all three list types. Regenerating the 360 fixtures through
the generic methods at 0.3.5 preserved every case and all 177 callback records.

To reproduce the historical failure, activate an environment at `2c4ba73` and run
`julia --check-bounds=yes counterexample.jl` with that environment.
