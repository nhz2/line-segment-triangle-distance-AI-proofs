import CellLists.Float

/-!
# Executable model of the cell lists

An IEEE-word transcription of `src/pointcelllist.jl`, `src/linesegcelllist.jl`,
and `src/trianglecelllist.jl` of SimplexCellLists.jl 0.3.5, commit
`3a49ac76c4daa890236f99fcee105702a395a66b`.

The list type selects the Julia methods of `cell_add!`, `map_nearby` and
`cell_clear!`. The model uses `pointAdd`/`pointQuery`, `segAdd`/`segQuery`,
`triAdd`/`triQuery` and the shared `Grid.clear`. The Julia methods taking
an `SVector` of vertices unpack it in order. The older type-specific names
forward to the same methods.

* Every float operation is the FP library's executable IEEE operation.
* Julia exceptions are errors. So are the things the `@inbounds` code must never
  do: `outOfBounds` is an access outside a `Memory`, and `undef` is a read of an
  element that was never written.
* Indices use `ℤ` with the constructor and conversion checks for 64-bit Julia.
  We model the outer cell array's size check and assume that allocation of
  representable grids and the per-cell entry buffers succeeds.
* The callback is an arbitrary function, and early `return` is modelled.
-/
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy.IEEEAlgorithm

inductive Err where
  /-- `ArgumentError` from an `@argcheck` or an invalid `Memory` size -/
  | argument
  /-- `OverflowError` of `checked_mul` -/
  | overflow
  /-- `InexactError` of `floor(Int, x)` -/
  | inexact
  /-- an `@assert` -/
  | assertion
  /-- an access outside a `Memory` -/
  | outOfBounds
  /-- a read of uninitialized memory -/
  | undef
  /-- the traversal loop did not stop within the number of steps of the model -/
  | fuel
  deriving DecidableEq, Repr

abbrev Exec := Except Err
abbrev Z3 := Fin 3 → ℤ

/-! ### Cells -/

/-- `CellPoint`, `CellLineSeg`, and `CellTriangle`: a `Memory` with some
uninitialized elements (`none`), and the number of elements in use. -/
structure Cell (E : Type) where
  list : Array (Option E)
  len : ℕ

def Cell.empty {E : Type} : Cell E := ⟨#[], 0⟩

/-- `@inbounds list[len+1] = entry; CELLTYPE(list, len+1)` -/
def Cell.store {E : Type} (list : Array (Option E)) (len : ℕ) (e : E) : Exec (Cell E) :=
  if len < list.size then .ok ⟨list.set! len (some e), len + 1⟩ else .error .outOfBounds

/-- `_cell_push_entry!` -/
def Cell.push {E : Type} (old : Cell E) (e : E) : Exec (Cell E) :=
  let cap := old.list.size
  if cap ≤ old.len then
    let newCap := max (2 * cap) 1
    if newCap > old.len then
      -- `Memory(undef, new_cap)`, then `unsafe_copyto!` of `cap` elements
      Cell.store (Array.ofFn (n := newCap) fun i => (old.list[i.val]?).join) old.len e
    else .error .assertion
  else Cell.store old.list old.len e

/-! ### Grids -/

section
variable (I : Interchange) [I.Valid]

structure Grid (E : Type) where
  cells : Array (Cell E)
  size : Z3
  /-- `inv_half_grid_spacing` -/
  h2 : I.Word

def isFinite (x : I.Word) : Bool := Software.isFinite I x

/-- The two `checked_mul` operations followed by `Memory{Cell…}(undef, n)`.
Each outer cell contains one memory reference and one `Int64` (16 bytes).
Julia's `_new_genericmemory_` rejects a byte count ≥ `typemax(Int)-1`.
The unbounded product here also catches overflow of the byte count. -/
def Grid.allocate {E : Type} (size : Z3) (h2 : I.Word) : Exec (Grid I E) :=
  let xy := size 0 * size 1
  let n := xy * size 2
  if 2 ^ 63 ≤ xy then .error .overflow
  else if 2 ^ 63 ≤ n then .error .overflow
  else if 2 ^ 63 - 2 ≤ 16 * n then .error .argument
  else .ok ⟨Array.replicate n.toNat Cell.empty, size, h2⟩

/-- The constructors `PointCellList{T,F}(size, grid_spacing)`, and so on. -/
def Grid.new {E : Type} (size : Z3) (spacing : I.Word) : Exec (Grid I E) :=
  if ¬ (0 ≤ size 0 ∧ 0 ≤ size 1 ∧ 0 ≤ size 2) then .error .argument
  -- `maxintfloat(F)` is 2 to the precision
  else if ¬ ∀ k, size k ≤ 2 ^ I.format.precision then .error .argument
  else if gt I spacing (zero I) = false then .error .argument
  else if isFinite I spacing = false then .error .argument
  else
    let h2 := mul I (ofInt I 2) (inv I spacing)
    if isFinite I h2 = false then .error .argument
    else Grid.allocate I size h2

/-- `cell_clear!` keeps each entry buffer and resets its used length. -/
def Grid.clear {E : Type} (g : Grid I E) : Grid I E :=
  { g with cells := g.cells.map fun c => ⟨c.list, 0⟩ }

variable {I}
def Grid.positive {E : Type} (g : Grid I E) : Prop := 0 < g.size 0 ∧ 0 < g.size 1 ∧ 0 < g.size 2
instance {E : Type} (g : Grid I E) : Decidable g.positive := by unfold Grid.positive; infer_instance

/-- `SVector(1, sz[1], sz[1]*sz[2])` -/
def strides (sz : Z3) : Z3 := ![1, sz 0, sz 0 * sz 1]
/-- `dot3(i, strides)` -/
def linear (sz i : Z3) : ℤ := i 2 * strides sz 2 + (i 1 * strides sz 1 + i 0 * strides sz 0)

/-- `@inbounds pcl.cells[begin + li]` -/
def Grid.read {E : Type} (g : Grid I E) (li : ℤ) : Exec (Cell E) :=
  if li < 0 then .error .outOfBounds
  else match g.cells[li.toNat]? with
    | none => .error .outOfBounds
    | some c => .ok c

/-- `@inbounds pcl.cells[begin + li] = _cell_push_entry!(pcl.cells[begin + li], entry)` -/
def Grid.pushAt {E : Type} (g : Grid I E) (li : ℤ) (e : E) : Exec (Grid I E) := do
  let c ← g.read li
  let c' ← c.push e
  return { g with cells := g.cells.set! li.toNat c' }

variable (I)
/-- `-F(sz)` -/
def gridLo (sz : ℤ) : I.Word := neg I (ofInt I sz)
/-- `prevfloat(F(sz))` -/
def gridHi (sz : ℤ) : I.Word := prevfloat I (ofInt I sz)
/-- `clamp.(x, -F.(sz), prevfloat.(F.(sz)))` -/
def clampGrid (sz : Z3) (x : Vec3 I) : Vec3 I := fun k => clamp I (x k) (gridLo I (sz k)) (gridHi I (sz k))

/-- `round2grid`: `(floor.((Int,), pos_norm) .+ sz) .>> 1` -/
def round2grid (x : Vec3 I) (sz : Z3) : Exec Z3 :=
  match floorInt I (x 0), floorInt I (x 1), floorInt I (x 2) with
  | some a, some b, some c => .ok ![(a + sz 0) >>> (1 : ℕ), (b + sz 1) >>> (1 : ℕ), (c + sz 2) >>> (1 : ℕ)]
  | _, _, _ => .error .inexact
end

/-- `lo:hi` -/
def range (lo hi : ℤ) : List ℤ := (List.range (hi + 1 - lo).toNat).map fun n : ℕ => lo + (n : ℤ)

/-! ### Queries -/

/-- A `for` loop whose body can also `return` from the function. The body returns
the accumulator, and `true` to go on. -/
def loop {α β : Type} (body : β → α → Exec (α × Bool)) : List β → α → Exec (α × Bool)
  | [], a => .ok (a, true)
  | x :: xs, a =>
    match body x a with
    | .error e => .error e
    | .ok (a', true) => loop body xs a'
    | .ok (a', false) => .ok (a', false)

section
variable (I : Interchange) [I.Valid]

def square (x : I.Word) : I.Word := mul I x x

/-- `relu(F(face) - p) + relu(p - F(face + 2))` with `face = 2*i - sz` -/
def faceGap (sz i : ℤ) (p : I.Word) : I.Word :=
  add I (relu I (sub I (ofInt I (2 * i - sz)) p)) (relu I (sub I p (ofInt I (2 * i - sz + 2))))

/-- The three `map_nearby` methods. Their loops are the same, up to the test
`hit` of an entry. It gets the grid index of the cell, and returns the `sep` to
call `f` with, or `none` where the source has `continue`. -/
def query {E α : Type} (hit : Z3 → E → Option (Vec3 I)) (f : E → Vec3 I → α → α × Bool)
    (g : Grid I E) (pos : Vec3 I) (cutoff : I.Word) (out : α) : Exec α :=
  if le I cutoff (zero I) then .ok out else
  let sz := g.size
  if ¬ g.positive then .ok out else do
  let posNorm := clampGrid I sz fun k => mul I (pos k) g.h2
  let r := mul I cutoff g.h2
  let lo ← round2grid I (fun k => jmax I (sub I (posNorm k) r) (gridLo I (sz k))) sz
  let hi ← round2grid I (fun k => jmin I (add I (posNorm k) r) (gridHi I (sz k))) sz
  let r2 := square I r
  let res ← loop (fun iz out =>
    let liz := iz * strides sz 2
    let dz2 := square I (faceGap I (sz 2) iz (posNorm 2))
    loop (fun iy out =>
      let liy := iy * strides sz 1
      let dyz2 := add I dz2 (square I (faceGap I (sz 1) iy (posNorm 1)))
      loop (fun ix out =>
        let dxyz2 := add I dyz2 (square I (faceGap I (sz 0) ix (posNorm 0)))
        if le I dxyz2 r2 = true then
          let li := ix + liy + liz
          match g.read li with
          | .error e => .error e
          | .ok cs =>
            loop (fun (j : ℕ) out =>
              match cs.list[j]? with
              | none => .error .outOfBounds
              | some none => .error .undef
              | some (some entry) =>
                match hit ![ix, iy, iz] entry with
                | none => .ok (out, true)
                | some sep => .ok (f entry sep out)) (List.range cs.len) out
        else .ok (out, true)) (range (lo 0) (hi 0)) out) (range (lo 1) (hi 1)) out)
    (range (lo 2) (hi 2)) out
  return res.1

/-! ### Points -/

structure PointEntry (T : Type) where
  pos : Vec3 I
  id : T

/-- `cell_add!` for a `PointCellList`. -/
def pointAdd {T : Type} (g : Grid I (PointEntry I T)) (pos : Vec3 I) (id : T) :
    Exec (Grid I (PointEntry I T)) :=
  if ¬ g.positive then .error .argument else do
  let i ← round2grid I (clampGrid I g.size fun k => mul I (pos k) g.h2) g.size
  g.pushAt (linear g.size i) ⟨pos, id⟩

/-- The test of a point entry in `map_nearby`. -/
def pointHit {T : Type} (pos : Vec3 I) (cutoff : I.Word) (_ : Z3) (e : PointEntry I T) :
    Option (Vec3 I) :=
  let sep := vsub I e.pos pos
  if le I (dot3 I sep sep) (square I cutoff) then some sep else none

/-- `map_nearby` for a `PointCellList`. -/
def pointQuery {T α : Type} (f : PointEntry I T → Vec3 I → α → α × Bool)
    (g : Grid I (PointEntry I T)) (pos : Vec3 I) (cutoff : I.Word) (out : α) : Exec α :=
  query I (pointHit I pos cutoff) f g pos cutoff out

/-! ### Line segments -/

structure SegEntry (T : Type) where
  id : T
  p0 : Vec3 I
  dHat : Vec3 I
  tmin : I.Word
  packedTmax : I.Word

/-- The outer constructor of `CellLineSegEntry`. -/
def SegEntry.mk' {T : Type} (id : T) (isEnd : Bool) (p0 dHat : Vec3 I) (tmin tmax : I.Word) :
    SegEntry I T :=
  ⟨id, p0, dHat, tmin, if isEnd then neg I (abs I tmax) else abs I tmax⟩

/-- `cell_line_seg_is_end` -/
def SegEntry.isEnd {T : Type} (e : SegEntry I T) : Bool := signbit I e.packedTmax
/-- `cell_line_seg_tmax` -/
def SegEntry.tmax {T : Type} (e : SegEntry I T) : I.Word := abs I e.packedTmax

/-- The values the segment traversal in `cell_add!` computes before its loop. -/
structure Ray where
  /-- the grid size -/
  sz : Z3
  dHat : Vec3 I
  len : I.Word
  q0 : Vec3 I
  /-- `step_signbit` -/
  back : Fin 3 → Bool
  /-- `t_per_unit` -/
  tpu : Vec3 I

def Ray.of (sz : Z3) (h2 : I.Word) (p0 p1 : Vec3 I) : Ray I :=
  let d := vsub I p1 p0
  let len := sqrt I (dot3 I d d)
  let invLen := inv I len
  let dHat := if isFinite I invLen then fun k => mul I (d k) invLen else fun _ => zero I
  { sz, dHat, len, q0 := fun k => mul I (p0 k) h2, back := fun k => signbit I (d k),
    tpu := fun k => inv I (abs I (mul I (dHat k) h2)) }

variable {I} in
/-- `ifelse(step_signbit, -1, +1)` -/
def Ray.step (r : Ray I) (k : Fin 3) : ℤ := if r.back k then -1 else 1
variable {I} in
/-- `ifelse(step_signbit, X == 0, X == sz-1)` -/
def Ray.wall (r : Ray I) (k : Fin 3) (X : ℤ) : Bool :=
  if r.back k then X == 0 else X == r.sz k - 1
variable {I} in
/-- `2*(X + !step_signbit) - sz` -/
def Ray.next (r : Ray I) (k : Fin 3) (X : ℤ) : ℤ := 2 * (X + if r.back k then 0 else 1) - r.sz k
/-- `abs(next - q0) * t_per_unit` -/
def Ray.cross (r : Ray I) (k : Fin 3) (X : ℤ) : I.Word :=
  mul I (abs I (sub I (ofInt I (r.next k X)) (r.q0 k))) (r.tpu k)
/-- The initial `tMax`. -/
def Ray.tMax (r : Ray I) (i : Z3) : Vec3 I := fun k =>
  if r.wall k (i k) || isNaN I (r.cross I k (i k)) then inf I else r.cross I k (i k)

/-- The segment `while true` loop of `cell_add!`, for at most `fuel` cells. -/
def dda {T : Type} (r : Ray I) (id : T) (p0 : Vec3 I) :
    ℕ → Z3 → ℤ → Vec3 I → I.Word → Grid I (SegEntry I T) → Exec (Grid I (SegEntry I T))
  | 0, _, _, _, _, _ => .error .fuel
  | fuel + 1, X, li, tMax, tPrev, g => do
    let tExit := jmin I (jmin I (jmin I (tMax 0) (tMax 1)) (tMax 2)) r.len
    let isLast := !lt I tExit r.len
    let g ← g.pushAt li (SegEntry.mk' I id isLast p0 r.dHat tPrev tExit)
    if isLast then return g else
    let a : Fin 3 := if le I (tMax 0) (tMax 1) && le I (tMax 0) (tMax 2) then 0
      else if le I (tMax 1) (tMax 2) then 1 else 2
    let X' := Function.update X a (X a + r.step a)
    dda r id p0 fuel X' (li + r.step a * strides r.sz a)
      (Function.update tMax a (if r.wall a (X' a) then inf I else r.cross I a (X' a))) tExit g

/-- `cell_add!` for a `LineSegCellList`. -/
def segAdd {T : Type} (g : Grid I (SegEntry I T)) (p0 p1 : Vec3 I) (id : T) :
    Exec (Grid I (SegEntry I T)) :=
  if ¬ g.positive then .error .argument else
  let r := Ray.of I g.size g.h2 p0 p1
  if isFinite I r.len = false then .error .argument else do
  let i ← round2grid I (clampGrid I g.size r.q0) g.size
  dda I r id p0 ((g.size 0 + g.size 1 + g.size 2).toNat + 1) i (linear g.size i)
    (r.tMax I i) (zero I) g

/-- The test of a segment entry in `map_nearby`. -/
def segHit {T : Type} (pos : Vec3 I) (cutoff : I.Word) (_ : Z3) (e : SegEntry I T) :
    Option (Vec3 I) :=
  let tmax := e.tmax
  let w := vsub I pos e.p0
  let t := clamp I (dot3 I w e.dHat) (zero I) tmax
  let sep : Vec3 I := fun k => sub I (mul I t (e.dHat k)) (w k)
  if ¬ le I (dot3 I sep sep) (square I cutoff) then none
  else if ¬ le I e.tmin t then none
  else if ¬ (lt I t tmax || e.isEnd) then none
  else some sep

/-- `map_nearby` for a `LineSegCellList`. -/
def segQuery {T α : Type} (f : SegEntry I T → Vec3 I → α → α × Bool)
    (g : Grid I (SegEntry I T)) (pos : Vec3 I) (cutoff : I.Word) (out : α) : Exec α :=
  query I (segHit I pos cutoff) f g pos cutoff out

/-! ### Triangles -/

structure TriEntry (T : Type) where
  id : T
  tri : Triangle I
  boxEnds : UInt8

/-- `UInt8(b)` -/
def bit (b : Bool) : UInt8 := if b then 1 else 0
/-- `_box_end_bits`, with the axis `a` counted from zero -/
def boxEndBits (i lo hi : ℤ) (a : UInt8) : UInt8 :=
  (bit (i == lo) <<< a) ||| (bit (i == hi) <<< (a + 3))
/-- `_box_end_mask`, with the axis `a` counted from zero -/
def boxEndMask (i p : ℤ) (a : UInt8) : UInt8 :=
  (bit (decide (i > p)) <<< a) ||| (bit (decide (i < p)) <<< (a + 3))

/-- `cell_add!` for a `TriangleCellList`. -/
def triAdd {T : Type} (g : Grid I (TriEntry I T)) (tri : Triangle I) (id : T) :
    Exec (Grid I (TriEntry I T)) :=
  let sz := g.size
  if ¬ g.positive then .error .argument else
  if ¬ ∀ j k, isFinite I (tri j k) = true then .error .argument else do
  let lo ← round2grid I (clampGrid I sz fun k =>
    mul I (jmin I (jmin I (tri 0 k) (tri 1 k)) (tri 2 k)) g.h2) sz
  let hi ← round2grid I (clampGrid I sz fun k =>
    mul I (jmax I (jmax I (tri 0 k) (tri 1 k)) (tri 2 k)) g.h2) sz
  (range (lo 2) (hi 2)).foldlM (fun g iz =>
    let liz := iz * strides sz 2
    let bz := boxEndBits iz (lo 2) (hi 2) 2
    (range (lo 1) (hi 1)).foldlM (fun g iy =>
      let liy := iy * strides sz 1
      let byz := bz ||| boxEndBits iy (lo 1) (hi 1) 1
      (range (lo 0) (hi 0)).foldlM (fun g ix =>
        g.pushAt (ix + liy + liz) ⟨id, tri, byz ||| boxEndBits ix (lo 0) (hi 0) 0⟩) g) g) g

/-- The test of a triangle entry in `map_nearby`, with `p` the cell of `pos`. -/
def triHit {T : Type} (pos : Vec3 I) (cutoff : I.Word) (p i : Z3) (e : TriEntry I T) :
    Option (Vec3 I) :=
  let mask := (boxEndMask (i 2) (p 2) 2 ||| boxEndMask (i 1) (p 1) 1) ||| boxEndMask (i 0) (p 0) 0
  if e.boxEnds &&& mask = mask then
    let c := DistanceAccuracy.FmaSwapAlgorithm.evaluate I (.point pos) (.triangle e.tri)
    if le I c.q (square I cutoff) then some c.r else none
  else none

/-- `map_nearby` for a `TriangleCellList`. -/
def triQuery {T α : Type} (f : TriEntry I T → Vec3 I → α → α × Bool)
    (g : Grid I (TriEntry I T)) (pos : Vec3 I) (cutoff : I.Word) (out : α) : Exec α :=
  if le I cutoff (zero I) then .ok out else
  if ¬ g.positive then .ok out else do
  let p ← round2grid I (clampGrid I g.size fun k => mul I (pos k) g.h2) g.size
  query I (triHit I pos cutoff p) f g pos cutoff out
end
end CellLists
