import CellLists.Model
import Mathlib.Tactic

/-!
# Why the constructors have to limit the cells along each axis to `maxintfloat(F)`

This check is not in commit `2c4ba73`. `Grid.newUnchecked` is the constructor of that commit.
The contract says that a query must not access memory out of bounds outside of the limits. With
`Float32` and `size = (2^24+3, 1, 1)`, `F(size[1])` rounds up to `2^24+4`. A position
past the low end of the grid is clamped to `-(2^24+4)`, which gets the cell index -1.
All of the `add!` and `map_nearby_*` functions then access `cells[0]` with `@inbounds`.
`counterexample.jl` shows the same with that commit of the Julia package. The constructor
now rejects this grid (`rejected`).
-/
namespace CellLists.Counterexample
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy.IEEEAlgorithm

abbrev F32 := FP.IEEE.fp32
def size : Z3 := ![2 ^ 24 + 3, 1, 1]
/-- `1f0` -/
def spacing : F32.Word := 0x3f800000#32
/-- `SVector(-8388610f0, 0f0, 0f0)` -/
def pos : Vec3 F32 := ![0xcb000002#32, 0#32, 0#32]
/-- `256f0` -/
def cutoff : F32.Word := 0x43800000#32
def h2 : F32.Word := mul F32 (ofInt F32 2) (inv F32 spacing)

variable {T E : Type}

/-- The constructor of commit `2c4ba73` -/
def _root_.CellLists.Grid.newUnchecked (I : Interchange) [I.Valid] {E : Type} (size : Z3) (spacing : I.Word) :
    Exec (Grid I E) :=
  if ¬ (0 ≤ size 0 ∧ 0 ≤ size 1 ∧ 0 ≤ size 2) then .error .argument
  else if gt I spacing (zero I) = false then .error .argument
  else if isFinite I spacing = false then .error .argument
  else
    let h2 := mul I (ofInt I 2) (inv I spacing)
    if isFinite I h2 = false then .error .argument
    else Grid.allocate I size h2

/-- The constructor now throws an `ArgumentError`. -/
theorem rejected : Grid.new (E := E) F32 size spacing = .error .argument := by
  unfold Grid.new
  rw [if_neg (by decide +kernel), if_pos (by decide +kernel)]

/-- The constructor accepted this grid. -/
lemma new_grid : ∃ g : Grid F32 E, Grid.newUnchecked F32 size spacing = .ok g ∧ g.size = size ∧ g.h2 = h2 := by
  unfold Grid.newUnchecked Grid.allocate
  dsimp only
  rw [if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel),
    if_neg (by decide +kernel), if_neg (by decide +kernel), if_neg (by decide +kernel),
    if_neg (by decide +kernel)]
  exact ⟨_, rfl, rfl, rfl⟩

lemma read_neg (g : Grid F32 E) {li : ℤ} (h : li < 0) : g.read li = .error .outOfBounds := by
  unfold Grid.read; rw [if_pos h]
lemma pushAt_neg (g : Grid F32 E) {li : ℤ} (h : li < 0) (e : E) : g.pushAt li e = .error .outOfBounds := by
  unfold Grid.pushAt; rw [read_neg g h]; rfl
lemma range_cons {lo hi : ℤ} (h : lo ≤ hi) : ∃ l, range lo hi = lo :: l := by
  unfold range
  obtain ⟨n, hn⟩ : ∃ n, (hi + 1 - lo).toNat = n + 1 := ⟨(hi - lo).toNat, by omega⟩
  rw [hn, List.range_succ_eq_map]
  exact ⟨_, by rw [List.map_cons]; simp only [Nat.cast_zero, add_zero]; rfl⟩
lemma loop_error {α β : Type} {body : β → α → Exec (α × Bool)} {x : β} {xs : List β} {a : α} {e : Err}
    (h : body x a = .error e) : loop body (x :: xs) a = .error e := by rw [loop, h]

lemma pos_cell : round2grid F32 (clampGrid F32 size fun k => mul F32 (pos k) h2) size = .ok ![-1, 0, 0] := by
  decide +kernel
lemma pos_linear : linear size ![-1, 0, 0] < 0 := by decide +kernel
lemma size_pos {g : Grid F32 E} (h : g.size = size) : g.positive := by
  unfold Grid.positive; rw [h]; decide +kernel

lemma query_lo : round2grid F32 (fun k => jmax F32 (sub F32 (clampGrid F32 size (fun k => mul F32 (pos k) h2) k)
    (mul F32 cutoff h2)) (gridLo F32 (size k))) size = .ok ![-1, 0, 0] := by decide +kernel
lemma query_hi : round2grid F32 (fun k => jmin F32 (add F32 (clampGrid F32 size (fun k => mul F32 (pos k) h2) k)
    (mul F32 cutoff h2)) (gridHi F32 (size k))) size = .ok ![255, 0, 0] := by decide +kernel
lemma query_test : le F32 (add F32 (add F32
      (square F32 (faceGap F32 (size 2) 0 (clampGrid F32 size (fun k => mul F32 (pos k) h2) 2)))
      (square F32 (faceGap F32 (size 1) 0 (clampGrid F32 size (fun k => mul F32 (pos k) h2) 1))))
      (square F32 (faceGap F32 (size 0) (-1) (clampGrid F32 size (fun k => mul F32 (pos k) h2) 0))))
    (square F32 (mul F32 cutoff h2)) = true := by decide +kernel

/-- Every query reads the cell -1, also when the list is empty. -/
lemma query_bad {α : Type} (hit : Z3 → E → Option (Vec3 F32)) (f : E → Vec3 F32 → α → α × Bool)
    {g : Grid F32 E} (h1 : g.size = size) (h2' : g.h2 = h2) (out : α) :
    query F32 hit f g pos cutoff out = .error .outOfBounds := by
  unfold query
  rw [if_neg (by decide +kernel), if_neg (not_not.mpr (size_pos h1))]
  dsimp only
  rw [h1, h2', query_lo, query_hi]
  simp only [bind, Except.bind]
  obtain ⟨l0, e0⟩ := range_cons (show (![-1, 0, 0] : Z3) 0 ≤ (![255, 0, 0] : Z3) 0 by decide)
  obtain ⟨l1, e1⟩ := range_cons (show (![-1, 0, 0] : Z3) 1 ≤ (![255, 0, 0] : Z3) 1 by decide)
  obtain ⟨l2, e2⟩ := range_cons (show (![-1, 0, 0] : Z3) 2 ≤ (![255, 0, 0] : Z3) 2 by decide)
  rw [e0, e1, e2, loop_error]
  apply loop_error
  apply loop_error
  have a0 : (![-1, 0, 0] : Z3) 0 = -1 := rfl
  have a1 : (![-1, 0, 0] : Z3) 1 = 0 := rfl
  have a2 : (![-1, 0, 0] : Z3) 2 = 0 := rfl
  rw [a0, a1, a2, if_pos query_test, read_neg g (by decide)]

/-- `cell_point_add!` and `map_nearby_points` accessed memory out of bounds. -/
theorem points : ∃ g : Grid F32 (PointEntry F32 T), Grid.newUnchecked F32 size spacing = .ok g ∧
    (∀ id, pointAdd F32 g pos id = .error .outOfBounds) ∧
    ∀ {α : Type} f (out : α), pointQuery F32 f g pos cutoff out = .error .outOfBounds := by
  obtain ⟨g, hg, h1, h2'⟩ := new_grid (E := PointEntry F32 T)
  refine ⟨g, hg, fun id => ?_, fun f out => query_bad _ f h1 h2' out⟩
  unfold pointAdd
  rw [if_neg (not_not.mpr (size_pos h1)), h1, h2', pos_cell]
  simp only [bind, Except.bind]
  exact pushAt_neg g pos_linear _

lemma ray_len : isFinite F32 (Ray.of F32 size h2 pos pos).len = true := by decide +kernel
lemma ray_cell : round2grid F32 (clampGrid F32 size (Ray.of F32 size h2 pos pos).q0) size = .ok ![-1, 0, 0] := pos_cell

/-- `cell_line_seg_add!` and `map_nearby_line_segs` accessed memory out of bounds. -/
theorem segments : ∃ g : Grid F32 (SegEntry F32 T), Grid.newUnchecked F32 size spacing = .ok g ∧
    (∀ id, segAdd F32 g pos pos id = .error .outOfBounds) ∧
    ∀ {α : Type} f (out : α), segQuery F32 f g pos cutoff out = .error .outOfBounds := by
  obtain ⟨g, hg, h1, h2'⟩ := new_grid (E := SegEntry F32 T)
  refine ⟨g, hg, fun id => ?_, fun f out => query_bad _ f h1 h2' out⟩
  unfold segAdd
  rw [if_neg (not_not.mpr (size_pos h1)), h1, h2']
  dsimp only
  rw [ray_len, if_neg (by simp), ray_cell]
  simp only [bind, Except.bind, dda]
  rw [pushAt_neg g pos_linear]

lemma tri_lo : round2grid F32 (clampGrid F32 size fun k => mul F32 (jmin F32 (jmin F32 (pos k) (pos k)) (pos k)) h2) size =
    .ok ![-1, 0, 0] := by decide +kernel
lemma tri_hi : round2grid F32 (clampGrid F32 size fun k => mul F32 (jmax F32 (jmax F32 (pos k) (pos k)) (pos k)) h2) size =
    .ok ![-1, 0, 0] := by decide +kernel

/-- `cell_triangle_add!` and `map_nearby_triangles` accessed memory out of bounds. -/
theorem triangles : ∃ g : Grid F32 (TriEntry F32 T), Grid.newUnchecked F32 size spacing = .ok g ∧
    (∀ id, triAdd F32 g (fun _ => pos) id = .error .outOfBounds) ∧
    ∀ {α : Type} f (out : α), triQuery F32 f g pos cutoff out = .error .outOfBounds := by
  obtain ⟨g, hg, h1, h2'⟩ := new_grid (E := TriEntry F32 T)
  refine ⟨g, hg, fun id => ?_, fun f out => ?_⟩
  · unfold triAdd
    dsimp only
    rw [if_neg (not_not.mpr (size_pos h1)), if_neg (by decide +kernel), h1, h2', tri_lo, tri_hi]
    simp only [bind, Except.bind]
    have r : ∀ k, range ((![-1, 0, 0] : Z3) k) ((![-1, 0, 0] : Z3) k) = [(![-1, 0, 0] : Z3) k] := by decide
    rw [r, r, r]
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
    rw [pushAt_neg g (by decide)]
  · unfold triQuery
    rw [if_neg (by decide +kernel), if_neg (not_not.mpr (size_pos h1)), h1, h2', pos_cell]
    exact query_bad _ f h1 h2' out
end CellLists.Counterexample
