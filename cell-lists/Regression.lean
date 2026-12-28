import CellLists.Trace

/-!
# Regression proofs for SimplexCellLists.jl 0.3.5 (commit `3a49ac7`)

The first two checks pin the error bounds to the numerical constants for
binary32 and binary64. `rounded_cell` distinguishes rounded cell assignment
from exact containment. The one-cell examples distinguish the actual queries
from three queries that preserve the numerical rules for in-range objects
but change the callbacks.
The computations use kernel reduction for both IEEE formats.
-/
namespace CellLists.Regression
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

variable (fmt : DistanceAccuracy.Format)

/-- For Float32 the spacing at one is 2⁻²³ and the least normal is 2⁻¹²⁶. -/
theorem margin32 (L : ℝ) :
    margin .binary32 L = 64 * (1 / 2^23) * L + Real.sqrt (Real.sqrt (1 / 2^126)) := by
  norm_num [margin, Format.interchange, fp32, FP.IEEE.binary32, FP.IEEE.Format.unitRoundoff,
    fourthRoot, FP.IEEE.Format.minNormal]

set_option exponentiation.threshold 2048 in
/-- For Float64 the spacing at one is 2⁻⁵² and the least normal is 2⁻¹⁰²². -/
theorem margin64 (L : ℝ) :
    margin .binary64 L = 64 * (1 / 2^52) * L + Real.sqrt (Real.sqrt (1 / 2^1022)) := by
  norm_num [margin, Format.interchange, fp64, FP.IEEE.binary64, FP.IEEE.Format.unitRoundoff,
    fourthRoot, FP.IEEE.Format.minNormal]

set_option exponentiation.threshold 2048 in
private theorem one_le_limit : 1 ≤ limit fmt := by
  rw [limit, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), one_mul]
  have hm : (4 : ℝ) ^ 4 ≤ fmt.interchange.format.maxFinite := by
    cases fmt <;> norm_num [Format.interchange, fp32, fp64, FP.IEEE.binary32,
      FP.IEEE.binary64, FP.IEEE.Format.maxFinite]
  apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 4) (fourthRoot_nonneg _)
    (by decide : (4 : ℕ) ≠ 0)).mp
  rw [fourthRoot_pow_four (le_trans (by norm_num) hm)]
  exact hm

private theorem unit_spacing {sz : Z3} (h : SizeOK fmt sz) :
    GridLimits fmt sz (one fmt.interchange) :=
  ⟨h, 1, val_iff_decode.mp (one_val fmt), mm_le_one fmt, one_le_limit fmt⟩

/-- All axis limits hold and the count fits in Int64. The byte count does not. -/
theorem byte_limit (E : Type) :
    Grid.new (E := E) fmt.interchange ![2 ^ 20, 2 ^ 20, 2 ^ 19] (one fmt.interchange) =
      .error .argument := by
  rw [new_result (unit_spacing fmt (by unfold SizeOK; cases fmt <;> decide +kernel))]
  rfl

theorem overflow (E : Type) :
    Grid.new (E := E) fmt.interchange ![2 ^ 21, 2 ^ 21, 2 ^ 21] (one fmt.interchange) =
      .error .overflow := by
  rw [new_result (unit_spacing fmt (by unfold SizeOK; cases fmt <;> decide +kernel))]
  rfl

private theorem unit_limits : GridLimits fmt ![1, 1, 1] (one fmt.interchange) :=
  unit_spacing fmt (by unfold SizeOK; cases fmt <;> decide +kernel)

private def initial (I : Interchange) [I.Valid] (E : Type) : Grid I E :=
  ⟨Array.replicate 1 Cell.empty, ![1, 1, 1], mul I (ofInt I 2) (inv I (one I))⟩

private theorem unit_grid {E : Type} :
    Grid.new fmt.interchange ![1, 1, 1] (one fmt.interchange) = .ok (initial fmt.interchange E) := by
  rw [new_result (unit_limits fmt)]
  rfl

private def origin (I : Interchange) : Vec3 I := fun _ => zero I

private theorem origin_within : Within fmt (.point (origin fmt.interchange)) :=
  ⟨0, le_rfl, lt_of_lt_of_le zero_lt_one (one_le_limit fmt),
    fun _ _ => ⟨0, val_iff_decode.mp zero_val, by simp⟩⟩

section
variable (I : Interchange) [I.Valid]

private def pointOps : List (Op (Vec3 I) ℕ) :=
  [.add (origin I) 1, .add (fun _ => inf I) 2]

/-- Replace the callback on a point at infinity by a second callback on the origin. -/
private def changedPoints {α : Type} (f : PointEntry I ℕ → Vec3 I → α → α × Bool) :=
  pointQuery I (fun e sep a =>
    if e.pos 0 = inf I then f ⟨origin I, 1⟩ (origin I) a else f e sep a)

private def xAxis : Vec3 I := ![one I, zero I, zero I]
private def yAxis : Vec3 I := ![zero I, one I, zero I]

private def segmentOps : List (Op (Segment I) ℕ) :=
  [.add ![origin I, xAxis I] 1, .add ![origin I, yAxis I] 1]

/-- Change the direction of a segment but preserve its start, ID and separation. -/
private def changedSegments {α : Type} (f : SegEntry I ℕ → Vec3 I → α → α × Bool) :=
  segQuery I (fun e => f {e with dHat := xAxis I})

private def triangleOps : List (Op (Triangle I) ℕ) :=
  [.add ![origin I, xAxis I, yAxis I] 1]

/-- Clear the box mask but keep the ID, triangle and separation. -/
private def changedTriangles {α : Type} (f : TriEntry I ℕ → Vec3 I → α → α × Bool) :=
  triQuery I (fun e => f {e with boxEnds := 0})

end

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- The 0.3.5 storage description needs a rounding qualification. In a grid
of width three and spacing 1.5, the Float64 immediately below -0.75 lies in
the first cell. The scaled position rounds onto the face. The entry goes in
the second cell and a query at that point still reports it exactly once. -/
theorem rounded_cell :
    let h : fp64.Word := 0x3ff8000000000000#64
    let x : fp64.Word := 0xbfe8000000000001#64
    let p : Vec3 fp64 := ![x, zero fp64, zero fp64]
    let q : ℚ := -3 / 4 - 1 / 2^53
    IEEEBridge.value? fp64 h = some (3 / 2) ∧ IEEEBridge.value? fp64 x = some q ∧
    ⌊q / (3 / 2) + 3 / 2⌋ = 0 ∧
    (do
      let g ← Grid.new fp64 ![3, 1, 1] h
      let g ← pointAdd fp64 g p (7 : ℕ)
      let ids ← pointQuery fp64 (fun e _ ids => (e.id :: ids, true)) g p (one fp64) []
      return ((g.cells.map Cell.len).toList, ids)).toOption = some ([0, 1, 0], [7]) := by
  decide +kernel

/-- At infinite cutoff the callback must see IDs 1 and 2, even though only
the first point is in range. The altered query would report 1 twice. -/
theorem points_rejected :
    ¬ Contract (fmt := fmt) (T := ℕ) .point PointEmits
      (fun pos cutoff _ => pointHit fmt.interchange pos cutoff)
      (pointAdd fmt.interchange) (changedPoints fmt.interchange) := by
  intro h
  have eq := (points_contract fmt ℕ).query_eq h (pointEmits_unique fmt ℕ)
    (unit_limits fmt) (unit_grid fmt) (pointOps fmt.interchange) (origin_within fmt)
    inf_val (fun e _ ids => (ids ++ [e.id], true)) ([] : List ℕ)
  refine absurd (congrArg Except.toOption eq) ?_
  cases fmt <;> decide +kernel

/-- Both segments have ID 1 and start at the origin. Only the first one has
unit x direction. The second one cannot borrow the first one's entry. -/
theorem segments_rejected :
    ¬ Contract (fmt := fmt) (T := ℕ) .segment SegEmits
      (fun pos cutoff _ => segHit fmt.interchange pos cutoff)
      segAdd' (changedSegments fmt.interchange) := by
  intro h
  have eq := (segments_contract fmt ℕ).query_eq h (segEmits_unique fmt ℕ)
    (unit_limits fmt) (unit_grid fmt) (segmentOps fmt.interchange) (origin_within fmt)
    (one_val fmt) (fun e _ ds => (ds ++ [e.dHat 0 == one fmt.interchange], true)) ([] : List Bool)
  refine absurd (congrArg Except.toOption eq) ?_
  cases fmt <;> decide +kernel

/-- The one-cell box has all six end bits set. The query cannot clear them. -/
theorem triangles_rejected :
    ¬ Contract (fmt := fmt) (T := ℕ) .triangle TriEmits (triHit fmt.interchange)
      (triAdd fmt.interchange) (changedTriangles fmt.interchange) := by
  intro h
  have eq := (triangles_contract fmt ℕ).query_eq h (triEmits_unique fmt ℕ)
    (unit_limits fmt) (unit_grid fmt) (triangleOps fmt.interchange) (origin_within fmt)
    (one_val fmt) (fun e _ masks => (masks ++ [e.boxEnds], true)) ([] : List UInt8)
  refine absurd (congrArg Except.toOption eq) ?_
  cases fmt <;> decide +kernel

#print axioms margin32
#print axioms margin64
#print axioms byte_limit
#print axioms overflow
#print axioms rounded_cell
#print axioms points_rejected
#print axioms segments_rejected
#print axioms triangles_rejected
end CellLists.Regression
