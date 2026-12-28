import CellLists.Point
import CellLists.Segment
import CellLists.Triangle

/-!
# The cell list contract of SimplexCellLists.jl 0.3.5

The source is commit `3a49ac76c4daa890236f99fcee105702a395a66b`.
`ObjRules.map_nearby` gives the error guarantees in the form used by the
`map_nearby` docstring in `src/pointcelllist.jl`.

* `points_contract`, `segments_contract`, `triangles_contract`: inside the limits,
  every query follows the rules.
* `new_result` gives the checked element and byte limits on construction.
* `points_add`, `segments_add`, `triangles_add` prove success of in-range additions
  in the model, which assumes that per-cell buffer allocations succeed.
* `points_memory`, `segments_memory`, `triangles_memory`: no input can cause an access
  out of bounds.

`Counterexample.lean` shows that the last ones were false before the constructors
checked the number of cells along each axis.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

variable {fmt : DistanceAccuracy.Format} {S T E : Type}

/-- `cell_add!(scl, x, id)` unpacks the two vertices of the segment. -/
noncomputable def segAdd' (g : Grid fmt.interchange (SegEntry fmt.interchange T)) (x : Segment fmt.interchange) (id : T) :
    Exec (Grid fmt.interchange (SegEntry fmt.interchange T)) := segAdd fmt.interchange g (x 0) (x 1) id

/-- The limit on coordinates and on the grid spacing, `floatmax(F)^(1/4)/4`. -/
noncomputable def limit (fmt : DistanceAccuracy.Format) : ℝ := fourthRoot fmt.interchange.format.maxFinite / 4

/-- The limits on the grid: `size` has between 1 and `maxintfloat(F)` cells per
axis, and `spacing` is in `[floatmin(F)^(1/4), floatmax(F)^(1/4)/4]`. -/
def GridLimits (fmt : DistanceAccuracy.Format) (size : Z3) (spacing : fmt.interchange.Word) : Prop :=
  (∀ k, 1 ≤ size k ∧ size k ≤ maxint fmt) ∧ ∃ h : ℝ, fmt.interchange.decode? spacing = some h ∧
    fourthRoot fmt.interchange.format.minNormal ≤ h ∧ h ≤ limit fmt

/-- All coordinates are finite and less than the limit. -/
def Within (fmt : DistanceAccuracy.Format) (x : Simplex fmt.interchange) : Prop :=
  ∃ L, 0 ≤ L ∧ L < limit fmt ∧ boundedInput fmt.interchange x L

/-- The largest absolute coordinate of a finite query and object. The fallback
for nonfinite words is unused under the two `Within` hypotheses below. -/
noncomputable def pairBound (I : Interchange) (pos : Vec3 I) (x : Simplex I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun jk : Fin 3 × Fin 3 =>
    max |(I.decode? (pos jk.2)).getD 0| |(I.decode? (vertices I x jk.1 jk.2)).getD 0|

theorem admissible_pairBound {pos : Vec3 fmt.interchange} {x : Simplex fmt.interchange}
    (hp : Within fmt (.point pos)) (hx : Within fmt x) :
    admissible fmt.interchange (.point pos) x (pairBound fmt.interchange pos x) := by
  obtain ⟨P, -, hp', hp⟩ := hp
  obtain ⟨X, -, hx', hx⟩ := hx
  have both (j k : Fin 3) :
      max |(fmt.interchange.decode? (pos k)).getD 0|
        |(fmt.interchange.decode? (vertices fmt.interchange x j k)).getD 0| ≤
          pairBound fmt.interchange pos x := by
    unfold pairBound
    exact Finset.le_sup'_of_le _ (Finset.mem_univ (j, k)) le_rfl
  refine ⟨(abs_nonneg _).trans ((le_max_left _ _).trans (both 0 0)),
    lt_of_le_of_lt ?_ (max_lt hp' hx'), ?_, ?_⟩
  · apply Finset.sup'_le
    rintro ⟨j, k⟩ -
    obtain ⟨p, ep, bp⟩ := hp j k
    obtain ⟨v, ev, bv⟩ := hx j k
    simp only [vertices] at ep
    simpa only [ep, ev, Option.getD_some] using max_le_max bp bv
  · intro j k
    obtain ⟨p, ep, -⟩ := hp j k
    refine ⟨p, ep, ?_⟩
    simp only [vertices] at ep
    simpa only [ep, Option.getD_some] using (le_max_left _ _).trans (both j k)
  · intro j k
    obtain ⟨v, ev, -⟩ := hx j k
    refine ⟨v, ev, ?_⟩
    simpa only [ev, Option.getD_some] using (le_max_right _ _).trans (both j k)

/-- Instantiate all five rules with exactly the `ℓ` in the Julia contract. -/
theorem ObjRules.within {src : List (Z3 × E)} {pos : Vec3 fmt.interchange}
    {x : Simplex fmt.interchange} {cutoff : EReal} {calls : List (E × Vec3 fmt.interchange)}
    (h : ObjRules src pos x cutoff calls) (hp : Within fmt (.point pos)) (hx : Within fmt x) :
    RulesAt pos x cutoff calls (pairBound fmt.interchange pos x) :=
  h.2 _ (admissible_pairBound hp hx)

/-- The accuracy guarantee in the `map_nearby` docstring of SimplexCellLists.jl
0.3.5. Use the actual maximum coordinate and the two strict cutoff comparisons
as written there. The at-most-once bound holds even outside the tie interval. -/
theorem ObjRules.map_nearby {src : List (Z3 × E)} {pos : Vec3 fmt.interchange}
    {x : Simplex fmt.interchange} {cutoff : EReal} {calls : List (E × Vec3 fmt.interchange)}
    (h : ObjRules src pos x cutoff calls) (hp : Within fmt (.point pos)) (hx : Within fmt x) :
    let d := distance fmt.interchange (.point pos) x
    let ℓ := pairBound fmt.interchange pos x
    let ε := margin fmt ℓ
    ((d : EReal) < cutoff - ε → calls.length = 1) ∧
    calls.length ≤ 1 ∧
    (cutoff + ε < (d : EReal) → calls = []) ∧
    ∀ c ∈ calls,
      (∀ k, ∃ s : ℝ, fmt.interchange.decode? (c.2 k) = some s) ∧
      |‖decodeVec fmt.interchange c.2‖ - d| ≤ ε ∧
      Metric.infDist (decodeVec fmt.interchange pos + decodeVec fmt.interchange c.2)
        (carrier fmt.interchange x) ≤ ε := by
  obtain ⟨hit, miss, once, sep⟩ := h.within hp hx
  refine ⟨fun hh => hit ?_, once, fun hm => miss ?_, sep⟩
  · rw [EReal.coe_add]
    exact EReal.add_lt_of_lt_sub hh
  · rw [EReal.coe_sub, EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    exact hm

/-- The test of one entry, given the query position, cutoff, cell of the
query position and cell of the entry. Only triangles use both cell indices. -/
abbrev EntryTest (I : Interchange) (E : Type) :=
  Vec3 I → I.Word → Z3 → Z3 → E → Option (Vec3 I)

/-- The cells visited by a query in loop order. A positive cutoff requires
successful computation of the search box, even when the grid is empty of objects. -/
def Visits (I : Interchange) [I.Valid] (sz : Z3) (h2 : I.Word) (pos : Vec3 I)
    (cutoff : I.Word) (vis : List Z3) : Prop :=
  if le I cutoff (zero I) then vis = []
  else ∃ b, queryBounds I sz h2 pos cutoff = .ok b ∧ vis = visited I sz h2 pos cutoff b

/-- After any history, `srcs` gives the entries actually stored for each successful
insertion since the last clear. It is fixed before choosing a query. Repeated IDs
and even identical insertions each get their own list.

For every query in range, `objCalls` uses the visited cells and the entry test on
each insertion separately. This fixes which entry and separation go with each
object, even outside the coordinate limits. The cell traversal visits exactly
these calls with multiplicity. Its order is fixed before choosing the callback,
and `runCalls` stops with the first result whose continuation flag is false. -/
def Contract (kind : S → Simplex fmt.interchange)
    (Emits : Z3 → fmt.interchange.Word → S → T → List (Z3 × E) → Prop)
    (test : EntryTest fmt.interchange E)
    (add : Grid fmt.interchange E → S → T → Exec (Grid fmt.interchange E))
    (query : ∀ {α : Type}, (E → Vec3 fmt.interchange → α → α × Bool) → Grid fmt.interchange E →
      Vec3 fmt.interchange → fmt.interchange.Word → α → Exec α) : Prop :=
  ∀ (size : Z3) (spacing : fmt.interchange.Word) (g0 : Grid fmt.interchange E),
    GridLimits fmt size spacing → Grid.new fmt.interchange size spacing = .ok g0 →
  ∀ ops : List (Op S T), let state := runOps add g0 ops
    ∃ srcs, state.1.Holds (allEntries size srcs) ∧ state.1.size = size ∧ state.1.h2 = g0.h2 ∧
      (∀ src ∈ srcs, ∀ s ∈ src, InBox size s.1) ∧
      List.Forall₂ (fun o src => Emits size g0.h2 o.1 o.2 src) state.2 srcs ∧
    ∀ (pos : Vec3 fmt.interchange) (cutoff : fmt.interchange.Word) (v : EReal),
      Within fmt (.point pos) → Val fmt.interchange cutoff v →
    ∃ p vis, cellWord fmt.interchange size g0.h2 pos = .ok p ∧
      Visits fmt.interchange size g0.h2 pos cutoff vis ∧
      let hit := test pos cutoff p
      let calls := vis.flatMap fun i => cellCalls hit (entriesAt (allEntries size srcs) (linear size i)) i
      List.Forall₂ (fun o src => ObjRules src pos (kind o.1) v (objCalls hit vis src)) state.2 srcs ∧
      calls.Perm (srcs.map (objCalls hit vis)).flatten ∧
      ∀ {α : Type} (f : E → Vec3 fmt.interchange → α → α × Bool) (out : α),
        query f state.1 pos cutoff out = .ok (runCalls f calls out).1

lemma limit_le_cc (fmt : DistanceAccuracy.Format) : limit fmt ≤ cc fmt :=
  le_of_forall_lt_imp_le_of_dense fun _ h => lim_le_cc fmt h

lemma GridLimits.scale {size : Z3} {spacing : fmt.interchange.Word} (h : GridLimits fmt size spacing) :
    ∃ H, ScaleOK fmt (mul fmt.interchange (ofInt fmt.interchange 2) (inv fmt.interchange spacing)) H := by
  obtain ⟨-, h, h1, h2, h3⟩ := h
  exact ScaleOK.of_spacing (val_iff_decode.mpr h1) h2 (h3.trans (limit_le_cc fmt))

/-- Under the grid limits the constructor can fail the checked multiplication
or the byte-size check. Each cell takes 16 bytes on 64-bit Julia. Actual
availability of memory for an accepted request is outside the model. -/
theorem new_result {size : Z3} {spacing : fmt.interchange.Word} (h : GridLimits fmt size spacing) :
    Grid.new (E := E) fmt.interchange size spacing =
      let n := size 0 * size 1 * size 2
      if 2 ^ 63 ≤ n then .error .overflow
      else if 2 ^ 59 ≤ n then .error .argument
      else .ok ⟨Array.replicate n.toNat Cell.empty, size,
        mul fmt.interchange (ofInt fmt.interchange 2) (inv fmt.interchange spacing)⟩ := by
  obtain ⟨H, hH⟩ := h.scale
  obtain ⟨hs, x, h1, h2, -⟩ := h
  have hx := val_iff_decode.mpr h1
  have hx0 : 0 < x := lt_of_lt_of_le (mm_pos fmt) h2
  have a : gt fmt.interchange spacing (zero fmt.interchange) = true :=
    (gt_val hx zero_val).mpr (by exact_mod_cast hx0)
  have b : isFinite fmt.interchange spacing = true := isFinite_iff.mpr ⟨x, hx⟩
  have c := isFinite_iff.mpr ⟨H, hH.val⟩
  have h0 := hs 0; have h1 := hs 1; have h2 := hs 2
  have hm : size 0 * size 1 ≤ size 0 * size 1 * size 2 :=
    le_mul_of_one_le_right (mul_nonneg (by omega) (by omega)) h2.1
  unfold Grid.new Grid.allocate
  dsimp only
  rw [if_neg (not_not.mpr ⟨by omega, by omega, by omega⟩),
    if_neg (not_not.mpr fun k => maxint_eq fmt ▸ (hs k).2), if_neg (by simp [a]), if_neg (by simp [b]),
    if_neg (by simp [c])]
  split_ifs <;> first | rfl | omega

/-- The element count and the byte count must both fit. -/
theorem new_ok {size : Z3} {spacing : fmt.interchange.Word} (h : GridLimits fmt size spacing)
    (hn : size 0 * size 1 * size 2 < 2 ^ 59) :
    ∃ g0 : Grid fmt.interchange E, Grid.new fmt.interchange size spacing = .ok g0 := by
  rw [new_result h]
  dsimp only
  rw [if_neg (by omega), if_neg (by omega)]
  exact ⟨_, rfl⟩

theorem new_ok_iff {size : Z3} {spacing : fmt.interchange.Word} (h : GridLimits fmt size spacing) :
    (∃ g0 : Grid fmt.interchange E, Grid.new fmt.interchange size spacing = .ok g0) ↔
      size 0 * size 1 * size 2 < 2 ^ 59 :=
  ⟨fun ⟨_, hn⟩ => (new_counts hn).2, new_ok h⟩

lemma objRules_nil {src : List (Z3 × E)} {pos : Vec3 fmt.interchange} {x : Simplex fmt.interchange} {v : EReal}
    (hv : v ≤ 0) : ObjRules src pos x v [] := by
  refine ⟨by simp, ?_⟩
  intro L h
  refine ⟨fun hc => ?_, fun _ => rfl, by simp, by simp⟩
  have h1 := distance_nonneg fmt.interchange (.point pos) x
  have h2 : 0 ≤ margin fmt L := by
    have := mul_nonneg (uu_pos fmt).le h.1; have := mm_pos fmt
    rw [margin_eq]; linarith
  have h3 : ((distance fmt.interchange (.point pos) x + margin fmt L : ℝ) : EReal) < 0 := hc.trans_le hv
  have h4 : distance fmt.interchange (.point pos) x + margin fmt L < 0 := by exact_mod_cast h3
  linarith

/-- Combine the storage invariant and the rules for a single insertion. -/
theorem contract_of {kind : S → Simplex fmt.interchange}
    {Emits : Z3 → fmt.interchange.Word → S → T → List (Z3 × E) → Prop}
    {test : EntryTest fmt.interchange E}
    {add : Grid fmt.interchange E → S → T → Exec (Grid fmt.interchange E)}
    {query' : ∀ {α : Type}, (E → Vec3 fmt.interchange → α → α × Bool) → Grid fmt.interchange E →
      Vec3 fmt.interchange → fmt.interchange.Word → α → Exec α}
    (hadd : ∀ sz h2, SizeOK fmt sz → AddSpec sz h2 add (Emits sz h2))
    (hle : ∀ {α : Type} (f : E → Vec3 fmt.interchange → α → α × Bool) g pos cutoff (out : α),
      le fmt.interchange cutoff (zero fmt.interchange) = true → query' f g pos cutoff out = .ok out)
    (hq : ∀ (sz : Z3) (h2 : fmt.interchange.Word) (H : ℝ) (pos : Vec3 fmt.interchange)
      (cutoff : fmt.interchange.Word) (v : EReal) (b : Z3 × Z3) (p : Z3),
      SizeOK fmt sz → ScaleOK fmt h2 H → Val fmt.interchange cutoff v → 0 < v →
      le fmt.interchange cutoff (zero fmt.interchange) = false →
      queryBounds fmt.interchange sz h2 pos cutoff = .ok b → cellWord fmt.interchange sz h2 pos = .ok p →
      (∀ {α : Type} (f : E → Vec3 fmt.interchange → α → α × Bool) (g : Grid fmt.interchange E) (out : α),
        g.size = sz → g.h2 = h2 →
        query' f g pos cutoff out = query fmt.interchange (test pos cutoff p) f g pos cutoff out) ∧
      ∀ x id src, Emits sz h2 x id src →
        ObjRules src pos (kind x) v (objCalls (test pos cutoff p)
          (visited fmt.interchange sz h2 pos cutoff b) src)) :
    Contract kind Emits test add query' := by
  intro size spacing g0 hl hn ops
  obtain ⟨H, hH⟩ := hl.scale
  obtain ⟨n1, n2, n3⟩ := new_spec hn
  rw [← n2] at hH
  have hs : SizeOK fmt size := hl.1
  obtain ⟨srcs, a1, a2, a3, a4, a5⟩ := runOps_holds (hadd _ g0.h2 hs) n3 n1 rfl ops
  refine ⟨srcs, a1, a2, a3, a4, a5, ?_⟩
  rintro pos cutoff v ⟨L, -, hL, hpL⟩ hv
  choose P hP hPL using hpL 0
  have hP' : ∀ k, Val fmt.interchange (pos k) (P k : EReal) := fun k => val_iff_decode.mpr (hP k)
  obtain ⟨y, -, -, hp⟩ := cellWord_ok hs hH (lim_le_cc fmt hL) hP' hPL
  let p : Z3 := fun k => cellOf (size k) (clampR fmt (size k) (y k))
  rcases le_or_gt v 0 with hv0 | hv0
  · have hc := (le_val hv zero_val).mpr (by exact_mod_cast hv0)
    refine ⟨p, [], hp, by simp [Visits, hc], ?_, ?_, ?_⟩
    · refine a5.imp fun _ src _ => ?_
      have hempty : objCalls (test pos cutoff p) [] src = [] := by
        simp [objCalls, List.flatMap_eq_nil_iff]
      rw [hempty]
      exact objRules_nil hv0
    · exact calls_perm _ (by simp) (by simp) _ a4
    · intro α f out
      exact hle f _ pos cutoff out hc
  · have hc : le fmt.interchange cutoff (zero fmt.interchange) = false := by
      rw [Bool.eq_false_iff]
      intro h
      exact absurd ((le_val hv zero_val).mp h) (not_le.mpr (by exact_mod_cast hv0))
    obtain ⟨b, hb⟩ := queryBounds_exists hs hH hP' hPL (lim_le_cc fmt hL) hv hv0
    obtain ⟨hquery, hrules⟩ := hq size _ H pos cutoff v b p hs hH hv hv0 hc hb hp
    have hbox := queryBounds_safe hs hb
    refine ⟨p, visited fmt.interchange size g0.h2 pos cutoff b, hp, ?_,
      a5.imp (fun o src h => hrules o.1 o.2 src h), calls_perm _ (nodup_visited _ _ _ _ _) ?_ srcs a4, ?_⟩
    · rw [Visits, if_neg (by simp [hc])]
      exact ⟨b, hb, rfl⟩
    · intro i hi k
      have := (mem_visited.mp hi).1 k
      exact ⟨(hbox k).1.trans this.1, this.2.trans_lt (hbox k).2⟩
    · intro α f out
      refine (hquery f _ out a2 a3).trans ?_
      have := query_calls (test pos cutoff p) f a1 pos cutoff out hc
        (positive_of (by rw [a2]; exact hs)) (b := b)
        (by rw [a2, a3]; exact hb) (by rw [a2]; exact hbox)
      rw [a2, a3] at this
      exact this

/-! ### Inside the limits -/

/-- `PointCellList` -/
theorem points_contract (fmt : DistanceAccuracy.Format) (T : Type) :
    Contract (fmt := fmt) (T := T) .point PointEmits
      (fun pos cutoff _ => pointHit fmt.interchange pos cutoff)
      (pointAdd fmt.interchange) (pointQuery fmt.interchange) := by
  refine contract_of (fun _ h2 hs => pointAdd_spec hs h2) ?_ ?_
  · intro α f g pos cutoff out h; simp [pointQuery, query, h]
  · intro sz h2 H pos cutoff v b p hs hh hv hv0 _ hb _
    exact ⟨fun _ _ _ _ _ => rfl, fun x id src h => point_rules hs hh hv hv0 hb h⟩

/-- `LineSegCellList` -/
theorem segments_contract (fmt : DistanceAccuracy.Format) (T : Type) :
    Contract (fmt := fmt) (T := T) .segment SegEmits
      (fun pos cutoff _ => segHit fmt.interchange pos cutoff)
      segAdd' (segQuery fmt.interchange) := by
  refine contract_of (fun _ h2 hs => segAdd_spec hs h2) ?_ ?_
  · intro α f g pos cutoff out h; simp [segQuery, query, h]
  · intro sz h2 H pos cutoff v b p hs hh hv hv0 _ hb _
    exact ⟨fun _ _ _ _ _ => rfl, fun x id src h => seg_rules hs hh hv hv0 hb h⟩

/-- `TriangleCellList` -/
theorem triangles_contract (fmt : DistanceAccuracy.Format) (T : Type) :
    Contract (fmt := fmt) (T := T) .triangle TriEmits (triHit fmt.interchange)
      (triAdd fmt.interchange) (triQuery fmt.interchange) := by
  refine contract_of (fun _ h2 hs => triAdd_spec hs h2) ?_ ?_
  · intro α f g pos cutoff out h; simp [triQuery, h]
  · intro sz h2 H pos cutoff v b p hs hh hv hv0 hle hb hp
    refine ⟨?_, fun x id src h => tri_rules hs hh hv hv0 hb hp h⟩
    intro α f g out h1 h2'
    subst h1 h2'
    unfold cellWord at hp
    unfold triQuery
    rw [hle, if_neg (by simp), if_neg (not_not.mpr (positive_of hs)), hp]
    rfl

/-- Inside the limits, an operation can always add an object in the model
with successful per-cell buffer allocations. -/
def AddOK (kind : S → Simplex fmt.interchange)
    (add : Grid fmt.interchange E → S → T → Exec (Grid fmt.interchange E)) : Prop :=
  ∀ (size : Z3) (spacing : fmt.interchange.Word) (g0 : Grid fmt.interchange E),
    GridLimits fmt size spacing → Grid.new fmt.interchange size spacing = .ok g0 →
  ∀ (ops : List (Op S T)) (x : S) (id : T), Within fmt (kind x) →
    ∃ g, add (runOps add g0 ops).1 x id = .ok g

lemma addOK_of {kind : S → Simplex fmt.interchange}
    {add : Grid fmt.interchange E → S → T → Exec (Grid fmt.interchange E)}
    {Emits : Z3 → fmt.interchange.Word → S → T → List (Z3 × E) → Prop}
    (hadd : ∀ sz h2, SizeOK fmt sz → AddSpec sz h2 add (Emits sz h2))
    (h : ∀ (g : Grid fmt.interchange E) em H x id, g.Holds em → SizeOK fmt g.size → ScaleOK fmt g.h2 H →
      Within fmt (kind x) → ∃ g', add g x id = .ok g') : AddOK kind add := by
  intro size spacing g0 hl hn ops x id hx
  obtain ⟨H, hH⟩ := hl.scale
  obtain ⟨n1, n2, n3⟩ := new_spec hn
  obtain ⟨srcs, a1, a2, a3, -, -⟩ := runOps_holds (hadd _ _ hl.1) n3 n1 n2 ops
  exact h _ _ H x id a1 (by rw [a2]; exact hl.1) (by rw [a3]; exact hH) hx

theorem points_add (fmt : DistanceAccuracy.Format) (T : Type) :
    AddOK (fmt := fmt) (T := T) .point (pointAdd fmt.interchange) :=
  addOK_of (Emits := PointEmits) (fun _ h2 hs => pointAdd_spec hs h2) fun _ _ _ _ id hg hs hh ⟨_, _, hL, hx⟩ =>
    pointAdd_ok hg hs hh hL hx id
theorem segments_add (fmt : DistanceAccuracy.Format) (T : Type) :
    AddOK (fmt := fmt) (T := T) .segment segAdd' :=
  addOK_of (Emits := SegEmits) (fun _ h2 hs => segAdd_spec hs h2) fun _ _ _ _ id hg hs hh ⟨_, h0, hL, hx⟩ =>
    segAdd_ok hg hs hh h0 hL hx id
theorem triangles_add (fmt : DistanceAccuracy.Format) (T : Type) :
    AddOK (fmt := fmt) (T := T) .triangle (triAdd fmt.interchange) :=
  addOK_of (Emits := TriEmits) (fun _ h2 hs => triAdd_spec hs h2) fun _ _ _ _ id hg hs hh ⟨_, _, hL, hx⟩ =>
    triAdd_ok hg hs hh hL hx id

/-! ### Memory accesses for all inputs -/

/-- For any list that the constructor returns, and any other inputs (also zero cells, NaN, and
infinity), operations and queries can only throw an `ArgumentError` or `InexactError`. They
don't access memory out of bounds, don't read uninitialized memory, and stop. -/
def MemorySafe (add : Grid fmt.interchange E → S → T → Exec (Grid fmt.interchange E))
    (query : ∀ {α : Type}, (E → Vec3 fmt.interchange → α → α × Bool) → Grid fmt.interchange E →
      Vec3 fmt.interchange → fmt.interchange.Word → α → Exec α) : Prop :=
  ∀ (size : Z3) (spacing : fmt.interchange.Word) (g0 : Grid fmt.interchange E),
    Grid.new fmt.interchange size spacing = .ok g0 →
  ∀ ops : List (Op S T), let g := (runOps add g0 ops).1
    (∀ x id, (∃ g', add g x id = .ok g') ∨ add g x id = .error .argument ∨ add g x id = .error .inexact) ∧
    ∀ {α : Type} (f : E → Vec3 fmt.interchange → α → α × Bool) (pos : Vec3 fmt.interchange)
      (cutoff : fmt.interchange.Word) (out : α),
      (∃ a, query f g pos cutoff out = .ok a) ∨ query f g pos cutoff out = .error .inexact

lemma memorySafe_of {add : Grid fmt.interchange E → S → T → Exec (Grid fmt.interchange E)}
    {query' : ∀ {α : Type}, (E → Vec3 fmt.interchange → α → α × Bool) → Grid fmt.interchange E →
      Vec3 fmt.interchange → fmt.interchange.Word → α → Exec α}
    {Emits : Z3 → fmt.interchange.Word → S → T → List (Z3 × E) → Prop}
    (hadd : ∀ sz h2, SizeOK fmt sz → AddSpec sz h2 add (Emits sz h2))
    (hadd0 : ∀ g x id, ¬ g.positive → add g x id = .error .argument)
    (hq0 : ∀ {α : Type} (f : E → Vec3 fmt.interchange → α → α × Bool) g pos cutoff (out : α),
      ¬ g.positive → query' f g pos cutoff out = .ok out)
    (hq : ∀ {α : Type} (f : E → Vec3 fmt.interchange → α → α × Bool) (g : Grid fmt.interchange E) em pos cutoff
      (out : α), g.Holds em → SizeOK fmt g.size →
      (∃ a, query' f g pos cutoff out = .ok a) ∨ query' f g pos cutoff out = .error .inexact) :
    MemorySafe add query' := by
  intro size spacing g0 hn ops
  have hs := new_size hn
  obtain ⟨n1, n2, n3⟩ := new_spec hn
  by_cases hp : g0.positive
  · have hs' : SizeOK fmt size := by
      rw [Grid.positive, n1] at hp
      intro k; refine ⟨?_, hs k⟩
      fin_cases k
      · exact hp.1
      · exact hp.2.1
      · exact hp.2.2
    obtain ⟨srcs, a1, a2, a3, -, -⟩ := runOps_holds (hadd _ _ hs') n3 n1 n2 ops
    refine ⟨fun x id => ?_, fun f pos cutoff out => hq f _ _ pos cutoff out a1 (by rw [a2]; exact hs')⟩
    rcases hadd _ _ hs' _ _ x id a1 a2 a3 with ⟨g', -, h, -⟩ | h
    · exact Or.inl ⟨g', h⟩
    · exact Or.inr h
  · have key : ∀ (ops : List (Op S T)) (s : Grid fmt.interchange E × List (S × T)), ¬ s.1.positive →
        ¬ (ops.foldl (step add) s).1.positive := by
      intro ops
      induction ops with
      | nil => intro s h; exact h
      | cons op ops ih =>
        intro s h
        rw [List.foldl_cons]
        apply ih
        cases op with
        | clear => exact h
        | add x id => simp only [step, hadd0 _ x id h]; exact h
    have hp' := key ops (g0, []) hp
    exact ⟨fun x id => Or.inr (Or.inl (hadd0 _ x id hp')), fun f pos cutoff out => Or.inl ⟨out, hq0 f _ pos cutoff out hp'⟩⟩

lemma query_empty {α : Type} {hit : Z3 → E → Option (Vec3 fmt.interchange)} (f : E → Vec3 fmt.interchange → α → α × Bool)
    {g : Grid fmt.interchange E} (pos : Vec3 fmt.interchange) (cutoff : fmt.interchange.Word) (out : α)
    (h : ¬ g.positive) : query fmt.interchange hit f g pos cutoff out = .ok out := by
  unfold query; split_ifs <;> rfl

theorem points_memory (fmt : DistanceAccuracy.Format) (T : Type) :
    MemorySafe (fmt := fmt) (T := T) (pointAdd fmt.interchange) (pointQuery fmt.interchange) :=
  memorySafe_of (Emits := PointEmits) (fun _ h2 hs => pointAdd_spec hs h2)
    (fun g x id h => by unfold pointAdd; rw [if_pos h])
    (fun f _ pos cutoff out h => query_empty f pos cutoff out h)
    (fun f _ _ pos cutoff out hg hs => query_safe _ f hg hs pos cutoff out)
theorem segments_memory (fmt : DistanceAccuracy.Format) (T : Type) :
    MemorySafe (fmt := fmt) (T := T) segAdd' (segQuery fmt.interchange) :=
  memorySafe_of (Emits := SegEmits) (fun _ h2 hs => segAdd_spec hs h2)
    (fun g x id h => by unfold segAdd' segAdd; rw [if_pos h])
    (fun f _ pos cutoff out h => query_empty f pos cutoff out h)
    (fun f _ _ pos cutoff out hg hs => query_safe _ f hg hs pos cutoff out)
theorem triangles_memory (fmt : DistanceAccuracy.Format) (T : Type) :
    MemorySafe (fmt := fmt) (T := T) (triAdd fmt.interchange) (triQuery fmt.interchange) := by
  refine memorySafe_of (Emits := TriEmits) (fun _ h2 hs => triAdd_spec hs h2)
    (fun g x id h => by unfold triAdd; dsimp only; rw [if_pos h]) ?_ ?_
  · intro α f g pos cutoff out h
    unfold triQuery; split_ifs <;> rfl
  · intro α f g em pos cutoff out hg hs
    unfold triQuery
    by_cases h1 : le fmt.interchange cutoff (zero fmt.interchange) = true
    · rw [if_pos h1]; exact Or.inl ⟨_, rfl⟩
    · rw [if_neg h1, if_neg (not_not.mpr (positive_of hs))]
      simp only [bind, Except.bind]
      split
      · next e h => right; rw [round2grid_error h]
      · exact query_safe _ f hg hs pos cutoff out
end CellLists
