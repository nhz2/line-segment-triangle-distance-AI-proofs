import CellLists.Main

/-!
# Uniqueness of the callback trace

These lemmas use only the contract and its entry and visit specifications.
They do not unfold the implementation of any query.
-/

namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

variable {fmt : DistanceAccuracy.Format} {S T E : Type}

/-! ### Callback fields, without coordinate bounds or distinct IDs -/

section
variable {sz : Z3} {h2 : fmt.interchange.Word} {pos : Vec3 fmt.interchange}
  {v : EReal} {id : T}

theorem ObjRules.point_entry {x : Vec3 fmt.interchange}
    {src : List (Z3 × PointEntry fmt.interchange T)}
    {calls : List (PointEntry fmt.interchange T × Vec3 fmt.interchange)}
    (h : ObjRules src pos (.point x) v calls) (he : PointEmits sz h2 x id src)
    (c) (hc : c ∈ calls) : c.1 = ⟨x, id⟩ := by
  obtain ⟨_, rfl, -⟩ := he
  obtain ⟨_, hm⟩ := h.1 c hc
  exact congrArg Prod.snd (List.mem_singleton.mp hm)

/-- The start, ID and computed direction are common to every entry of this
insertion. Its interval and end flag come from the particular entry in `src`. -/
theorem ObjRules.segment_entry {x : Segment fmt.interchange}
    {src : List (Z3 × SegEntry fmt.interchange T)}
    {calls : List (SegEntry fmt.interchange T × Vec3 fmt.interchange)}
    (h : ObjRules src pos (.segment x) v calls) (he : SegEmits sz h2 x id src)
    (c) (hc : c ∈ calls) :
    c.1.id = id ∧ c.1.p0 = x 0 ∧ c.1.dHat = (Ray.of fmt.interchange sz h2 (x 0) (x 1)).dHat := by
  obtain ⟨-, _, -, rfl⟩ := he
  obtain ⟨i, hm⟩ := h.1 c hc
  exact ddaCells_same _ _ _ _ _ _ _ (i, c.1) hm

theorem ObjRules.triangle_entry {x : Triangle fmt.interchange}
    {src : List (Z3 × TriEntry fmt.interchange T)}
    {calls : List (TriEntry fmt.interchange T × Vec3 fmt.interchange)}
    (h : ObjRules src pos (.triangle x) v calls) (he : TriEmits sz h2 x id src)
    (c) (hc : c ∈ calls) :
    ∃ lo hi i, cellWord fmt.interchange sz h2 (triMin fmt.interchange x) = .ok lo ∧
      cellWord fmt.interchange sz h2 (triMax fmt.interchange x) = .ok hi ∧
      i ∈ boxList lo hi ∧ c.1 = ⟨id, x, boxBits lo hi i⟩ := by
  obtain ⟨lo, hi, hlo, hhi, rfl⟩ := he
  obtain ⟨_, hm⟩ := h.1 c hc
  obtain ⟨i, hi', heq⟩ := List.mem_map.mp hm
  exact ⟨lo, hi, i, hlo, hhi, hi', congrArg Prod.snd heq.symm⟩

end

/-! ### Early stop -/

/-- A callback recording what it sees, including the last call. -/
def recordCalls {α : Type} (f : E → S → α → α × Bool) (e : E) (s : S)
    (state : α × List (E × S)) : (α × List (E × S)) × Bool :=
  let (a, cont) := f e s state.1
  ((a, state.2 ++ [(e, s)]), cont)

/-- Apply the contract to `f` and `recordCalls f` with the same full call
list. The log is the full list or a prefix ending in the first false result.
The accumulator returned by that call is retained. -/
theorem runCalls_prefix {α : Type} (f : E → S → α → α × Bool)
    (calls : List (E × S)) (out : α) :
    let result := runCalls f calls out
    ∃ seen, seen <+: calls ∧
      (∀ log, runCalls (recordCalls f) calls (out, log) = ((result.1, log ++ seen), result.2)) ∧
      (result.2 = true → seen = calls) ∧
      (result.2 = false → ∃ pre e s a, seen = pre ++ [(e, s)] ∧
        runCalls f pre out = (a, true) ∧ f e s a = (result.1, false)) := by
  induction calls generalizing out with
  | nil => exact ⟨[], by simp, by simp [runCalls]⟩
  | cons c calls ih =>
    obtain ⟨e, s⟩ := c
    rcases h : f e s out with ⟨a, _ | _⟩
    · refine ⟨[(e, s)], ⟨calls, rfl⟩, ?_, ?_, ?_⟩
      · simp [recordCalls, runCalls, h]
      · simp [runCalls, h]
      · exact fun _ => ⟨[], e, s, out, rfl, rfl, by simp [runCalls, h]⟩
    · obtain ⟨seen, hp, hlog, hall, hstop⟩ := ih a
      refine ⟨(e, s) :: seen, List.cons_prefix_cons.mpr ⟨rfl, hp⟩, ?_, ?_, ?_⟩
      · intro log
        simpa [runCalls, recordCalls, h] using hlog (log ++ [(e, s)])
      · intro ht
        rw [hall (by simpa [runCalls, h] using ht)]
      · intro hf
        obtain ⟨pre, e', s', a', heq, hpre, hlast⟩ := hstop (by simpa [runCalls, h] using hf)
        exact ⟨(e, s) :: pre, e', s', a', by simp [heq],
          by simp [runCalls, h, hpre], by simpa [runCalls, h] using hlast⟩

/-! ### Determinism -/

/-- Each insertion fixes the entire list of entries, including cell-specific fields. -/
def UniqueEmissions {I : Interchange}
    (Emits : Z3 → I.Word → S → T → List (Z3 × E) → Prop) : Prop :=
  ∀ sz h2, Relator.RightUnique (fun (o : S × T) src => Emits sz h2 o.1 o.2 src)

theorem pointEmits_unique (fmt : DistanceAccuracy.Format) (T : Type) :
    UniqueEmissions (I := fmt.interchange) (PointEmits (fmt := fmt) (T := T)) := by
  rintro sz h2 o l r ⟨i, rfl, hi⟩ ⟨j, rfl, hj⟩
  rw [Except.ok.inj (hi.symm.trans hj)]

theorem segEmits_unique (fmt : DistanceAccuracy.Format) (T : Type) :
    UniqueEmissions (I := fmt.interchange) (SegEmits (fmt := fmt) (T := T)) := by
  rintro sz h2 o l r ⟨-, i, hi, rfl⟩ ⟨-, j, hj, rfl⟩
  rw [Except.ok.inj (hi.symm.trans hj)]

theorem triEmits_unique (fmt : DistanceAccuracy.Format) (T : Type) :
    UniqueEmissions (I := fmt.interchange) (TriEmits (fmt := fmt) (T := T)) := by
  rintro sz h2 o l r ⟨lo, hi, hlo, hhi, rfl⟩ ⟨lo', hi', hlo', hhi', rfl⟩
  rw [Except.ok.inj (hlo.symm.trans hlo'), Except.ok.inj (hhi.symm.trans hhi')]

theorem Visits.unique {I : Interchange} [I.Valid] {sz : Z3} {h2 cutoff : I.Word}
    {pos : Vec3 I} {vis vis' : List Z3} (h : Visits I sz h2 pos cutoff vis)
    (h' : Visits I sz h2 pos cutoff vis') : vis = vis' := by
  unfold Visits at h h'
  split_ifs at h h'
  · exact h.trans h'.symm
  · obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨b', hb', rfl⟩ := h'
    rw [Except.ok.inj (hb.symm.trans hb')]

/-- Two queries satisfying the same contract agree for every callback, including
one that records every entry and separation in order or stops after any prefix.
There is no assumption on the IDs or the coordinates in the history. -/
theorem Contract.query_eq
    {kind : S → Simplex fmt.interchange}
    {Emits : Z3 → fmt.interchange.Word → S → T → List (Z3 × E) → Prop}
    {test : EntryTest fmt.interchange E}
    {add : Grid fmt.interchange E → S → T → Exec (Grid fmt.interchange E)}
    {q q' : ∀ {α : Type}, (E → Vec3 fmt.interchange → α → α × Bool) → Grid fmt.interchange E →
      Vec3 fmt.interchange → fmt.interchange.Word → α → Exec α}
    (h : Contract kind Emits test add q) (h' : Contract kind Emits test add q')
    (hu : UniqueEmissions (I := fmt.interchange) Emits)
    {size : Z3} {spacing : fmt.interchange.Word} {g0 : Grid fmt.interchange E}
    (hl : GridLimits fmt size spacing) (hn : Grid.new fmt.interchange size spacing = .ok g0)
    (ops : List (Op S T)) {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {v : EReal}
    (hp : Within fmt (.point pos)) (hv : Val fmt.interchange cutoff v)
    {α : Type} (f : E → Vec3 fmt.interchange → α → α × Bool) (out : α) :
    q f (runOps add g0 ops).1 pos cutoff out = q' f (runOps add g0 ops).1 pos cutoff out := by
  obtain ⟨srcs, -, -, -, -, hs, hq⟩ := h size spacing g0 hl hn ops
  obtain ⟨srcs', -, -, -, -, hs', hq'⟩ := h' size spacing g0 hl hn ops
  have es : srcs = srcs' := (hu _ _).forall₂ hs hs'
  subst srcs'
  obtain ⟨p, vis, hc, hvis, -, -, run⟩ := hq pos cutoff v hp hv
  obtain ⟨p', vis', hc', hvis', -, -, run'⟩ := hq' pos cutoff v hp hv
  cases Except.ok.inj (hc.symm.trans hc')
  cases hvis.unique hvis'
  exact (run f out).trans (run' f out).symm

end CellLists
