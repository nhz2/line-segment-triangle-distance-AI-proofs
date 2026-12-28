import CellLists.Rules

/-! The entries `cell_add!` stores for the bounding box of a triangle and the
bit test that picks one of them. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

/-! ### The bit test -/

/-- `box_ends`, from the six comparisons. -/
def endsOf (a b : Fin 3 → Bool) : UInt8 :=
  (((bit (a 2) <<< 2) ||| (bit (b 2) <<< (2 + 3))) ||| ((bit (a 1) <<< 1) ||| (bit (b 1) <<< (1 + 3)))) |||
    ((bit (a 0) <<< 0) ||| (bit (b 0) <<< (0 + 3)))

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
lemma ends_test : ∀ a0 a1 a2 b0 b1 b2 c0 c1 c2 d0 d1 d2 : Bool,
    (endsOf ![a0, a1, a2] ![b0, b1, b2] &&& endsOf ![c0, c1, c2] ![d0, d1, d2] =
      endsOf ![c0, c1, c2] ![d0, d1, d2]) ↔
    ((c0 → a0) ∧ (c1 → a1) ∧ (c2 → a2) ∧ (d0 → b0) ∧ (d1 → b1) ∧ (d2 → b2)) := by
  decide +kernel

/-- `box_ends` of the entry in the cell `i`. -/
def boxBits (lo hi i : Z3) : UInt8 :=
  (boxEndBits (i 2) (lo 2) (hi 2) 2 ||| boxEndBits (i 1) (lo 1) (hi 1) 1) ||| boxEndBits (i 0) (lo 0) (hi 0) 0

lemma boxBits_test (lo hi i p : Z3) :
    (boxBits lo hi i &&& ((boxEndMask (i 2) (p 2) 2 ||| boxEndMask (i 1) (p 1) 1) ||| boxEndMask (i 0) (p 0) 0) =
      ((boxEndMask (i 2) (p 2) 2 ||| boxEndMask (i 1) (p 1) 1) ||| boxEndMask (i 0) (p 0) 0)) ↔
    ∀ k, (i k > p k → i k = lo k) ∧ (i k < p k → i k = hi k) := by
  have h := ends_test (i 0 == lo 0) (i 1 == lo 1) (i 2 == lo 2) (i 0 == hi 0) (i 1 == hi 1) (i 2 == hi 2)
    (decide (i 0 > p 0)) (decide (i 1 > p 1)) (decide (i 2 > p 2))
    (decide (i 0 < p 0)) (decide (i 1 < p 1)) (decide (i 2 < p 2))
  refine Iff.trans (by exact h) ?_
  simp only [decide_eq_true_eq, beq_iff_eq, Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩, fun k => k.elim0⟩
  · rintro ⟨⟨h1, h4⟩, ⟨h2, h5⟩, ⟨h3, h6⟩, -⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- The one cell of the box that passes the test: the closest one to `p`. -/
def owner (lo hi p : Z3) : Z3 := fun k => max (lo k) (min (p k) (hi k))

lemma test_iff_owner {lo hi i p : Z3} (hi' : ∀ k, lo k ≤ i k ∧ i k ≤ hi k) :
    (∀ k, (i k > p k → i k = lo k) ∧ (i k < p k → i k = hi k)) ↔ i = owner lo hi p := by
  constructor
  · intro h; funext k
    have := h k; have := hi' k
    unfold owner; omega
  · intro h k
    have := hi' k
    have hk : i k = max (lo k) (min (p k) (hi k)) := congrFun h k
    omega

/-! ### The cells of a box -/

/-- The cells of a box, in loop order. -/
def boxList (lo hi : Z3) : List Z3 :=
  (range (lo 2) (hi 2)).flatMap fun iz => (range (lo 1) (hi 1)).flatMap fun iy =>
    (range (lo 0) (hi 0)).flatMap fun ix => [![ix, iy, iz]]

lemma mem_boxList {lo hi i : Z3} : i ∈ boxList lo hi ↔ ∀ k, lo k ≤ i k ∧ i k ≤ hi k := by
  simp only [boxList, List.mem_flatMap, mem_range, List.mem_singleton]
  constructor
  · rintro ⟨z, hz, y, hy, x, hx, rfl⟩
    intro k; fin_cases k <;> assumption
  · intro h
    exact ⟨i 2, h 2, i 1, h 1, i 0, h 0, by funext k; fin_cases k <;> rfl⟩

lemma nodup_boxList (lo hi : Z3) : (boxList lo hi).Nodup := by
  unfold boxList
  rw [List.nodup_flatMap]
  refine ⟨fun z _ => ?_, (nodup_range _ _).imp fun {a b} hab => ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun y _ => ?_, (nodup_range _ _).imp fun {a b} hab => ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ => by simp, (nodup_range _ _).imp fun {a b} hab => ?_⟩
      intro i hi hj
      rw [List.mem_singleton] at hi hj
      exact hab (congrFun (hi.symm.trans hj) 0)
    · intro i hi hj
      simp only [List.mem_flatMap, List.mem_singleton] at hi hj
      obtain ⟨_, _, hi⟩ := hi; obtain ⟨_, _, hj⟩ := hj
      exact hab (congrFun (hi.symm.trans hj) 1)
  · intro i hi hj
    simp only [List.mem_flatMap, List.mem_singleton] at hi hj
    obtain ⟨_, _, _, _, hi⟩ := hi; obtain ⟨_, _, _, _, hj⟩ := hj
    exact hab (congrFun (hi.symm.trans hj) 2)

section
variable {I : Interchange} [I.Valid] {E : Type}

/-- If only one cell passes the ownership test, there is only one place for a call. -/
lemma objCalls_unique (hit : Z3 → E → Option (Vec3 I)) (vis : List Z3) {l : List Z3} (hn : l.Nodup)
    (e : Z3 → E) {o : Z3} (ho : o ∈ l) (h : ∀ i ∈ l, i ≠ o → hit i (e i) = none) :
    objCalls hit vis (l.map fun i => (i, e i)) = objCalls hit vis [(o, e o)] := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem ho
  rw [List.nodup_append, List.nodup_cons] at hn
  rw [List.map_append, List.map_cons]
  apply objCalls_owner
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact h i (by simp [hi]) (hn.2.2 i hi o (by simp))
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact h i (by simp [hi]) (fun hc => hn.2.1.1 (hc ▸ hi))

/-- A loop of pushes that never fails. -/
lemma foldlM_push {β : Type} (body : Grid I E → β → Exec (Grid I E)) (t : β → List (ℤ × E))
    {sz : Z3} {h2 : I.Word} (l : List β)
    (h : ∀ x ∈ l, ∀ (g : Grid I E) em, g.Holds em → g.size = sz → g.h2 = h2 →
      ∃ g', body g x = .ok g' ∧ g'.size = sz ∧ g'.h2 = h2 ∧ g'.Holds (em ++ t x))
    (g : Grid I E) (em : List (ℤ × E)) (hg : g.Holds em) (h1 : g.size = sz) (h2' : g.h2 = h2) :
    ∃ g', l.foldlM body g = .ok g' ∧ g'.size = sz ∧ g'.h2 = h2 ∧ g'.Holds (em ++ l.flatMap t) := by
  induction l generalizing g em with
  | nil => exact ⟨g, rfl, h1, h2', by simpa using hg⟩
  | cons x l ih =>
    obtain ⟨g', a, b, c, d⟩ := h x (by simp) g em hg h1 h2'
    obtain ⟨g'', a', b', c', d'⟩ := ih (fun y hy => h y (by simp [hy])) g' _ d b c
    refine ⟨g'', ?_, b', c', by simpa using d'⟩
    rw [List.foldlM_cons, a]; exact a'

/-- The three loops of `cell_add!` for a triangle. -/
theorem box_push {sz : Z3} {h2 : I.Word} {lo hi : Z3} (hlo : ∀ k, 0 ≤ lo k) (hhi : ∀ k, hi k < sz k)
    (e : Z3 → E) (g : Grid I E) (em : List (ℤ × E)) (hg : g.Holds em) (h1 : g.size = sz) (h2' : g.h2 = h2) :
    ∃ g', (range (lo 2) (hi 2)).foldlM (fun g iz =>
        (range (lo 1) (hi 1)).foldlM (fun g iy =>
          (range (lo 0) (hi 0)).foldlM (fun g ix =>
            g.pushAt (ix + iy * strides sz 1 + iz * strides sz 2) (e ![ix, iy, iz])) g) g) g = .ok g' ∧
      g'.size = sz ∧ g'.h2 = h2 ∧ g'.Holds (em ++ (boxList lo hi).map fun i => (linear sz i, e i)) := by
  unfold boxList
  rw [List.map_flatMap]
  apply foldlM_push _ _ _ _ g em hg h1 h2'
  intro iz hz g em hg h1 h2'
  rw [List.map_flatMap]
  apply foldlM_push _ _ _ _ g em hg h1 h2'
  intro iy hy g em hg h1 h2'
  rw [List.map_flatMap]
  apply foldlM_push _ _ _ _ g em hg h1 h2'
  intro ix hx g em hg h1 h2'
  rw [mem_range] at hx hy hz
  have hin : InBox sz ![ix, iy, iz] := by
    intro k
    have a0 := hlo k; have a1 := hhi k
    fin_cases k
    · exact ⟨a0.trans hx.1, hx.2.trans_lt a1⟩
    · exact ⟨a0.trans hy.1, hy.2.trans_lt a1⟩
    · exact ⟨a0.trans hz.1, hz.2.trans_lt a1⟩
  have hli : ix + iy * strides sz 1 + iz * strides sz 2 = linear sz ![ix, iy, iz] := by
    simp [linear, strides]; ring
  have hb := linear_bounds hin
  rw [hli]
  obtain ⟨g', a, b, c, -, d⟩ := hg.pushAt hb.1 (by rw [hg.1, h1]; exact hb.2) (e ![ix, iy, iz])
  exact ⟨g', a, b.trans h1, c.trans h2', by simpa using d⟩
end
end CellLists
