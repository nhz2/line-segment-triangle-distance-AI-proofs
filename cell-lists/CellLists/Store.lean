import CellLists.Model
import Mathlib

/-! What the cells hold after pushes, and the calls a query makes from them. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy.IEEEAlgorithm

/-! ### One cell -/

/-- The elements in use are initialized, and are `es`. -/
def Cell.Good {E : Type} (c : Cell E) (es : List E) : Prop :=
  c.len = es.length ∧ ∀ j (h : j < es.length), c.list[j]? = some (some es[j])

lemma Cell.good_empty {E : Type} : (Cell.empty : Cell E).Good [] := ⟨rfl, by simp⟩

lemma Cell.Good.len_le {E : Type} {c : Cell E} {es : List E} (h : c.Good es) :
    c.len ≤ c.list.size := by
  rw [h.1]
  by_contra hc
  push Not at hc
  have := h.2 c.list.size hc
  simp at this

lemma Cell.store_good {E : Type} {list : Array (Option E)} {es : List E} (e : E)
    (hl : es.length < list.size) (h : ∀ j (h : j < es.length), list[j]? = some (some es[j])) :
    ∃ c, Cell.store list es.length e = .ok c ∧ c.Good (es ++ [e]) := by
  refine ⟨⟨list.set! es.length (some e), es.length + 1⟩, by simp [Cell.store, hl], by simp, ?_⟩
  intro j hj
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | h1
  · rw [List.getElem_append_left h1]
    simp only [Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_setIfInBounds_ne (by omega)]
    exact h j h1
  · subst h1
    simp [Array.getElem?_setIfInBounds_self, hl]

/-- `_cell_push_entry!` never fails, and appends the entry. -/
theorem Cell.push_good {E : Type} {c : Cell E} {es : List E} (h : c.Good es) (e : E) :
    ∃ c', c.push e = .ok c' ∧ c'.Good (es ++ [e]) := by
  have hle := h.len_le
  unfold Cell.push
  dsimp only
  split_ifs with h1 h2
  · rw [h.1]
    apply Cell.store_good
    · rw [Array.size_ofFn]; rw [h.1] at h2; exact h2
    · intro j hj
      have := h.2 j hj
      rw [h.1] at h2
      rw [Array.getElem?_ofFn, dif_pos (by omega)]
      simp [this]
  · omega
  · rw [h.1] at h1 ⊢
    exact Cell.store_good e (by omega) h.2

/-! ### The grid -/

section
variable {I : Interchange} [I.Valid]

/-- The cell index is inside the grid. -/
def InBox (sz i : Z3) : Prop := ∀ k, 0 ≤ i k ∧ i k < sz k

lemma linear_eq (sz i : Z3) : linear sz i = i 0 + i 1 * sz 0 + i 2 * (sz 0 * sz 1) := by
  simp [linear, strides]; ring

lemma linear_bounds {sz i : Z3} (h : InBox sz i) :
    0 ≤ linear sz i ∧ linear sz i < sz 0 * sz 1 * sz 2 := by
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  rw [linear_eq]
  have a1 := mul_nonneg h1.1 (h0.1.trans h0.2.le)
  have a2 := mul_nonneg (h0.1.trans h0.2.le) (h1.1.trans h1.2.le)
  have a3 := mul_nonneg h2.1 a2
  refine ⟨by linarith, ?_⟩
  have b1 : (i 1 + 1) * sz 0 ≤ sz 1 * sz 0 :=
    mul_le_mul_of_nonneg_right (by omega) (h0.1.trans h0.2.le)
  have b2 : (i 2 + 1) * (sz 0 * sz 1) ≤ sz 2 * (sz 0 * sz 1) :=
    mul_le_mul_of_nonneg_right (by omega) a2
  nlinarith

lemma linear_inj {sz i j : Z3} (hi : InBox sz i) (hj : InBox sz j)
    (h : linear sz i = linear sz j) : i = j := by
  rw [linear_eq, linear_eq] at h
  have h0 := hi 0; have h1 := hi 1; have h2 := hi 2
  have g0 := hj 0; have g1 := hj 1; have g2 := hj 2
  have e : ∀ t : Z3, t 0 + t 1 * sz 0 + t 2 * (sz 0 * sz 1) = t 0 + sz 0 * (t 1 + sz 1 * t 2) := by
    intro t; ring
  rw [e, e] at h
  have m0 := congrArg (· % sz 0) h
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0.1 h0.2,
    Int.emod_eq_of_lt g0.1 g0.2] at m0
  rw [m0] at h
  have h' := mul_left_cancel₀ (by omega : sz 0 ≠ 0) (add_left_cancel h)
  have m1 := congrArg (· % sz 1) h'
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h1.1 h1.2,
    Int.emod_eq_of_lt g1.1 g1.2] at m1
  rw [m1] at h'
  have m2 := mul_left_cancel₀ (by omega : sz 1 ≠ 0) (add_left_cancel h')
  funext k
  fin_cases k
  · exact m0
  · exact m1
  · exact m2

/-- The entries of the cell with linear index `li`. -/
def entriesAt {E : Type} (em : List (ℤ × E)) (li : ℤ) : List E :=
  (em.filter fun x => x.1 = li).map (·.2)

/-- After pushing `em`, in order, the grid holds exactly those entries. -/
def Grid.Holds {E : Type} (g : Grid I E) (em : List (ℤ × E)) : Prop :=
  (g.cells.size : ℤ) = g.size 0 * g.size 1 * g.size 2 ∧
  ∀ li : ℤ, 0 ≤ li → li < g.cells.size →
    ∃ c, g.cells[li.toNat]? = some c ∧ c.Good (entriesAt em li)

lemma Grid.Holds.read {E : Type} {g : Grid I E} {em : List (ℤ × E)} (h : g.Holds em) {li : ℤ}
    (h0 : 0 ≤ li) (h1 : li < g.cells.size) :
    ∃ c, g.read li = .ok c ∧ c.Good (entriesAt em li) := by
  obtain ⟨c, hc, hg⟩ := h.2 li h0 h1
  exact ⟨c, by simp [Grid.read, not_lt.mpr h0, hc], hg⟩

theorem Grid.Holds.pushAt {E : Type} {g : Grid I E} {em : List (ℤ × E)} (h : g.Holds em) {li : ℤ}
    (h0 : 0 ≤ li) (h1 : li < g.cells.size) (e : E) :
    ∃ g', g.pushAt li e = .ok g' ∧ g'.size = g.size ∧ g'.h2 = g.h2 ∧
      g'.cells.size = g.cells.size ∧ g'.Holds (em ++ [(li, e)]) := by
  obtain ⟨c, hc, hg⟩ := h.read h0 h1
  obtain ⟨c', hc', hg'⟩ := Cell.push_good hg e
  refine ⟨{ g with cells := g.cells.set! li.toNat c' }, ?_, rfl, rfl, by simp, by simpa using h.1, ?_⟩
  · simp only [Grid.pushAt, hc, bind, Except.bind, hc']; rfl
  · intro lj hj0 hj1
    simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds] at hj1 ⊢
    by_cases hij : lj = li
    · subst hij
      refine ⟨c', ?_, ?_⟩
      · rw [Array.getElem?_setIfInBounds_self_of_lt (by omega)]
      · simpa [entriesAt] using hg'
    · obtain ⟨d, hd, hdg⟩ := h.2 lj hj0 hj1
      refine ⟨d, ?_, ?_⟩
      · rw [Array.getElem?_setIfInBounds_ne (by omega)]; exact hd
      · simpa [entriesAt, List.filter_append, Ne.symm hij] using hdg

lemma Grid.Holds.clear {E : Type} {g : Grid I E} {em : List (ℤ × E)} (h : g.Holds em) :
    g.clear.Holds [] := by
  refine ⟨by simpa [Grid.clear] using h.1, ?_⟩
  intro li h0 h1
  simp only [Grid.clear, Array.size_map] at h1
  obtain ⟨c, hc, -⟩ := h.2 li h0 h1
  exact ⟨⟨c.list, 0⟩, by simp [Grid.clear, hc], by simp [Cell.Good, entriesAt]⟩

/-! ### Loops -/

/-- Call `f` for each element until it returns `false`. The result has the
accumulator, and `true` if it never did. -/
def runCalls {S E α : Type} (f : E → S → α → α × Bool) : List (E × S) → α → α × Bool
  | [], a => (a, true)
  | (e, s) :: l, a =>
    match f e s a with
    | (a', true) => runCalls f l a'
    | (a', false) => (a', false)

lemma runCalls_append {S E α : Type} (f : E → S → α → α × Bool) (l l' : List (E × S)) (a : α) :
    runCalls f (l ++ l') a =
      match runCalls f l a with
      | (a', true) => runCalls f l' a'
      | (a', false) => (a', false) := by
  induction l generalizing a with
  | nil => simp [runCalls]
  | cons x l ih =>
    obtain ⟨e, s⟩ := x
    simp only [List.cons_append, runCalls]
    rcases f e s a with ⟨a', _ | _⟩
    · rfl
    · exact ih a'

/-- A loop whose body makes the calls `t x` makes the calls of all the bodies. -/
lemma loop_calls {S E α β : Type} (f : E → S → α → α × Bool) (body : β → α → Exec (α × Bool))
    (t : β → List (E × S)) (xs : List β)
    (h : ∀ x ∈ xs, ∀ a, body x a = .ok (runCalls f (t x) a)) (a : α) :
    loop body xs a = .ok (runCalls f (xs.flatMap t) a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, runCalls_append, loop, h x (by simp)]
    rcases runCalls f (t x) a with ⟨a', _ | _⟩
    · rfl
    · exact ih (fun y hy => h y (by simp [hy])) a'

lemma mem_range {lo hi x : ℤ} : x ∈ range lo hi ↔ lo ≤ x ∧ x ≤ hi := by
  simp only [range, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩; omega
  · rintro ⟨h1, h2⟩; exact ⟨(x - lo).toNat, by omega, by omega⟩

lemma nodup_range (lo hi : ℤ) : (range lo hi).Nodup :=
  List.nodup_range.map fun a b h => by simpa using h

/-! ### Calls of a query -/

variable (I) in
/-- The ball-to-cube distance test for the cell `i`. -/
def cubeTest (sz : Z3) (p : Vec3 I) (r2 : I.Word) (i : Z3) : Bool :=
  le I (add I (add I (square I (faceGap I (sz 2) (i 2) (p 2)))
    (square I (faceGap I (sz 1) (i 1) (p 1)))) (square I (faceGap I (sz 0) (i 0) (p 0)))) r2

variable (I) in
/-- The first and last cells a query looks at. -/
def queryBounds (sz : Z3) (h2 : I.Word) (pos : Vec3 I) (cutoff : I.Word) : Exec (Z3 × Z3) := do
  let posNorm := clampGrid I sz fun k => mul I (pos k) h2
  let r := mul I cutoff h2
  let lo ← round2grid I (fun k => jmax I (sub I (posNorm k) r) (gridLo I (sz k))) sz
  let hi ← round2grid I (fun k => jmin I (add I (posNorm k) r) (gridHi I (sz k))) sz
  return (lo, hi)

variable (I) in
/-- The cells between `lo` and `hi` that pass the cube test, in loop order. -/
def visited (sz : Z3) (h2 : I.Word) (pos : Vec3 I) (cutoff : I.Word) (b : Z3 × Z3) : List Z3 :=
  (range (b.1 2) (b.2 2)).flatMap fun iz => (range (b.1 1) (b.2 1)).flatMap fun iy =>
    (range (b.1 0) (b.2 0)).flatMap fun ix =>
      if cubeTest I sz (clampGrid I sz fun k => mul I (pos k) h2) (square I (mul I cutoff h2))
        ![ix, iy, iz] then [![ix, iy, iz]] else []

/-- The calls for the entries of the cell `i`. -/
def cellCalls {S E : Type} (hit : Z3 → E → Option S) (es : List E) (i : Z3) : List (E × S) :=
  es.flatMap fun e => (hit i e).toList.map fun s => (e, s)

lemma mem_visited {sz : Z3} {h2 : I.Word} {pos : Vec3 I} {cutoff : I.Word} {b : Z3 × Z3} {i : Z3} :
    i ∈ visited I sz h2 pos cutoff b ↔ (∀ k, b.1 k ≤ i k ∧ i k ≤ b.2 k) ∧
      cubeTest I sz (clampGrid I sz fun k => mul I (pos k) h2) (square I (mul I cutoff h2)) i = true := by
  simp only [visited, List.mem_flatMap, mem_range]
  constructor
  · rintro ⟨z, hz, y, hy, x, hx, h⟩
    split_ifs at h with hc
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨fun k => by fin_cases k <;> assumption, hc⟩
    · simp at h
  · rintro ⟨h1, h2⟩
    have he : ![i 0, i 1, i 2] = i := by funext k; fin_cases k <;> rfl
    exact ⟨i 2, h1 2, i 1, h1 1, i 0, h1 0, by rw [he, if_pos h2]; simp⟩

lemma nodup_visited (sz : Z3) (h2 : I.Word) (pos : Vec3 I) (cutoff : I.Word) (b : Z3 × Z3) :
    (visited I sz h2 pos cutoff b).Nodup := by
  have hs : ∀ x : Z3, ∀ (c : Bool), ∀ i ∈ (if c then [x] else []), i = x := by
    intro x c i hi; cases c <;> simp_all
  unfold visited
  rw [List.nodup_flatMap]
  refine ⟨fun z _ => ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun y _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun x _ => by split_ifs <;> simp, ?_⟩
      refine (nodup_range _ _).imp fun {a b} hab => ?_
      intro i hi hj
      have := (hs _ _ _ hi).symm.trans (hs _ _ _ hj)
      exact hab (congrFun this 0)
    · refine (nodup_range _ _).imp fun {a b} hab => ?_
      intro i hi hj
      simp only [List.mem_flatMap] at hi hj
      obtain ⟨_, _, hi⟩ := hi; obtain ⟨_, _, hj⟩ := hj
      have := (hs _ _ _ hi).symm.trans (hs _ _ _ hj)
      exact hab (congrFun this 1)
  · refine (nodup_range _ _).imp fun {a b} hab => ?_
    intro i hi hj
    simp only [List.mem_flatMap] at hi hj
    obtain ⟨_, _, _, _, hi⟩ := hi; obtain ⟨_, _, _, _, hj⟩ := hj
    have := (hs _ _ _ hi).symm.trans (hs _ _ _ hj)
    exact hab (congrFun this 2)

/-- A query makes the calls for the entries of the visited cells, and nothing else
happens: no access outside of memory and no read of an uninitialized element. -/
theorem query_calls {E α : Type} (hit : Z3 → E → Option (Vec3 I)) (f : E → Vec3 I → α → α × Bool)
    {g : Grid I E} {em : List (ℤ × E)} (hg : g.Holds em) (pos : Vec3 I) (cutoff : I.Word) (out : α)
    (hc : le I cutoff (zero I) = false) (hp : g.positive) {b : Z3 × Z3}
    (hb : queryBounds I g.size g.h2 pos cutoff = .ok b)
    (hbox : ∀ k, 0 ≤ b.1 k ∧ b.2 k < g.size k) :
    query I hit f g pos cutoff out = .ok (runCalls f
      ((visited I g.size g.h2 pos cutoff b).flatMap fun i =>
        cellCalls hit (entriesAt em (linear g.size i)) i) out).1 := by
  unfold queryBounds at hb
  unfold query
  rw [hc, if_neg (by simp), if_neg (by simp [hp])]
  dsimp only at hb ⊢
  cases hlo : round2grid I (fun k => jmax I (sub I ((clampGrid I g.size fun k => mul I (pos k) g.h2) k)
      (mul I cutoff g.h2)) (gridLo I (g.size k))) g.size with
  | error e => rw [hlo] at hb; exact absurd hb (by simp [bind, Except.bind])
  | ok lo =>
  cases hhi : round2grid I (fun k => jmin I (add I ((clampGrid I g.size fun k => mul I (pos k) g.h2) k)
      (mul I cutoff g.h2)) (gridHi I (g.size k))) g.size with
  | error e => rw [hlo, hhi] at hb; exact absurd hb (by simp [bind, Except.bind])
  | ok hi =>
  rw [hlo, hhi] at hb
  have hb' : b = (lo, hi) := by simpa [bind, Except.bind, pure, Except.pure] using hb.symm
  subst hb'
  simp only [bind, Except.bind]
  rw [loop_calls f _ (fun iz => ((range (lo 1) (hi 1)).flatMap fun iy =>
    (range (lo 0) (hi 0)).flatMap fun ix =>
      if cubeTest I g.size (clampGrid I g.size fun k => mul I (pos k) g.h2) (square I (mul I cutoff g.h2))
        ![ix, iy, iz] then [![ix, iy, iz]] else []).flatMap fun i =>
        cellCalls hit (entriesAt em (linear g.size i)) i)]
  · simp only [visited, List.flatMap_assoc]; rfl
  intro iz hz a
  rw [List.flatMap_assoc]
  apply loop_calls
  intro iy hy a
  rw [List.flatMap_assoc]
  apply loop_calls
  intro ix hx a
  rw [mem_range] at hx hy hz
  have hin : InBox g.size ![ix, iy, iz] := by
    intro k
    have h0 := hbox 0; have h1 := hbox 1; have h2 := hbox 2
    dsimp only at h0 h1 h2
    fin_cases k
    · show 0 ≤ ix ∧ ix < g.size 0; omega
    · show 0 ≤ iy ∧ iy < g.size 1; omega
    · show 0 ≤ iz ∧ iz < g.size 2; omega
  have hli : ix + iy * strides g.size 1 + iz * strides g.size 2 = linear g.size ![ix, iy, iz] := by
    simp [linear, strides]; ring
  have hbd := linear_bounds hin
  obtain ⟨c, hrd, hgood⟩ := hg.read hbd.1 (by rw [hg.1]; exact hbd.2)
  rw [hli, hrd]
  by_cases ht : cubeTest I g.size (clampGrid I g.size fun k => mul I (pos k) g.h2)
      (square I (mul I cutoff g.h2)) ![ix, iy, iz] = true
  · rw [if_pos ht, if_pos (by simpa [cubeTest] using ht)]
    dsimp only
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    set es := entriesAt em (linear g.size ![ix, iy, iz])
    have hget : (List.range c.len).flatMap (fun j => (es[j]?).toList.flatMap fun e =>
        (hit ![ix, iy, iz] e).toList.map fun s => (e, s)) = cellCalls hit es ![ix, iy, iz] := by
      rw [hgood.1, cellCalls, ← List.flatMap_assoc]
      congr 1
      apply List.ext_getElem?
      intro n
      have : (List.range es.length).flatMap (fun j => (es[j]?).toList) = es := by
        clear hgood
        clear_value es
        induction es with
        | nil => rfl
        | cons x es ih =>
          rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simpa using ih
      rw [this]
    rw [← hget]
    apply loop_calls
    intro j hj a
    rw [List.mem_range, hgood.1] at hj
    rw [hgood.2 j hj, List.getElem?_eq_getElem hj]
    dsimp only
    cases hh : hit ![ix, iy, iz] es[j] with
    | none => simp [runCalls, hh]
    | some s =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, hh,
        List.map_cons, List.map_nil, runCalls]
      rcases f es[j] s a with ⟨a', _ | _⟩ <;> rfl
  · rw [if_neg ht, if_neg (by simpa [cubeTest] using ht)]
    rfl
end
end CellLists
