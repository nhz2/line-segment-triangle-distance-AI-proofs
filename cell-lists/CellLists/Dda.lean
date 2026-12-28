import CellLists.Triangle

/-! The segment traversal in `cell_add!` stays in the grid, terminates and stores
the entries `ddaCells` for all inputs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm

variable {I : Interchange} [I.Valid] {T : Type}

def exitOf (tMax : Vec3 I) (len : I.Word) : I.Word :=
  jmin I (jmin I (jmin I (tMax 0) (tMax 1)) (tMax 2)) len
def axisOf (tMax : Vec3 I) : Fin 3 :=
  if le I (tMax 0) (tMax 1) && le I (tMax 0) (tMax 2) then 0
  else if le I (tMax 1) (tMax 2) then 1 else 2
/-- The next cell. -/
def stepX (r : Ray I) (X : Z3) (tMax : Vec3 I) : Z3 :=
  Function.update X (axisOf tMax) (X (axisOf tMax) + r.step (axisOf tMax))
/-- The next `tMax`. -/
def stepM (r : Ray I) (X : Z3) (tMax : Vec3 I) : Vec3 I :=
  Function.update tMax (axisOf tMax)
    (if r.wall (axisOf tMax) (stepX r X tMax (axisOf tMax)) then inf I
      else r.cross I (axisOf tMax) (stepX r X tMax (axisOf tMax)))

/-- The entries that the traversal stores. -/
def ddaCells (r : Ray I) (id : T) (p0 : Vec3 I) : ℕ → Z3 → Vec3 I → I.Word → List (Z3 × SegEntry I T)
  | 0, _, _, _ => []
  | fuel + 1, X, tMax, tPrev =>
    (X, SegEntry.mk' I id (!lt I (exitOf tMax r.len) r.len) p0 r.dHat tPrev (exitOf tMax r.len)) ::
      if (!lt I (exitOf tMax r.len) r.len) then []
      else ddaCells r id p0 fuel (stepX r X tMax) (stepM r X tMax) (exitOf tMax r.len)

/-- If the loop goes on, then the chosen axis has the least `tMax`, and it is less
than the length of the segment. -/
lemma exit_axis {tMax : Vec3 I} {len : I.Word} (h : lt I (exitOf tMax len) len = true) :
    ∃ (m : Fin 3 → EReal) (l : EReal), (∀ k, Val I (tMax k) (m k)) ∧ Val I len l ∧
      Val I (exitOf tMax len) (m (axisOf tMax)) ∧ m (axisOf tMax) < l ∧ ∀ k, m (axisOf tMax) ≤ m k := by
  have hn1 : isNaN I (exitOf tMax len) = false := by
    by_contra hn
    rw [lt_nan (Or.inl (Bool.eq_true_of_not_eq_false hn))] at h; exact absurd h (by simp)
  have key : ∀ a b : I.Word, isNaN I (jmin I a b) = false → isNaN I a = false ∧ isNaN I b = false := by
    intro a b hab
    constructor
    · by_contra hn
      rw [jmin_nan (Or.inl (Bool.eq_true_of_not_eq_false hn))] at hab; exact absurd hab (by simp)
    · by_contra hn
      rw [jmin_nan (Or.inr (Bool.eq_true_of_not_eq_false hn))] at hab; exact absurd hab (by simp)
  obtain ⟨h1, hl⟩ := key _ _ hn1
  obtain ⟨h2, h3⟩ := key _ _ h1
  obtain ⟨h4, h5⟩ := key _ _ h2
  obtain ⟨m0, v0⟩ := val_of_not_nan h4
  obtain ⟨m1, v1⟩ := val_of_not_nan h5
  obtain ⟨m2, v2⟩ := val_of_not_nan h3
  obtain ⟨l, vl⟩ := val_of_not_nan hl
  have ve := jmin_val (jmin_val (jmin_val v0 v1) v2) vl
  have hlt := (lt_val ve vl).mp h
  have hmin : min (min (min m0 m1) m2) l = min (min m0 m1) m2 := by
    rcases min_cases (min (min m0 m1) m2) l with ⟨e, -⟩ | ⟨e, -⟩
    · exact e
    · rw [e] at hlt; exact absurd hlt (lt_irrefl _)
  rw [hmin] at ve hlt
  have hv : ∀ k, Val I (tMax k) (![m0, m1, m2] k) := by
    intro k; fin_cases k
    · exact v0
    · exact v1
    · exact v2
  have hax : ![m0, m1, m2] (axisOf tMax) = min (min m0 m1) m2 := by
    unfold axisOf
    by_cases c0 : m0 ≤ m1 ∧ m0 ≤ m2
    · rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨(le_val v0 v1).mpr c0.1, (le_val v0 v2).mpr c0.2⟩)]
      show m0 = _
      rw [min_eq_left c0.1, min_eq_left c0.2]
    · rw [if_neg (by rw [Bool.and_eq_true, le_val v0 v1, le_val v0 v2]; exact c0)]
      by_cases c1 : m1 ≤ m2
      · rw [if_pos ((le_val v1 v2).mpr c1)]
        show m1 = _
        have : m1 ≤ m0 := by
          by_contra hc; push Not at hc; exact c0 ⟨hc.le, hc.le.trans c1⟩
        rw [min_eq_right this, min_eq_left c1]
      · rw [if_neg (by rw [le_val v1 v2]; exact c1)]
        show m2 = _
        push Not at c1
        have : m2 ≤ m0 := by
          by_contra hc; push Not at hc; exact c0 ⟨(hc.trans c1).le, hc.le⟩
        rw [min_eq_right (le_min this c1.le)]
  refine ⟨![m0, m1, m2], l, hv, vl, by rw [hax]; exact ve, by rw [hax]; exact hlt, fun k => ?_⟩
  rw [hax]
  fin_cases k
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

/-- The number of cells to the walls of the grid. -/
def toWall (r : Ray I) (X : Z3) (k : Fin 3) : ℤ := if r.back k then X k else r.sz k - 1 - X k

lemma wall_iff (r : Ray I) (k : Fin 3) (X : Z3) : r.wall k (X k) = true ↔ toWall r X k = 0 := by
  unfold Ray.wall toWall
  cases r.back k
  · simp; omega
  · simp

lemma stepX_axis (r : Ray I) (X : Z3) (tMax : Vec3 I) :
    stepX r X tMax (axisOf tMax) = X (axisOf tMax) + r.step (axisOf tMax) := by simp [stepX]
lemma stepX_ne (r : Ray I) (X : Z3) (tMax : Vec3 I) {k : Fin 3} (h : k ≠ axisOf tMax) :
    stepX r X tMax k = X k := by simp [stepX, h]
lemma stepM_ne (r : Ray I) (X : Z3) (tMax : Vec3 I) {k : Fin 3} (h : k ≠ axisOf tMax) :
    stepM r X tMax k = tMax k := by simp [stepM, h]
lemma stepM_axis (r : Ray I) (X : Z3) (tMax : Vec3 I) : stepM r X tMax (axisOf tMax) =
    if r.wall (axisOf tMax) (stepX r X tMax (axisOf tMax)) then inf I
      else r.cross I (axisOf tMax) (stepX r X tMax (axisOf tMax)) := by simp [stepM]

/-- A step away from the wall stays in the grid. -/
lemma stepX_box {r : Ray I} {X : Z3} {tMax : Vec3 I} (h : InBox r.sz X)
    (hw : r.wall (axisOf tMax) (X (axisOf tMax)) = false) : InBox r.sz (stepX r X tMax) := by
  intro k
  by_cases hk : k = axisOf tMax
  · subst hk
    rw [stepX_axis]
    have h1 := h (axisOf tMax)
    have h2 : toWall r X (axisOf tMax) ≠ 0 := fun h0 => by
      rw [(wall_iff r _ X).mpr h0] at hw; exact absurd hw (by simp)
    unfold toWall at h2
    unfold Ray.step
    by_cases hb : r.back (axisOf tMax) = true
    · rw [if_pos hb] at h2 ⊢; omega
    · rw [if_neg hb] at h2 ⊢; omega
  · rw [stepX_ne r X tMax hk]; exact h k

lemma toWall_nonneg {r : Ray I} {X : Z3} (h : InBox r.sz X) (k : Fin 3) : 0 ≤ toWall r X k := by
  have := h k; unfold toWall; split_ifs <;> omega

lemma toWall_le {r : Ray I} {X : Z3} (h : InBox r.sz X) (k : Fin 3) : toWall r X k ≤ r.sz k := by
  have := h k; unfold toWall; split_ifs <;> omega

lemma toWall_step (r : Ray I) (X : Z3) (tMax : Vec3 I) :
    toWall r (stepX r X tMax) 0 + toWall r (stepX r X tMax) 1 + toWall r (stepX r X tMax) 2 =
      toWall r X 0 + toWall r X 1 + toWall r X 2 - 1 := by
  have hs : toWall r (stepX r X tMax) (axisOf tMax) = toWall r X (axisOf tMax) - 1 := by
    unfold toWall; rw [stepX_axis]; unfold Ray.step
    by_cases hb : r.back (axisOf tMax) = true
    · rw [if_pos hb, if_pos hb, if_pos hb]; omega
    · rw [if_neg hb, if_neg hb, if_neg hb]; omega
  have hn : ∀ k, k ≠ axisOf tMax → toWall r (stepX r X tMax) k = toWall r X k := fun k hk => by
    unfold toWall; rw [stepX_ne r X tMax hk]
  generalize axisOf tMax = a at hs hn
  fin_cases a
  · have h1 := hn 1 (by decide); have h2 := hn 2 (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hs h1 h2; omega
  · have h1 := hn 0 (by decide); have h2 := hn 2 (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hs h1 h2; omega
  · have h1 := hn 0 (by decide); have h2 := hn 1 (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hs h1 h2; omega

lemma linear_step (r : Ray I) (X : Z3) (tMax : Vec3 I) : linear r.sz (stepX r X tMax) =
    linear r.sz X + r.step (axisOf tMax) * strides r.sz (axisOf tMax) := by
  have hs := stepX_axis r X tMax
  have hn : ∀ k, k ≠ axisOf tMax → stepX r X tMax k = X k := fun k hk => stepX_ne r X tMax hk
  generalize axisOf tMax = a at hs hn ⊢
  unfold linear
  fin_cases a
  · have h1 := hn 1 (by decide); have h2 := hn 2 (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hs h1 h2 ⊢; rw [hs, h1, h2]; ring
  · have h1 := hn 0 (by decide); have h2 := hn 2 (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hs h1 h2 ⊢; rw [hs, h1, h2]; ring
  · have h1 := hn 0 (by decide); have h2 := hn 1 (by decide)
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hs h1 h2 ⊢; rw [hs, h1, h2]; ring

/-- `tMax` is `Inf` at the walls. -/
def WallInf (r : Ray I) (X : Z3) (tMax : Vec3 I) : Prop := ∀ k, r.wall k (X k) = true → Val I (tMax k) ⊤

lemma WallInf.not_wall {r : Ray I} {X : Z3} {tMax : Vec3 I} (h : WallInf r X tMax)
    (hl : lt I (exitOf tMax r.len) r.len = true) : r.wall (axisOf tMax) (X (axisOf tMax)) = false := by
  obtain ⟨m, l, hm, -, -, hlt, -⟩ := exit_axis hl
  by_contra hw
  have := (hm _).unique (h _ (Bool.eq_true_of_not_eq_false hw))
  rw [this] at hlt
  exact absurd hlt not_top_lt

lemma WallInf.step {r : Ray I} {X : Z3} {tMax : Vec3 I} (h : WallInf r X tMax) :
    WallInf r (stepX r X tMax) (stepM r X tMax) := by
  intro k hk
  by_cases hka : k = axisOf tMax
  · subst hka; rw [stepM_axis, if_pos hk]; exact inf_val
  · rw [stepX_ne r X tMax hka] at hk
    rw [stepM_ne r X tMax hka]; exact h k hk

/-- The traversal doesn't fail, whatever the numbers are. -/
theorem dda_ok (r : Ray I) (id : T) (p0 : Vec3 I) {h2 : I.Word} : ∀ (fuel : ℕ) (X : Z3) (tMax : Vec3 I)
    (tPrev : I.Word) (g : Grid I (SegEntry I T)) (em : List (ℤ × SegEntry I T)),
    g.Holds em → g.size = r.sz → g.h2 = h2 → InBox r.sz X → WallInf r X tMax →
    toWall r X 0 + toWall r X 1 + toWall r X 2 < fuel →
    ∃ g', dda I r id p0 fuel X (linear r.sz X) tMax tPrev g = .ok g' ∧ g'.size = r.sz ∧ g'.h2 = h2 ∧
      (∀ s ∈ ddaCells r id p0 fuel X tMax tPrev, InBox r.sz s.1) ∧
      g'.Holds (em ++ (ddaCells r id p0 fuel X tMax tPrev).map fun s => (linear r.sz s.1, s.2)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro X tMax _ _ _ _ _ _ hX _ hf
    have := toWall_nonneg hX 0; have := toWall_nonneg hX 1; have := toWall_nonneg hX 2
    simp only [Nat.cast_zero] at hf; omega
  | succ fuel ih =>
    intro X tMax tPrev g em hg h1 h2' hX hw hf
    have hb := linear_bounds hX
    obtain ⟨g1, a1, b1, c1, -, d1⟩ := hg.pushAt hb.1 (by rw [hg.1, h1]; exact hb.2)
      (SegEntry.mk' I id (!lt I (exitOf tMax r.len) r.len) p0 r.dHat tPrev (exitOf tMax r.len))
    have hunf : dda I r id p0 (fuel + 1) X (linear r.sz X) tMax tPrev g =
        if (!lt I (exitOf tMax r.len) r.len) = true then .ok g1 else
          dda I r id p0 fuel (stepX r X tMax) (linear r.sz X + r.step (axisOf tMax) * strides r.sz (axisOf tMax))
            (stepM r X tMax) (exitOf tMax r.len) g1 := by
      unfold exitOf at a1
      rw [dda]
      dsimp only
      rw [a1]
      simp only [bind, Except.bind]
      by_cases hl : (!lt I (exitOf tMax r.len) r.len) = true
      · rw [if_pos hl]; unfold exitOf at hl; rw [if_pos hl]; rfl
      · rw [if_neg hl]; unfold exitOf at hl; rw [if_neg hl]; rfl
    rw [hunf]
    unfold ddaCells
    by_cases hl : (!lt I (exitOf tMax r.len) r.len) = true
    · rw [if_pos hl, if_pos hl]
      exact ⟨g1, rfl, b1.trans h1, c1.trans h2', by simpa using hX, by simpa using d1⟩
    · rw [if_neg hl, if_neg hl]
      have hl' : lt I (exitOf tMax r.len) r.len = true := by simpa using hl
      rw [← linear_step]
      obtain ⟨g', a, b, c, d, e⟩ := ih (stepX r X tMax) (stepM r X tMax) (exitOf tMax r.len) g1 _ d1
        (b1.trans h1) (c1.trans h2') (stepX_box hX (hw.not_wall hl')) hw.step
        (by rw [toWall_step]; push_cast at hf; omega)
      refine ⟨g', a, b, c, ?_, by simpa using e⟩
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hX
      · exact d s hs

lemma wallInf_start (r : Ray I) (i : Z3) : WallInf r i (r.tMax I i) := by
  intro k hk; unfold Ray.tMax; rw [hk]; exact inf_val

section
variable {fmt : DistanceAccuracy.Format}

/-- The entries of a line segment. -/
def SegEmits (sz : Z3) (h2 : fmt.interchange.Word) (x : Segment fmt.interchange) (id : T)
    (src : List (Z3 × SegEntry fmt.interchange T)) : Prop :=
  isFinite fmt.interchange (Ray.of fmt.interchange sz h2 (x 0) (x 1)).len = true ∧
  ∃ i, round2grid fmt.interchange (clampGrid fmt.interchange sz
      (Ray.of fmt.interchange sz h2 (x 0) (x 1)).q0) sz = .ok i ∧
    src = ddaCells (Ray.of fmt.interchange sz h2 (x 0) (x 1)) id (x 0)
      ((sz 0 + sz 1 + sz 2).toNat + 1) i ((Ray.of fmt.interchange sz h2 (x 0) (x 1)).tMax fmt.interchange i)
      (zero fmt.interchange)

lemma segAdd_cells {g : Grid fmt.interchange (SegEntry fmt.interchange T)}
    {em : List (ℤ × SegEntry fmt.interchange T)} (hg : g.Holds em) (hs : SizeOK fmt g.size)
    {x : Segment fmt.interchange} (id : T) {i : Z3}
    (hf : isFinite fmt.interchange (Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)).len = true)
    (hi : round2grid fmt.interchange (clampGrid fmt.interchange g.size
      (Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)).q0) g.size = .ok i) :
    ∃ g' src, segAdd fmt.interchange g (x 0) (x 1) id = .ok g' ∧ g'.size = g.size ∧ g'.h2 = g.h2 ∧
      (∀ s ∈ src, InBox g.size s.1) ∧ g'.Holds (em ++ src.map fun s => (linear g.size s.1, s.2)) ∧
      SegEmits g.size g.h2 x id src := by
  have hbox := clampCell_box hs hi
  obtain ⟨g', a, b, c, d, e⟩ := dda_ok (Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)) id (x 0) (h2 := g.h2)
    ((g.size 0 + g.size 1 + g.size 2).toNat + 1) i
    ((Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)).tMax fmt.interchange i) (zero fmt.interchange) g em hg rfl rfl
    hbox (wallInf_start _ i) (by
      have h0 := hbox 0; have h1 := hbox 1; have h2 := hbox 2
      have hw : ∀ k, toWall (Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)) i k ≤ g.size k := by
        exact fun k => toWall_le (r := Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)) hbox k
      have := hw 0; have := hw 1; have := hw 2
      push_cast; omega)
  refine ⟨g', _, ?_, b, c, d, e, hf, i, hi, rfl⟩
  unfold segAdd
  dsimp only
  rw [if_neg (not_not.mpr (positive_of hs)), hf, if_neg (by simp), hi]
  exact a

theorem segAdd_spec {sz : Z3} (hs : SizeOK fmt sz) (h2 : fmt.interchange.Word) :
    AddSpec (T := T) (S := Segment fmt.interchange) sz h2 (fun g x id => segAdd fmt.interchange g (x 0) (x 1) id)
      (SegEmits sz h2) := by
  intro g em x id hg hsz hh
  subst hsz hh
  by_cases hf : isFinite fmt.interchange (Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)).len = true
  · cases hi : round2grid fmt.interchange (clampGrid fmt.interchange g.size
        (Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)).q0) g.size with
    | error e =>
      right; right
      have := round2grid_error hi
      subst this
      show segAdd fmt.interchange g (x 0) (x 1) id = _
      unfold segAdd
      dsimp only
      rw [if_neg (not_not.mpr (positive_of hs)), hf, if_neg (by simp), hi]; rfl
    | ok i => left; exact segAdd_cells hg hs id hf hi
  · right; left
    show segAdd fmt.interchange g (x 0) (x 1) id = _
    unfold segAdd
    dsimp only
    rw [if_neg (not_not.mpr (positive_of hs)), if_pos (by simpa using hf)]
end
end CellLists
