import CellLists.Consts
import CellLists.Store

/-! The cell of a coordinate, and memory safety of queries for all inputs. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm

variable {fmt : DistanceAccuracy.Format}

/-- The sizes the contract allows. -/
def SizeOK (fmt : DistanceAccuracy.Format) (sz : Z3) : Prop := ∀ k, 1 ≤ sz k ∧ sz k ≤ maxint fmt

/-- The lower face of the cell `i`, in units of half of the grid spacing. -/
def face (sz i : ℤ) : ℤ := 2 * i - sz

/-- The cell of a coordinate inside the grid, in units of half of the grid spacing. -/
noncomputable def cellOf (sz : ℤ) (y : ℝ) : ℤ := (⌊y⌋ + sz) >>> (1 : ℕ)

lemma shift_one (a : ℤ) : a >>> (1 : ℕ) = a / 2 := by
  rw [Int.shiftRight_eq_div_pow]; norm_num

lemma le_cellOf {sz i : ℤ} {y : ℝ} : i ≤ cellOf sz y ↔ ((face sz i : ℤ) : ℝ) ≤ y := by
  rw [cellOf, shift_one, face, ← Int.le_floor]; omega

lemma cellOf_lt {sz i : ℤ} {y : ℝ} : cellOf sz y < i ↔ y < ((face sz i : ℤ) : ℝ) := by
  rw [cellOf, shift_one, face, ← Int.floor_lt]; omega

lemma cellOf_mono {sz : ℤ} {x y : ℝ} (h : x ≤ y) : cellOf sz x ≤ cellOf sz y :=
  le_cellOf.mpr ((le_cellOf.mp le_rfl).trans h)

lemma face_cellOf_le (sz : ℤ) (y : ℝ) : ((face sz (cellOf sz y) : ℤ) : ℝ) ≤ y := le_cellOf.mp le_rfl
lemma lt_face_cellOf (sz : ℤ) (y : ℝ) : y < ((face sz (cellOf sz y) : ℤ) : ℝ) + 2 := by
  have := cellOf_lt.mp (Int.lt_add_one_iff.mpr (le_refl (cellOf sz y)))
  have e : face sz (cellOf sz y + 1) = face sz (cellOf sz y) + 2 := by unfold face; ring
  rw [e] at this; push_cast at this; exact this

lemma cellOf_nonneg {sz : ℤ} {y : ℝ} (h : -(sz : ℝ) ≤ y) : 0 ≤ cellOf sz y := by
  rw [le_cellOf]; unfold face; push_cast; linarith
lemma cellOf_lt_size {sz : ℤ} {y : ℝ} (h : y < sz) : cellOf sz y < sz := by
  rw [cellOf_lt]; unfold face; push_cast; linarith

lemma gridLo_val {n : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) :
    Val fmt.interchange (gridLo fmt.interchange n) ((-(n : ℝ) : ℝ) : EReal) :=
  neg_val (int_val fmt (abs_le.mpr ⟨by omega, h⟩))

/-- `prevfloat(F(n))` as a real number. -/
noncomputable def hiR (fmt : DistanceAccuracy.Format) (n : ℤ) : ℝ :=
  if h : 1 ≤ n ∧ n ≤ maxint fmt then (prevfloat_val fmt h.1 h.2).choose else 0

lemma hiR_spec {n : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) :
    Val fmt.interchange (gridHi fmt.interchange n) (hiR fmt n : EReal) ∧
      hiR fmt n < n ∧ (n : ℝ) - 1 ≤ hiR fmt n ∧
      ∀ z : ℝ, fmt.interchange.format.Representable z → z < n → z ≤ hiR fmt n := by
  rw [hiR, dif_pos ⟨h1, h⟩]
  exact (prevfloat_val fmt h1 h).choose_spec

lemma lo_le_hi {n : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) : -(n : ℝ) ≤ hiR fmt n := by
  have := (hiR_spec h1 h).2.2.1
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  linarith

/-- Clamp a real number into the grid. -/
noncomputable def clampR (fmt : DistanceAccuracy.Format) (n : ℤ) (x : ℝ) : ℝ :=
  max (-(n : ℝ)) (min x (hiR fmt n))

lemma clampR_bounds {n : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) (x : ℝ) :
    -(n : ℝ) ≤ clampR fmt n x ∧ clampR fmt n x ≤ hiR fmt n ∧ clampR fmt n x < n := by
  have hu : clampR fmt n x ≤ hiR fmt n := max_le (lo_le_hi h1 h) (min_le_right _ _)
  exact ⟨le_max_left _ _, hu, hu.trans_lt (hiR_spec h1 h).2.1⟩

lemma clampR_mono {n : ℤ} {x y : ℝ} (h : x ≤ y) : clampR fmt n x ≤ clampR fmt n y :=
  max_le_max le_rfl (min_le_min h le_rfl)

lemma clampGrid_val {sz : Z3} (hs : SizeOK fmt sz) {x : Vec3 fmt.interchange} {k : Fin 3} {y : ℝ}
    (h : Val fmt.interchange (x k) (y : EReal)) :
    Val fmt.interchange (clampGrid fmt.interchange sz x k) (clampR fmt (sz k) y : EReal) := by
  have h1 := gridLo_val (hs k).1 (hs k).2
  have h2 := (hiR_spec (hs k).1 (hs k).2).1
  have := clamp_val h h1 h2 (EReal.coe_le_coe_iff.mpr (lo_le_hi (hs k).1 (hs k).2))
  rw [clampGrid, clampR]
  exact_mod_cast this

lemma clampGrid_top {sz : Z3} (hs : SizeOK fmt sz) {x : Vec3 fmt.interchange} {k : Fin 3}
    {v : EReal} (h : Val fmt.interchange (x k) v) :
    ∃ y : ℝ, Val fmt.interchange (clampGrid fmt.interchange sz x k) (y : EReal) ∧
      -(sz k : ℝ) ≤ y ∧ y < sz k := by
  have h1 := gridLo_val (hs k).1 (hs k).2
  have h2 := hiR_spec (hs k).1 (hs k).2
  have hlh := EReal.coe_le_coe_iff.mpr (lo_le_hi (hs k).1 (hs k).2)
  have hv := clamp_val h h1 h2.1 hlh
  generalize hw : max ((-(sz k : ℝ) : ℝ) : EReal) (min v (hiR fmt (sz k))) = w at hv
  have hw1 : ((-(sz k : ℝ) : ℝ) : EReal) ≤ w := hw ▸ le_max_left _ _
  have hw2 : w ≤ (hiR fmt (sz k) : EReal) := hw ▸ max_le hlh (min_le_right _ _)
  have hne : w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw2
  have hnb : w ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hw1
  lift w to ℝ using ⟨hne, hnb⟩
  exact ⟨w, hv, EReal.coe_le_coe_iff.mp hw1, (EReal.coe_le_coe_iff.mp hw2).trans_lt h2.2.1⟩

lemma size_le62 {sz : Z3} (hs : SizeOK fmt sz) (k : Fin 3) : ((sz k : ℤ) : ℝ) ≤ 2 ^ 62 := by
  have := (hs k).2.trans (maxint_le62 fmt)
  have h : ((sz k : ℤ) : ℝ) ≤ ((2 ^ 53 : ℤ) : ℝ) := by exact_mod_cast this
  push_cast at h; linarith [show (2:ℝ) ^ 53 ≤ 2 ^ 62 by norm_num]

lemma round2grid_ok {sz : Z3} (hs : SizeOK fmt sz) {x : Vec3 fmt.interchange} {y : Fin 3 → ℝ}
    (h : ∀ k, Val fmt.interchange (x k) (y k : EReal)) (hb : ∀ k, -(sz k : ℝ) ≤ y k ∧ y k ≤ sz k) :
    round2grid fmt.interchange x sz = .ok fun k => cellOf (sz k) (y k) := by
  have hf : ∀ k, floorInt fmt.interchange (x k) = some ⌊y k⌋ := fun k =>
    floorInt_val (h k) (abs_le.mpr ⟨by linarith [(hb k).1, size_le62 hs k], by linarith [(hb k).2, size_le62 hs k]⟩)
  simp only [round2grid, hf]
  congr 1
  funext k; fin_cases k <;> rfl

lemma round2grid_some {I : Interchange} [I.Valid] {sz i : Z3} {x : Vec3 I}
    (h : round2grid I x sz = .ok i) :
    ∀ k, ∃ y : ℝ, Val I (x k) (y : EReal) ∧ i k = cellOf (sz k) y := by
  unfold round2grid at h
  split at h
  · next a b c ha hb hc =>
    obtain ⟨ya, h1, rfl⟩ := floorInt_some ha
    obtain ⟨yb, h2, rfl⟩ := floorInt_some hb
    obtain ⟨yc, h3, rfl⟩ := floorInt_some hc
    have := (Except.ok.inj h).symm
    subst this
    intro k; fin_cases k
    · exact ⟨ya, h1, rfl⟩
    · exact ⟨yb, h2, rfl⟩
    · exact ⟨yc, h3, rfl⟩
  · exact absurd h (by simp)

lemma round2grid_error {I : Interchange} [I.Valid] {sz : Z3} {x : Vec3 I} {e : Err}
    (h : round2grid I x sz = .error e) : e = .inexact := by
  unfold round2grid at h
  split at h
  · exact absurd h (by simp)
  · exact (Except.error.inj h).symm

lemma val_of_not_nan {I : Interchange} {w : I.Word} (h : isNaN I w = false) : ∃ v, Val I w v :=
  (nan_or_val w).resolve_left (by simp [h])

/-- The cells a query looks at are in the grid, for any words. -/
theorem queryBounds_safe {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word}
    {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {b : Z3 × Z3}
    (h : queryBounds fmt.interchange sz h2 pos cutoff = .ok b) :
    ∀ k, 0 ≤ b.1 k ∧ b.2 k < sz k := by
  unfold queryBounds at h
  dsimp only at h
  simp only [bind, Except.bind] at h
  split at h
  · exact absurd h (by simp)
  · next lo hlo =>
    split at h
    · exact absurd h (by simp)
    · next hi hhi =>
      have := (Except.ok.inj h).symm
      subst this
      intro k
      obtain ⟨y, hy, hy'⟩ := round2grid_some hlo k
      obtain ⟨z, hz, hz'⟩ := round2grid_some hhi k
      dsimp only at hy hz hy' hz' ⊢
      constructor
      · rw [hy']
        apply cellOf_nonneg
        obtain ⟨v, hv⟩ : ∃ v, Val fmt.interchange (sub fmt.interchange (clampGrid fmt.interchange sz
            (fun k => mul fmt.interchange (pos k) h2) k) (mul fmt.interchange cutoff h2)) v := by
          apply val_of_not_nan
          by_contra hn
          have := jmax_nan (b := gridLo fmt.interchange (sz k)) (Or.inl (Bool.eq_true_of_not_eq_false hn))
          rw [hy.not_nan] at this; exact absurd this (by simp)
        have := (jmax_val hv (gridLo_val (hs k).1 (hs k).2)).unique hy
        exact EReal.coe_le_coe_iff.mp (this ▸ le_max_right _ _)
      · rw [hz']
        apply cellOf_lt_size
        obtain ⟨v, hv⟩ : ∃ v, Val fmt.interchange (add fmt.interchange (clampGrid fmt.interchange sz
            (fun k => mul fmt.interchange (pos k) h2) k) (mul fmt.interchange cutoff h2)) v := by
          apply val_of_not_nan
          by_contra hn
          have := jmin_nan (b := gridHi fmt.interchange (sz k)) (Or.inl (Bool.eq_true_of_not_eq_false hn))
          rw [hz.not_nan] at this; exact absurd this (by simp)
        have h1 := hiR_spec (hs k).1 (hs k).2
        have := (jmin_val hv h1.1).unique hz
        have h2 : (z : EReal) ≤ (hiR fmt (sz k) : EReal) := this ▸ min_le_right _ _
        exact (EReal.coe_le_coe_iff.mp h2).trans_lt h1.2.1

lemma queryBounds_error {I : Interchange} [I.Valid] {sz : Z3} {h2 : I.Word} {pos : Vec3 I}
    {cutoff : I.Word} {e : Err} (h : queryBounds I sz h2 pos cutoff = .error e) : e = .inexact := by
  unfold queryBounds at h
  simp only [bind, Except.bind] at h
  split at h
  · next e' h' => rw [← Except.error.inj h]; exact round2grid_error h'
  · split at h
    · next e' h' => rw [← Except.error.inj h]; exact round2grid_error h'
    · exact absurd h (by simp [pure, Except.pure])

lemma query_error {I : Interchange} [I.Valid] {E α : Type} {hit : Z3 → E → Option (Vec3 I)}
    {f : E → Vec3 I → α → α × Bool} {g : Grid I E} {pos : Vec3 I} {cutoff : I.Word} {out : α} {e : Err}
    (h1 : le I cutoff (zero I) = false) (h2 : g.positive)
    (h : queryBounds I g.size g.h2 pos cutoff = .error e) :
    query I hit f g pos cutoff out = .error e := by
  unfold queryBounds at h
  unfold query
  rw [h1, if_neg (by simp), if_neg (by simp [h2])]
  dsimp only at h ⊢
  simp only [bind, Except.bind] at h ⊢
  split at h
  · exact congrArg _ (Except.error.inj h)
  · split at h
    · exact congrArg _ (Except.error.inj h)
    · exact absurd h (by simp [pure, Except.pure])

/-- A query never accesses memory out of bounds and never reads uninitialized
memory, for any grid spacing, position, cutoff, and stored entries. It can only
throw the `InexactError` of `floor`. -/
theorem query_safe {E α : Type} (hit : Z3 → E → Option (Vec3 fmt.interchange))
    (f : E → Vec3 fmt.interchange → α → α × Bool)
    {g : Grid fmt.interchange E} {em : List (ℤ × E)} (hg : g.Holds em) (hs : SizeOK fmt g.size)
    (pos : Vec3 fmt.interchange) (cutoff : fmt.interchange.Word) (out : α) :
    (∃ a, query fmt.interchange hit f g pos cutoff out = .ok a) ∨
      query fmt.interchange hit f g pos cutoff out = .error .inexact := by
  have hp : g.positive := ⟨by linarith [(hs 0).1], by linarith [(hs 1).1], by linarith [(hs 2).1]⟩
  by_cases hc : le fmt.interchange cutoff (zero fmt.interchange) = true
  · left; exact ⟨out, by simp [query, hc]⟩
  · have hc' : le fmt.interchange cutoff (zero fmt.interchange) = false := by simpa using hc
    cases hb : queryBounds fmt.interchange g.size g.h2 pos cutoff with
    | error e =>
      right
      rw [query_error hc' hp hb, queryBounds_error hb]
    | ok b =>
      left
      exact ⟨_, query_calls hit f hg pos cutoff out hc' hp hb (queryBounds_safe hs hb)⟩
end CellLists
