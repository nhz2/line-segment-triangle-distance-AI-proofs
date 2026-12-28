import CellLists.Rules

/-! `cell_add!` and `map_nearby` for `PointCellList`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

variable {fmt : DistanceAccuracy.Format} {T : Type}

/-- A point is stored once, in its cell. -/
def PointEmits (sz : Z3) (h2 : fmt.interchange.Word) (x : Vec3 fmt.interchange) (id : T)
    (src : List (Z3 × PointEntry fmt.interchange T)) : Prop :=
  ∃ i, src = [(i, ⟨x, id⟩)] ∧ round2grid fmt.interchange (clampGrid fmt.interchange sz fun k =>
    mul fmt.interchange (x k) h2) sz = .ok i

theorem pointAdd_spec {sz : Z3} (hs : SizeOK fmt sz) (h2 : fmt.interchange.Word) :
    AddSpec (T := T) sz h2 (pointAdd fmt.interchange) (PointEmits sz h2) := by
  intro g em x id hg hsz hh
  subst hsz hh
  unfold pointAdd
  rw [if_neg (not_not.mpr (positive_of hs))]
  simp only [bind, Except.bind]
  cases hr : round2grid fmt.interchange (clampGrid fmt.interchange g.size fun k =>
      mul fmt.interchange (x k) g.h2) g.size with
  | error e => right; right; rw [round2grid_error hr]
  | ok i =>
    left
    have hi := clampCell_box hs hr
    have hl := linear_bounds hi
    obtain ⟨g', h, h1, h2, -, h4⟩ := hg.pushAt (li := linear g.size i) hl.1 (by rw [hg.1]; exact hl.2) ⟨x, id⟩
    exact ⟨g', [(i, ⟨x, id⟩)], h, h1, h2, by simpa using hi, by simpa using h4, i, rfl, hr⟩

theorem pointAdd_ok {g : Grid fmt.interchange (PointEntry fmt.interchange T)} {em : List (ℤ × PointEntry fmt.interchange T)}
    (hg : g.Holds em) (hs : SizeOK fmt g.size) {H : ℝ} (hh : ScaleOK fmt g.h2 H)
    {x : Vec3 fmt.interchange} {L : ℝ} (hL : L < fourthRoot fmt.interchange.format.maxFinite / 4)
    (hx : boundedInput fmt.interchange (.point x) L) (id : T) :
    ∃ g', pointAdd fmt.interchange g x id = .ok g' := by
  choose Q hQ hQL using hx 0
  choose y hy _ _ using fun k => scaled hh (val_iff_decode.mpr (hQ k)) (hQL k) (lim_le_cc fmt hL)
  have hc := clampCell_ok (x := fun k => mul fmt.interchange (x k) g.h2) hs hy
  have hl := linear_bounds (clampCell_box hs hc)
  obtain ⟨g', h', -⟩ := hg.pushAt (li := linear g.size _) hl.1 (by rw [hg.1]; exact hl.2) ⟨x, id⟩
  refine ⟨g', ?_⟩
  unfold pointAdd
  rw [if_neg (not_not.mpr (positive_of hs)), hc]
  exact h'

/-- The contract for one point. -/
theorem point_rules {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word} {H : ℝ}
    (hh : ScaleOK fmt h2 H) {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {v : EReal}
    (hv : Val fmt.interchange cutoff v) (hv0 : 0 < v) {b : Z3 × Z3}
    (hb : queryBounds fmt.interchange sz h2 pos cutoff = .ok b)
    {x : Vec3 fmt.interchange} {id : T} {src : List (Z3 × PointEntry fmt.interchange T)}
    (he : PointEmits sz h2 x id src) :
    ObjRules src pos (.point x) v
      (objCalls (pointHit fmt.interchange pos cutoff) (visited fmt.interchange sz h2 pos cutoff b) src) := by
  refine ⟨objCalls_source, ?_⟩
  intro L hadm
  obtain ⟨i, rfl, hi⟩ := he
  obtain ⟨⟨P', hP'⟩, ⟨Q', hQ'⟩⟩ := admissible_vals hadm
  obtain ⟨P, hP, hPL⟩ : ∃ P : Fin 3 → ℝ, (∀ k, Val fmt.interchange (pos k) (P k : EReal)) ∧ ∀ k, |P k| ≤ L :=
    ⟨P' 0, fun k => (hP' 0 k).1, fun k => (hP' 0 k).2⟩
  obtain ⟨Q, hQ, hQL⟩ : ∃ Q : Fin 3 → ℝ, (∀ k, Val fmt.interchange (x k) (Q k : EReal)) ∧ ∀ k, |Q k| ≤ L :=
    ⟨Q' 0, fun k => (hQ' 0 k).1, fun k => (hQ' 0 k).2⟩
  have hL := hadm.1
  obtain ⟨hB1, hB2, -, hB0⟩ := big_facts fmt hL
  have B := big_budget (fmt := fmt) hL hadm.2.1
  have hBc := lim_le_cc fmt (big_lt hadm.2.1)
  set M := big fmt L with hM
  have hu := uu_pos fmt; have het := et_pos fmt; have hm := mm_pos fmt
  have huM : 0 < uu fmt * M := mul_pos hu hB0
  have hu1 : uu fmt ≤ 1 / 1000 := (uu_le fmt).trans (by norm_num)
  have hηu : et fmt ≤ uu fmt * M := by
    have := B.eta
    have : uu fmt ^ 2 * M ≤ uu fmt * M := by nlinarith
    linarith
  have hrtu : 2 * rt fmt ≤ uu fmt * M := B.underflow
  -- `sep`
  have hsub : ∀ k, ∃ s : ℝ, Val fmt.interchange (vsub fmt.interchange x pos k) (s : EReal) ∧
      |s - (Q k - P k)| ≤ 3 * (uu fmt * M) := by
    intro k
    have a := abs_le.mp (hQL k); have c := abs_le.mp (hPL k)
    have hab : |Q k - P k| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨r, hr, -, hre⟩ := rnd_err (F := fmt.interchange.format) (x := Q k - P k)
      (by linarith [B.linear])
    refine ⟨r, hr ▸ sub_val (hQ k) (hP k), ?_⟩
    have := mul_le_mul_of_nonneg_left hab hu.le
    linarith
  choose s hsv hse using hsub
  have hd : distance fmt.interchange (.point pos) (.point x) = ‖(WithLp.toLp 2 Q : E3) - WithLp.toLp 2 P‖ := by
    obtain ⟨c, hc, h⟩ := closest_point pos (.point x)
    rw [carrier_point, Set.mem_singleton_iff] at hc
    rw [h, hc, decodeVec_val hQ, decodeVec_val hP]
  set d := distance fmt.interchange (.point pos) (.point x)
  have hdb : d ≤ 7 / 2 * L := distance_bound hadm
  have hd0 : 0 ≤ d := distance_nonneg _ _ _
  have hdiff : ‖(WithLp.toLp 2 s : E3) - (WithLp.toLp 2 Q - WithLp.toLp 2 P)‖ ≤ 6 * (uu fmt * M) := by
    have := norm_le_of_coords (x := (WithLp.toLp 2 s : E3) - (WithLp.toLp 2 Q - WithLp.toLp 2 P))
      (a := 3 * (uu fmt * M)) (by positivity) (fun k => hse k)
    linarith
  have hsn : |‖(WithLp.toLp 2 s : E3)‖ - d| ≤ 6 * (uu fmt * M) := by
    rw [hd]; exact (abs_norm_sub_norm_le _ _).trans hdiff
  have hsL : ∀ k, |s k| ≤ 3 * M := by
    intro k
    have a := abs_le.mp (hQL k); have c := abs_le.mp (hPL k); have e := abs_le.mp (hse k)
    have : uu fmt * M ≤ M / 1000 := by nlinarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨q, hq, hq0, hqe⟩ := dot_norm B hsv (by positivity) hsL (by linarith)
  have hsn' := abs_le.mp hsn; have hqe' := abs_le.mp hqe
  have hE := margin_eq fmt L
  have huMm := u_big_le fmt hL
  have huL : 0 ≤ uu fmt * L := mul_nonneg hu.le hL
  have h2un : 2 * uu fmt * ‖(WithLp.toLp 2 s : E3)‖ ≤ 8 * (uu fmt * M) := by
    have h1 : ‖(WithLp.toLp 2 s : E3)‖ ≤ 4 * M := by
      have : uu fmt * M ≤ M / 1000 := by nlinarith
      linarith
    have := mul_le_mul_of_nonneg_left h1 hu.le
    linarith
  refine rules_one hadm hv hv0 (w := dot3 fmt.interchange (vsub fmt.interchange x pos) (vsub fmt.interchange x pos))
    (sep := vsub fmt.interchange x pos) (q := q) (s := s) rfl hq hq0 hsv ?_ ?_ ?_ ?_
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact hsn.trans (by rw [hE]; linarith)
  · refine (Metric.infDist_le_dist_of_mem (y := decodeVec fmt.interchange x) (by rw [carrier_point]; rfl)).trans ?_
    rw [dist_eq_norm, decodeVec_val hP, decodeVec_val hQ]
    have e : (WithLp.toLp 2 P : E3) + WithLp.toLp 2 s - WithLp.toLp 2 Q =
      WithLp.toLp 2 s - (WithLp.toLp 2 Q - WithLp.toLp 2 P) := by abel
    rw [e, hE]; linarith
  · intro h
    choose y hy _ hye using fun k => scaled hh (hQ k) (hQL k) (hB1.trans hBc)
    have hnc := fun k => near_cell (fmt := fmt) (hs k).1 (hs k).2 (hye k)
    rw [clampCell_ok hs hy] at hi
    have hi' := (Except.ok.inj hi).symm
    subst hi'
    have hη2 : et fmt / 2 ≤ rt fmt := by linarith [(rt_small fmt).2, rt_pos fmt]
    have hLH : uu fmt * (L * H) ≤ uu fmt * (M * H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB1 hh.pos.le) hu.le
    have hLH0 : 0 ≤ uu fmt * (L * H) := mul_nonneg hu.le (mul_nonneg hL hh.pos.le)
    refine visited_of_near hs hh (Z := Q) (L := M) (D := d) hP (fun k => (hPL k).trans hB1) hBc hB2 hv
      (i := fun k => cellOf (sz k) (clampR fmt (sz k) (y k)))
      (fun k => (hnc k).1) (fun k => (hnc k).2) (by positivity) (by linarith) hd0 (by linarith) ?_ ?_ hb
    · rw [hd, norm_sq3]
      have e : ∀ k, ((WithLp.toLp 2 Q : E3) - WithLp.toLp 2 P) k ^ 2 = (P k - Q k) ^ 2 := fun k => by
        show (Q k - P k) ^ 2 = _; ring
      rw [e, e, e]
    · refine le_trans (EReal.coe_le_coe_iff.mpr ?_) h.le
      exact visit_budget hL (le_add_of_nonneg_right (by positivity))
end CellLists
