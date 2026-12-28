import CellLists.TriSep
import CellLists.Boxes

/-! `cell_add!` and `map_nearby` for `TriangleCellList`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

open DistanceAccuracy.IEEEBridge

variable {fmt : DistanceAccuracy.Format} {T : Type}

/-- The least coordinate of the triangle on each axis, as computed. -/
def triMin (I : Interchange) [I.Valid] (t : Triangle I) : Vec3 I := fun k =>
  jmin I (jmin I (t 0 k) (t 1 k)) (t 2 k)
def triMax (I : Interchange) [I.Valid] (t : Triangle I) : Vec3 I := fun k =>
  jmax I (jmax I (t 0 k) (t 1 k)) (t 2 k)

/-- The cell of `x`, as computed. -/
def cellWord (I : Interchange) [I.Valid] (sz : Z3) (h2 : I.Word) (x : Vec3 I) : Exec Z3 :=
  round2grid I (clampGrid I sz fun k => mul I (x k) h2) sz

/-- A triangle is stored in every cell of its bounding box. -/
def TriEmits (sz : Z3) (h2 : fmt.interchange.Word) (x : Triangle fmt.interchange) (id : T)
    (src : List (Z3 × TriEntry fmt.interchange T)) : Prop :=
  ∃ lo hi, cellWord fmt.interchange sz h2 (triMin fmt.interchange x) = .ok lo ∧
    cellWord fmt.interchange sz h2 (triMax fmt.interchange x) = .ok hi ∧
    src = (boxList lo hi).map fun i => (i, ⟨id, x, boxBits lo hi i⟩)

lemma triAdd_boxes {g : Grid fmt.interchange (TriEntry fmt.interchange T)}
    {em : List (ℤ × TriEntry fmt.interchange T)} (hg : g.Holds em) (hs : SizeOK fmt g.size)
    {x : Triangle fmt.interchange} (id : T) {lo hi : Z3}
    (hf : ∀ j k, isFinite fmt.interchange (x j k) = true)
    (hlo : cellWord fmt.interchange g.size g.h2 (triMin fmt.interchange x) = .ok lo)
    (hhi : cellWord fmt.interchange g.size g.h2 (triMax fmt.interchange x) = .ok hi) :
    ∃ g', triAdd fmt.interchange g x id = .ok g' ∧ g'.size = g.size ∧ g'.h2 = g.h2 ∧
      g'.Holds (em ++ (boxList lo hi).map fun i => (linear g.size i, ⟨id, x, boxBits lo hi i⟩)) := by
  obtain ⟨g', a, b, c, d⟩ := box_push (sz := g.size) (h2 := g.h2) (lo := lo) (hi := hi)
    (fun k => (clampCell_box hs hlo k).1) (fun k => (clampCell_box hs hhi k).2)
    (fun i => (⟨id, x, boxBits lo hi i⟩ : TriEntry fmt.interchange T)) g em hg rfl rfl
  refine ⟨g', ?_, b, c, d⟩
  unfold triAdd
  dsimp only
  rw [if_neg (not_not.mpr (positive_of hs)), if_neg (not_not.mpr hf)]
  unfold cellWord triMin at hlo
  unfold cellWord triMax at hhi
  rw [hlo, hhi]
  exact a

theorem triAdd_spec {sz : Z3} (hs : SizeOK fmt sz) (h2 : fmt.interchange.Word) :
    AddSpec (T := T) sz h2 (triAdd fmt.interchange) (TriEmits sz h2) := by
  intro g em x id hg hsz hh
  subst hsz hh
  by_cases hf : ∀ j k, isFinite fmt.interchange (x j k) = true
  · cases hlo : cellWord fmt.interchange g.size g.h2 (triMin fmt.interchange x) with
    | error e =>
      right; right
      have := round2grid_error hlo
      subst this
      unfold triAdd
      dsimp only
      rw [if_neg (not_not.mpr (positive_of hs)), if_neg (not_not.mpr hf)]
      unfold cellWord triMin at hlo
      rw [hlo]; rfl
    | ok lo =>
      cases hhi : cellWord fmt.interchange g.size g.h2 (triMax fmt.interchange x) with
      | error e =>
        right; right
        have := round2grid_error hhi
        subst this
        unfold triAdd
        dsimp only
        rw [if_neg (not_not.mpr (positive_of hs)), if_neg (not_not.mpr hf)]
        unfold cellWord triMin at hlo
        unfold cellWord triMax at hhi
        rw [hlo, hhi]; rfl
      | ok hi =>
        left
        obtain ⟨g', a, b, c, d⟩ := triAdd_boxes hg hs id hf hlo hhi
        refine ⟨g', _, a, b, c, ?_, ?_, lo, hi, hlo, hhi, rfl⟩
        · intro s hs'
          obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hs'
          have h1 := mem_boxList.mp hi'
          exact fun k => ⟨(clampCell_box hs hlo k).1.trans (h1 k).1,
            (h1 k).2.trans_lt (clampCell_box hs hhi k).2⟩
        · rw [List.map_map]; exact d
  · right; left
    unfold triAdd
    dsimp only
    rw [if_neg (not_not.mpr (positive_of hs)), if_pos hf]

/-! ### Cells of coordinates -/

lemma cellWord_ok {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word} {H : ℝ}
    (hh : ScaleOK fmt h2 H) {x : Vec3 fmt.interchange} {X : Fin 3 → ℝ} {L : ℝ} (hL : L ≤ cc fmt)
    (hx : ∀ k, Val fmt.interchange (x k) (X k : EReal)) (hX : ∀ k, |X k| ≤ L) :
    ∃ y : Fin 3 → ℝ, (∀ k, rnd fmt.interchange.format (X k * H) = (y k : EReal)) ∧
      (∀ k, |y k - X k * H| ≤ uu fmt * (L * H) + et fmt / 2) ∧
      cellWord fmt.interchange sz h2 x = .ok fun k => cellOf (sz k) (clampR fmt (sz k) (y k)) := by
  choose y hy _ hye using fun k => scaled hh (hx k) (hX k) hL
  exact ⟨y, fun k => (mul_val (hx k) hh.val).unique (hy k), hye, clampCell_ok hs hy⟩

lemma cell_mono {n : ℤ} {a b ya yb H : ℝ} (hH : 0 < H) (h : a ≤ b)
    (ha : rnd fmt.interchange.format (a * H) = (ya : EReal))
    (hb : rnd fmt.interchange.format (b * H) = (yb : EReal)) :
    cellOf n (clampR fmt n ya) ≤ cellOf n (clampR fmt n yb) := by
  apply cellOf_mono; apply clampR_mono
  have := rnd_mono (F := fmt.interchange.format) (mul_le_mul_of_nonneg_right h hH.le)
  rw [ha, hb] at this
  exact EReal.coe_le_coe_iff.mp this

lemma triMin_val {x : Triangle fmt.interchange} {X : Fin 3 → Fin 3 → ℝ}
    (hx : ∀ j k, Val fmt.interchange (x j k) (X j k : EReal)) (k : Fin 3) :
    Val fmt.interchange (triMin fmt.interchange x k) ((min (min (X 0 k) (X 1 k)) (X 2 k) : ℝ) : EReal) := by
  have := jmin_val (jmin_val (hx 0 k) (hx 1 k)) (hx 2 k)
  rw [triMin]; exact_mod_cast this
lemma triMax_val {x : Triangle fmt.interchange} {X : Fin 3 → Fin 3 → ℝ}
    (hx : ∀ j k, Val fmt.interchange (x j k) (X j k : EReal)) (k : Fin 3) :
    Val fmt.interchange (triMax fmt.interchange x k) ((max (max (X 0 k) (X 1 k)) (X 2 k) : ℝ) : EReal) := by
  have := jmax_val (jmax_val (hx 0 k) (hx 1 k)) (hx 2 k)
  rw [triMax]; exact_mod_cast this

/-- The triangle is in its bounding box. -/
lemma carrier_box {x : Triangle fmt.interchange} {X : Fin 3 → Fin 3 → ℝ}
    (hx : ∀ j k, Val fmt.interchange (x j k) (X j k : EReal)) {c : E3}
    (hc : c ∈ carrier fmt.interchange (.triangle x)) (k : Fin 3) :
    min (min (X 0 k) (X 1 k)) (X 2 k) ≤ c k ∧ c k ≤ max (max (X 0 k) (X 1 k)) (X 2 k) := by
  have hconv : Convex ℝ {z : E3 | min (min (X 0 k) (X 1 k)) (X 2 k) ≤ z k ∧ z k ≤ max (max (X 0 k) (X 1 k)) (X 2 k)} := by
    intro a ha b hb s t hs ht hst
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb ⊢
    have h1 := mul_le_mul_of_nonneg_left ha.1 hs; have h2 := mul_le_mul_of_nonneg_left hb.1 ht
    have h3 := mul_le_mul_of_nonneg_left ha.2 hs; have h4 := mul_le_mul_of_nonneg_left hb.2 ht
    have e : ∀ m : ℝ, m = s * m + t * m := fun m => by rw [← add_mul, hst, one_mul]
    constructor
    · rw [e (min (min (X 0 k) (X 1 k)) (X 2 k))]; linarith
    · rw [e (max (max (X 0 k) (X 1 k)) (X 2 k))]; linarith
  refine convexHull_min ?_ hconv hc
  rintro _ ⟨j, rfl⟩
  show _ ≤ decodeVec fmt.interchange (x j) k ∧ decodeVec fmt.interchange (x j) k ≤ _
  rw [decodeVec_val (hx j)]
  show _ ≤ X j k ∧ X j k ≤ _
  fin_cases j
  · exact ⟨(min_le_left _ _).trans (min_le_left _ _), (le_max_left _ _).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (min_le_right _ _), (le_max_right _ _).trans (le_max_left _ _)⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

lemma isFinite_iff {w : fmt.interchange.Word} :
    isFinite fmt.interchange w = true ↔ ∃ x : ℝ, Val fmt.interchange w (x : EReal) := by
  have h : isFinite fmt.interchange w = (value? fmt.interchange w).isSome := by
    unfold isFinite value?
    rw [Datum.toRat?_isSome]; rfl
  rw [h, Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, val_of_value hq⟩
  · rintro ⟨x, hx⟩; obtain ⟨q, hq, -⟩ := value_of_val hx; exact ⟨q, hq⟩

theorem triAdd_ok {g : Grid fmt.interchange (TriEntry fmt.interchange T)}
    {em : List (ℤ × TriEntry fmt.interchange T)}
    (hg : g.Holds em) (hs : SizeOK fmt g.size) {H : ℝ} (hh : ScaleOK fmt g.h2 H)
    {x : Triangle fmt.interchange} {L : ℝ} (hL : L < fourthRoot fmt.interchange.format.maxFinite / 4)
    (hx : boundedInput fmt.interchange (.triangle x) L) (id : T) :
    ∃ g', triAdd fmt.interchange g x id = .ok g' := by
  choose X hX hXL using hx
  have hX' : ∀ j k, Val fmt.interchange (x j k) (X j k : EReal) := fun j k => val_iff_decode.mpr (hX j k)
  have hb : ∀ k, |min (min (X 0 k) (X 1 k)) (X 2 k)| ≤ L ∧ |max (max (X 0 k) (X 1 k)) (X 2 k)| ≤ L := by
    intro k
    have a := abs_le.mp (hXL 0 k); have b := abs_le.mp (hXL 1 k); have c := abs_le.mp (hXL 2 k)
    exact ⟨abs_le.mpr ⟨le_min (le_min a.1 b.1) c.1, (min_le_right _ _).trans c.2⟩,
      abs_le.mpr ⟨c.1.trans (le_max_right _ _), max_le (max_le a.2 b.2) c.2⟩⟩
  obtain ⟨_, _, _, hlo⟩ := cellWord_ok hs hh (lim_le_cc fmt hL) (triMin_val hX') (fun k => (hb k).1)
  obtain ⟨_, _, _, hhi⟩ := cellWord_ok hs hh (lim_le_cc fmt hL) (triMax_val hX') (fun k => (hb k).2)
  obtain ⟨g', a, -⟩ := triAdd_boxes hg hs id (fun j k => isFinite_iff.mpr ⟨_, hX' j k⟩) hlo hhi
  exact ⟨g', a⟩

set_option exponentiation.threshold 2048 in
/-- The point-triangle upper bound uses the fourth root of the least
subnormal. For both formats its contribution fits in a quarter of `mm`. -/
lemma triangle_underflow (fmt : DistanceAccuracy.Format) :
    7 * fourthRoot fmt.leastSubnormal ≤ mm fmt / 4 := by
  rw [mm_eq, le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have h : 28 * fourthRoot fmt.leastSubnormal ≤ fourthRoot fmt.leastNormal := by
    apply (pow_le_pow_iff_left₀ (mul_nonneg (by norm_num) (fourthRoot_nonneg _))
      (fourthRoot_nonneg _) (by decide : (4 : ℕ) ≠ 0)).mp
    rw [mul_pow, fourthRoot_pow_four fmt.subnormal_nonneg,
      fourthRoot_pow_four (show 0 ≤ fmt.leastNormal by cases fmt <;> norm_num [Format.leastNormal])]
    cases fmt <;> norm_num [Format.leastNormal, Format.leastSubnormal]
  linarith

/-- Use the point-triangle estimate before its final rounding up to the
general distance-kernel bound. Raising the coordinate bound to `big fmt L`
allows the same estimate at zero and for arbitrarily small inputs. -/
lemma triangle_sqrt_upper {pos : Vec3 fmt.interchange} {x : Triangle fmt.interchange}
    {L q : ℝ} (hadm : admissible fmt.interchange (.point pos) (.triangle x) L)
    (hq : Val fmt.interchange (IEEEAlgorithm.pointTriangle fmt.interchange pos x).q (q : EReal)) :
    Real.sqrt q ≤ distance fmt.interchange (.point pos) (.triangle x) +
      112 * (uu fmt * big fmt L) + mm fmt / 4 := by
  obtain ⟨hle, hmin, -, hpos⟩ := big_facts fmt hadm.1
  have hadm' : admissible fmt.interchange (.point pos) (.triangle x) (big fmt L) :=
    ⟨hpos.le, big_lt hadm.2.1, FmaSwapEvaluation.bounded_mono hadm.2.2.1 hle,
      FmaSwapEvaluation.bounded_mono hadm.2.2.2 hle⟩
  obtain ⟨r, hr, hupper⟩ := PointTriangleUpper.large_upper fmt pos x _ hadm'
    (by rw [← mm_eq]; exact hmin)
  rw [← uu_eq fmt] at hupper
  rw [EReal.coe_eq_coe_iff.mp (hq.unique (val_of_value hr))]
  linarith only [hupper, triangle_underflow fmt]

/-- The contract for one triangle. -/
theorem tri_rules {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word} {H : ℝ}
    (hh : ScaleOK fmt h2 H) {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {v : EReal}
    (hv : Val fmt.interchange cutoff v) (hv0 : 0 < v) {b : Z3 × Z3}
    (hb : queryBounds fmt.interchange sz h2 pos cutoff = .ok b)
    {p : Z3} (hp : cellWord fmt.interchange sz h2 pos = .ok p)
    {x : Triangle fmt.interchange} {id : T} {src : List (Z3 × TriEntry fmt.interchange T)}
    (he : TriEmits sz h2 x id src) :
    ObjRules src pos (.triangle x) v
      (objCalls (triHit fmt.interchange pos cutoff p) (visited fmt.interchange sz h2 pos cutoff b) src) := by
  refine ⟨objCalls_source, ?_⟩
  intro L hadm
  obtain ⟨lo, hi, hlo, hhi, rfl⟩ := he
  obtain ⟨⟨P', hP'⟩, ⟨X, hX⟩⟩ := admissible_vals hadm
  obtain ⟨P, hP, hPL⟩ : ∃ P : Fin 3 → ℝ, (∀ k, Val fmt.interchange (pos k) (P k : EReal)) ∧ ∀ k, |P k| ≤ L :=
    ⟨P' 0, fun k => (hP' 0 k).1, fun k => (hP' 0 k).2⟩
  have hXv : ∀ j k, Val fmt.interchange (x j k) (X j k : EReal) := fun j k => (hX j k).1
  have hL := hadm.1
  obtain ⟨hB1, hB2, -, hB0⟩ := big_facts fmt hL
  have B := big_budget (fmt := fmt) hL hadm.2.1
  have hLc := lim_le_cc fmt hadm.2.1
  have hBc := lim_le_cc fmt (big_lt hadm.2.1)
  -- the cells of `pos` and the bounding box
  have hmm : ∀ k, |min (min (X 0 k) (X 1 k)) (X 2 k)| ≤ L ∧ |max (max (X 0 k) (X 1 k)) (X 2 k)| ≤ L := by
    intro k
    have a := abs_le.mp (hX 0 k).2; have b := abs_le.mp (hX 1 k).2; have c := abs_le.mp (hX 2 k).2
    exact ⟨abs_le.mpr ⟨le_min (le_min a.1 b.1) c.1, (min_le_right _ _).trans c.2⟩,
      abs_le.mpr ⟨c.1.trans (le_max_right _ _), max_le (max_le a.2 b.2) c.2⟩⟩
  obtain ⟨mn, hmn⟩ : ∃ mn : Fin 3 → ℝ, mn = fun k => min (min (X 0 k) (X 1 k)) (X 2 k) := ⟨_, rfl⟩
  obtain ⟨mx, hmx⟩ : ∃ mx : Fin 3 → ℝ, mx = fun k => max (max (X 0 k) (X 1 k)) (X 2 k) := ⟨_, rfl⟩
  have hmnk := fun k => congrFun hmn k; have hmxk := fun k => congrFun hmx k
  have hmnx : ∀ k, mn k ≤ mx k := fun k => by
    rw [hmnk, hmxk]; exact (min_le_right _ _).trans (le_max_right _ _)
  obtain ⟨yp, hyp, hype, hyp'⟩ := cellWord_ok hs hh hLc hP hPL
  obtain ⟨ya, hya, hyae, hya'⟩ := cellWord_ok (X := mn) hs hh hLc
    (fun k => by rw [hmnk]; exact triMin_val hXv k) (fun k => by rw [hmnk]; exact (hmm k).1)
  obtain ⟨yb, hyb, hybe, hyb'⟩ := cellWord_ok (X := mx) hs hh hLc
    (fun k => by rw [hmxk]; exact triMax_val hXv k) (fun k => by rw [hmxk]; exact (hmm k).2)
  rw [hyp'] at hp; rw [hya'] at hlo; rw [hyb'] at hhi
  have hp := (Except.ok.inj hp).symm; have hlo := (Except.ok.inj hlo).symm; have hhi := (Except.ok.inj hhi).symm
  have hH := hh.pos
  -- the closest point of the bounding box, and its cell
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 3 → ℝ, Z = fun k => max (mn k) (min (P k) (mx k)) := ⟨_, rfl⟩
  have hu := uu_pos fmt; have het := et_pos fmt; have hm := mm_pos fmt
  have hlohi : ∀ k, lo k ≤ hi k := fun k => by
    rw [hlo, hhi]; exact cell_mono hH (hmnx k) (hya k) (hyb k)
  have hown : ∀ k, ∃ y : ℝ, owner lo hi p k = cellOf (sz k) (clampR fmt (sz k) y) ∧
      |y - Z k * H| ≤ uu fmt * (L * H) + et fmt / 2 := by
    intro k
    have hZk : Z k = max (mn k) (min (P k) (mx k)) := congrFun hZ k
    have hlk := congrFun hlo k; have hhk := congrFun hhi k; have hpk := congrFun hp k
    have hlh := hlohi k
    rcases le_total (P k) (mn k) with h1 | h1
    · have h2 := cell_mono (n := sz k) hH h1 (hyp k) (hya k)
      refine ⟨ya k, ?_, ?_⟩
      · rw [← hlk, ← hpk] at h2
        rw [← hlk]; unfold owner; omega
      · rw [hZk, max_eq_left ((min_le_left _ _).trans h1)]; exact hyae k
    · rcases le_total (P k) (mx k) with h3 | h3
      · have h2 := cell_mono (n := sz k) hH h1 (hya k) (hyp k)
        have h4 := cell_mono (n := sz k) hH h3 (hyp k) (hyb k)
        refine ⟨yp k, ?_, ?_⟩
        · rw [← hlk, ← hpk] at h2; rw [← hhk, ← hpk] at h4
          rw [← hpk]; unfold owner; omega
        · rw [hZk, min_eq_left h3, max_eq_right h1]; exact hype k
      · have h2 := cell_mono (n := sz k) hH h3 (hyb k) (hyp k)
        refine ⟨yb k, ?_, ?_⟩
        · rw [← hhk, ← hpk] at h2
          rw [← hhk]; unfold owner; omega
        · rw [hZk, min_eq_right h3, max_eq_right (hmnx k)]; exact hybe k
  -- only the owner calls `f`
  have hom : owner lo hi p ∈ boxList lo hi := mem_boxList.mpr fun k => by
    have := hlohi k; unfold owner; omega
  rw [objCalls_unique (triHit fmt.interchange pos cutoff p) _ (nodup_boxList lo hi)
    (fun i => (⟨id, x, boxBits lo hi i⟩ : TriEntry fmt.interchange T)) hom]
  swap
  · intro i hi' hne
    unfold triHit
    dsimp only
    rw [if_neg]
    intro hc
    exact hne ((test_iff_owner (mem_boxList.mp hi')).mp ((boxBits_test lo hi i p).mp hc))
  have hitEq : triHit fmt.interchange pos cutoff p (owner lo hi p)
      (⟨id, x, boxBits lo hi (owner lo hi p)⟩ : TriEntry fmt.interchange T) =
      if le fmt.interchange (IEEEAlgorithm.pointTriangle fmt.interchange pos x).q (square fmt.interchange cutoff) = true
      then some (IEEEAlgorithm.pointTriangle fmt.interchange pos x).r else none := by
    unfold triHit
    dsimp only
    rw [if_pos ((boxBits_test lo hi _ p).mpr ((test_iff_owner (mem_boxList.mp hom)).mpr rfl))]
    rfl
  -- the kernel
  have hbx := FmaSwapEvaluation.bounded_mono (I := fmt.interchange) hadm.2.2.1 hB1
  have hby := FmaSwapEvaluation.bounded_mono (I := fmt.interchange) hadm.2.2.2 hB1
  obtain ⟨hqdef, s, hsv, β, hβ, hse⟩ := pointTriangle_lands B (carrier_convex fmt.interchange (.triangle x))
    (x := pos) (y := x) (FmaSwapEvaluation.vertex_of_bounded hbx 0) (FmaSwapEvaluation.vertex_of_bounded hby)
  have hXval : ∀ k, (CandidateLower.ratVec (FmaSwapEvaluation.vertex_of_bounded hbx 0).values) k = P k := by
    intro k
    have h1 := val_of_value ((FmaSwapEvaluation.vertex_of_bounded hbx 0).decode k)
    exact EReal.coe_eq_coe_iff.mp (h1.unique (hP k))
  set M := big fmt L with hM
  have huM : 0 < uu fmt * M := mul_pos hu hB0
  have hu1 : uu fmt ≤ 1 / 1000 := (uu_le fmt).trans (by norm_num)
  have huM1 : uu fmt * M ≤ M / 1000 := by nlinarith
  have hrtu : 2 * rt fmt ≤ uu fmt * M := B.underflow
  have hβL : ∀ k, |β k| ≤ L := fun k => by
    have := carrier_box hXv hβ k
    have h1 := abs_le.mp (hmm k).1; have h2 := abs_le.mp (hmm k).2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hse' : ∀ k, |s k - (β k - P k)| ≤ 26 * (uu fmt * M) := fun k => by
    have := hse k; rw [hXval k] at this; linarith
  have hsL : ∀ k, |s k| ≤ 3 * M := by
    intro k
    have a := abs_le.mp (hβL k); have c := abs_le.mp (hPL k); have e := abs_le.mp (hse' k)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨q, hq, hq0, hqe⟩ := dot_norm B hsv (by positivity) hsL (by linarith)
  rw [← hqdef] at hq
  have hupper := triangle_sqrt_upper hadm hq
  set d := distance fmt.interchange (.point pos) (.triangle x) with hd
  have hdb : d ≤ 7 / 2 * L := distance_bound hadm
  have hd0 : 0 ≤ d := distance_nonneg _ _ _
  have hE := margin_eq fmt L
  have huMm := u_big_le fmt hL
  have huL : 0 ≤ uu fmt * L := mul_nonneg hu.le hL
  have h2un : 2 * uu fmt * ‖(WithLp.toLp 2 s : E3)‖ ≤ 11 * (uu fmt * M) := by
    have h1 := norm_le_of_coords (x := (WithLp.toLp 2 s : E3)) (a := 3 * M) (by linarith) hsL
    have := mul_le_mul_of_nonneg_left h1 hu.le
    linarith
  -- The reconstructed endpoint is close to a point β on the triangle.
  -- This gives both rule 5 and a lower bound for the separation length.
  have hland : ‖(WithLp.toLp 2 P : E3) + WithLp.toLp 2 s - β‖ ≤ 46 * (uu fmt * M) := by
    have := norm_le_of_coords (x := (WithLp.toLp 2 P : E3) + WithLp.toLp 2 s - β)
      (a := 26 * (uu fmt * M)) (by positivity) (fun k => by
        have e : ((WithLp.toLp 2 P : E3) + WithLp.toLp 2 s - β) k = s k - (β k - P k) := by
          show P k + s k - β k = _; ring
        rw [e]; exact hse' k)
    linarith only [this, huM]
  have hlower : d ≤ ‖(WithLp.toLp 2 s : E3)‖ + 46 * (uu fmt * M) := by
    refine (distance_le_point (pos := pos) hβ).trans ?_
    rw [decodeVec_val hP]
    have e : β - (WithLp.toLp 2 P : E3) =
        WithLp.toLp 2 s - (WithLp.toLp 2 P + WithLp.toLp 2 s - β) := by abel
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl hland)
  have hqe' := abs_le.mp hqe
  have hqd : |Real.sqrt q - d| ≤ 112 * (uu fmt * M) + mm fmt / 4 :=
    abs_le.mpr ⟨by linarith only [hlower, hqe'.1, h2un, hrtu, huM, hm], by linarith only [hupper]⟩
  refine rules_one hadm hv hv0 hitEq hq hq0 hsv hqd ?_ ?_ ?_
  · rw [hE]
    exact abs_le.mpr ⟨by linarith only [hlower, huMm, huL, hm],
      by linarith only [hupper, hqe'.1, h2un, hrtu, huMm, huL, hm]⟩
  · refine (Metric.infDist_le_dist_of_mem hβ).trans ?_
    rw [dist_eq_norm, decodeVec_val hP, hE]
    linarith only [hland, huMm, huL, hm]
  · intro h
    choose y hy1 hy2 using hown
    have hnc := fun k => near_cell (fmt := fmt) (hs k).1 (hs k).2 (hy2 k)
    have hoe : owner lo hi p = fun k => cellOf (sz k) (clampR fmt (sz k) (y k)) := funext hy1
    rw [hoe]
    have hη2 : et fmt / 2 ≤ rt fmt := by linarith [(rt_small fmt).2, rt_pos fmt]
    have hLH : uu fmt * (L * H) ≤ uu fmt * (M * H) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hB1 hh.pos.le) hu.le
    have hLH0 : 0 ≤ uu fmt * (L * H) := mul_nonneg hu.le (mul_nonneg hL hh.pos.le)
    refine visited_of_near hs hh (Z := Z) (L := M) (D := d) hP (fun k => (hPL k).trans hB1) hBc hB2 hv
      (i := fun k => cellOf (sz k) (clampR fmt (sz k) (y k)))
      (fun k => (hnc k).1) (fun k => (hnc k).2) (by positivity) (by linarith) hd0 (by linarith) ?_ ?_ hb
    · obtain ⟨c, hc, hcd⟩ := closest_point pos (.triangle x)
      rw [hd, hcd, norm_sq3, decodeVec_val hP]
      have key : ∀ k, (P k - Z k) ^ 2 ≤ (c - WithLp.toLp 2 P) k ^ 2 := by
        intro k
        show _ ≤ (c k - P k) ^ 2
        have h1 := carrier_box hXv hc k
        rw [← hmnk, ← hmxk] at h1
        rw [← sq_abs, ← sq_abs (c k - P k)]
        apply pow_le_pow_left₀ (abs_nonneg _)
        rw [congrFun hZ k]
        rcases le_total (P k) (mn k) with h2 | h2
        · rw [max_eq_left ((min_le_left _ _).trans h2), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
          linarith
        · rcases le_total (P k) (mx k) with h3 | h3
          · rw [min_eq_left h3, max_eq_right h2, sub_self, abs_zero]; exact abs_nonneg _
          · rw [min_eq_right h3, max_eq_right (hmnx k), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
            linarith
      linarith [key 0, key 1, key 2]
    · refine le_trans (EReal.coe_le_coe_iff.mpr ?_) h.le
      exact visit_budget hL (le_add_of_nonneg_right (by positivity))
end CellLists
