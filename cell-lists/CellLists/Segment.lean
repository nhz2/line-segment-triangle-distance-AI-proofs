import CellLists.SegWalk
import CellLists.SegMin
import DistanceAccuracy.DotSumRange

/-! `cell_add!` and `map_nearby` for `LineSegCellList`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry
open DistanceAccuracy.IEEEBridge

variable {fmt : DistanceAccuracy.Format} {Ty : Type}

/-- The line of a ray in the limits of the contract. -/
lemma line_ok {M : ℝ} (hM : 0 < M) (hMc : M ≤ cc fmt)
    {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word} {H : ℝ} (hh : ScaleOK fmt h2 H)
    {p0 p1 : Vec3 fmt.interchange} {A : Fin 3 → ℝ} (hA : ∀ k, Val fmt.interchange (p0 k) (A k : EReal))
    (hAM : ∀ k, |A k| ≤ M) {Δ : E3} {T : ℝ} {D : Fin 3 → ℝ}
    (hd : Direction (Ray.of fmt.interchange sz h2 p0 p1) Δ M T D) (hTD : ∀ k, |T * D k| ≤ 201 / 100 * M) :
    ∃ q : Fin 3 → ℝ, (∀ k, Val fmt.interchange (mul fmt.interchange (p0 k) h2) (q k : EReal)) ∧
      LineOK (Ray.of fmt.interchange sz h2 p0 p1) q (fun k => |D k| * H) (fun k => A k * H) T (M * H) := by
  have hH := hh.pos; have hc := cc_ge fmt; have hu := uu_pos fmt; have het := et_pos fmt
  have hu1 : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  have hηr := rt_small fmt
  have hMH : 0 < M * H := mul_pos hM hH
  have hN : M * H ≤ 16 * cc fmt ^ 2 := by
    have := mul_le_mul hMc hh.high hH.le (by linarith only [hc]); linarith only [this]
  have huN : uu fmt * (M * H) ≤ M * H / 10000 := by nlinarith only [hu1, hMH]
  have hc2 : 1 ≤ cc fmt ^ 2 := one_le_pow₀ (by linarith only [hc])
  choose q hq _ hqe using fun k => scaled hh (hA k) (hAM k) hMc
  refine ⟨q, hq, ⟨fun k => ⟨hq k, ?_, ?_, by positivity, ?_, hd.len0, ?_, hMH.le, ?_, hs k⟩, hqe, hd.len⟩⟩
  · have h1 := abs_le.mp (hqe k)
    have h3 : |A k * H| ≤ M * H := by
      rw [abs_mul, abs_of_pos hH]; exact mul_le_mul_of_nonneg_right (hAM k) hH.le
    have h4 := abs_le.mp h3
    exact abs_le.mpr ⟨by linarith only [h1.1, h4.1, huN, hN, hc2, hηr.1, hηr.2],
      by linarith only [h1.2, h4.2, huN, hN, hc2, hηr.1, hηr.2]⟩
  · have hDH : |D k * H| ≤ 64 * cc fmt := by
      rw [abs_mul, abs_of_pos hH]
      have := mul_le_mul (hd.dir4 k) hh.high hH.le (by norm_num); linarith only [this]
    obtain ⟨y, hy, -, hye⟩ := rnd_err (F := fmt.interchange.format) (x := D k * H)
      (th_large fmt (by nlinarith only [hDH, hc]))
    have hv : Val fmt.interchange (mul fmt.interchange ((Ray.of fmt.interchange sz h2 p0 p1).dHat k) h2) (y : EReal) :=
      hy ▸ mul_val (hd.dir k) hh.val
    have e : |D k| * H = |D k * H| := by rw [abs_mul, abs_of_pos hH]
    refine ⟨|y|, abs_nonneg _, ?_, ?_⟩
    · rw [e]; exact (abs_abs_sub_abs_le _ _).trans hye
    · rcases eq_or_ne y 0 with h0 | h0
      · left; subst h0
        exact ⟨abs_zero, inv_abs_zero (one_val fmt) hv⟩
      · right
        exact ⟨abs_pos.mpr h0, div_val (one_val fmt) (abs_val hv) (abs_pos.mpr h0).ne'⟩
  · have := mul_le_mul (hd.dir4 k) hh.high hH.le (by norm_num); linarith only [this]
  · linarith only [hd.lenM, hMc]
  · have h1 := mul_le_mul_of_nonneg_right (hTD k) hH.le
    rw [abs_mul, abs_of_nonneg hd.len0] at h1
    linarith only [h1]

theorem segAdd_ok {g : Grid fmt.interchange (SegEntry fmt.interchange Ty)}
    {em : List (ℤ × SegEntry fmt.interchange Ty)}
    (hg : g.Holds em) (hs : SizeOK fmt g.size) {H : ℝ} (hh : ScaleOK fmt g.h2 H)
    {x : Segment fmt.interchange} {L : ℝ} (hL0 : 0 ≤ L) (hL : L < fourthRoot fmt.interchange.format.maxFinite / 4)
    (hx : boundedInput fmt.interchange (.segment x) L) (id : Ty) :
    ∃ g', segAdd fmt.interchange g (x 0) (x 1) id = .ok g' := by
  choose X hX hXL using hx
  have hX' : ∀ j k, Val fmt.interchange (vertices fmt.interchange (.segment x) j k) (X j k : EReal) :=
    fun j k => val_iff_decode.mpr (hX j k)
  obtain ⟨hB1, hB2, -, hB0⟩ := big_facts fmt hL0
  have hBc := lim_le_cc fmt (big_lt hL)
  obtain ⟨T, D, hd⟩ := ray_direction (big_budget hL0 hL) hBc hB2 g.size g.h2
    (hX' 0) (hX' 1) (fun k => (hXL 0 k).trans hB1) (fun k => (hXL 1 k).trans hB1)
  choose q hq _ _ using fun k => scaled hh (hX' 0 k) (hXL 0 k) (lim_le_cc fmt hL)
  have hi := clampCell_ok (x := (Ray.of fmt.interchange g.size g.h2 (x 0) (x 1)).q0) hs hq
  obtain ⟨g', -, h, -⟩ := segAdd_cells hg hs (x := x) id (isFinite_iff.mpr ⟨T, hd.len⟩) hi
  exact ⟨g', h⟩

/-! ### The test of an entry -/

lemma ddaCells_same (r : Ray fmt.interchange) (id : Ty) (p0 : Vec3 fmt.interchange) : ∀ (fuel : ℕ) (X : Z3)
    (tMax : Vec3 fmt.interchange) (tPrev : fmt.interchange.Word), ∀ x ∈ ddaCells r id p0 fuel X tMax tPrev,
    x.2.id = id ∧ x.2.p0 = p0 ∧ x.2.dHat = r.dHat := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ x hx; simp [ddaCells] at hx
  | succ fuel ih =>
    intro X tMax tPrev x hx
    unfold ddaCells at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨rfl, rfl, rfl⟩
    · split_ifs at hx
      · simp at hx
      · exact ih _ _ _ x hx

/-- The distance along the line that `map_nearby` uses for a segment entry. -/
noncomputable def segT (pos : Vec3 fmt.interchange) (e : SegEntry fmt.interchange Ty) : fmt.interchange.Word :=
  clamp fmt.interchange (dot3 fmt.interchange (vsub fmt.interchange pos e.p0) e.dHat) (zero fmt.interchange) e.tmax
noncomputable def segSep (pos : Vec3 fmt.interchange) (e : SegEntry fmt.interchange Ty) : Vec3 fmt.interchange := fun k =>
  sub fmt.interchange (mul fmt.interchange (segT pos e) (e.dHat k)) (vsub fmt.interchange pos e.p0 k)

lemma segT_val {pos : Vec3 fmt.interchange} {e : SegEntry fmt.interchange Ty} {lo hi R : ℝ} {last : Bool}
    (h : Holds2 e lo hi last)
    (hR : Val fmt.interchange (dot3 fmt.interchange (vsub fmt.interchange pos e.p0) e.dHat) (R : EReal)) :
    Val fmt.interchange (segT pos e) ((min (max 0 R) hi : ℝ) : EReal) := by
  have := clamp_val hR zero_val h.hiv (by exact_mod_cast h.hi0)
  have e1 : max (((0:ℝ)) : EReal) (min (R : EReal) hi) = ((min (max 0 R) hi : ℝ) : EReal) := by
    rw [max_min_distrib_left, max_eq_right (a := ((0:ℝ) : EReal)) (b := (hi : EReal)) (by exact_mod_cast h.hi0)]
    norm_cast
  rw [e1] at this; exact this

lemma segHit_reject {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {i : Z3}
    {e : SegEntry fmt.interchange Ty} {R : ℝ}
    (hR : Val fmt.interchange (dot3 fmt.interchange (vsub fmt.interchange pos e.p0) e.dHat) (R : EReal))
    (h : Rejects e (max 0 R)) : segHit fmt.interchange pos cutoff i e = none := by
  obtain ⟨lo, hi, last, h2, hn⟩ := h
  have ht := segT_val h2 hR
  have key : ¬ (le fmt.interchange e.tmin (segT pos e) = true ∧
      (lt fmt.interchange (segT pos e) e.tmax || e.isEnd) = true) := by
    rintro ⟨h4, h5⟩
    apply hn
    constructor
    · exact_mod_cast (le_val h2.lov ht).mp h4
    · rw [Bool.or_eq_true, h2.lastv] at h5
      exact h5.imp (fun h6 => by exact_mod_cast (lt_val ht h2.hiv).mp h6) id
  unfold segT at key
  unfold segHit
  dsimp only
  split_ifs <;> first | rfl | (exfalso; apply key; constructor <;> assumption)

lemma segHit_accept {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {i : Z3}
    {e : SegEntry fmt.interchange Ty} {R lo hi : ℝ} {last : Bool}
    (hR : Val fmt.interchange (dot3 fmt.interchange (vsub fmt.interchange pos e.p0) e.dHat) (R : EReal))
    (h : Accepts e (max 0 R) lo hi last) : segHit fmt.interchange pos cutoff i e =
      if le fmt.interchange (dot3 fmt.interchange (segSep pos e) (segSep pos e)) (square fmt.interchange cutoff) = true
      then some (segSep pos e) else none := by
  obtain ⟨h2, h3, h4⟩ := h
  have ht := segT_val h2 hR
  have a1 : le fmt.interchange e.tmin (segT pos e) = true := (le_val h2.lov ht).mpr (by exact_mod_cast h3)
  have a2 : (lt fmt.interchange (segT pos e) e.tmax || e.isEnd) = true := by
    rw [Bool.or_eq_true, h2.lastv]
    exact h4.imp (fun h6 => (lt_val ht h2.hiv).mpr (by exact_mod_cast h6)) id
  unfold segHit
  dsimp only
  unfold segT at a1 a2
  by_cases hc : le fmt.interchange (dot3 fmt.interchange (segSep pos e) (segSep pos e)) (square fmt.interchange cutoff) = true
  · rw [if_pos hc]
    unfold segSep segT at hc
    rw [if_neg (not_not.mpr hc), if_neg (not_not.mpr a1), if_neg (not_not.mpr a2)]; rfl
  · rw [if_neg hc]
    unfold segSep segT at hc
    rw [if_pos hc]

/-! ### Geometry of the segment -/

lemma segment_param {x : Segment fmt.interchange} {A C : E3}
    (hA : decodeVec fmt.interchange (x 0) = A) (hC : decodeVec fmt.interchange (x 1) = C) :
    (∀ σ : ℝ, 0 ≤ σ → σ ≤ 1 → A + σ • (C - A) ∈ carrier fmt.interchange (.segment x)) ∧
    ∀ b ∈ carrier fmt.interchange (.segment x), ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ b = A + σ • (C - A) := by
  have h : carrier fmt.interchange (.segment x) = segment ℝ A C := by
    unfold carrier
    rw [← convexHull_pair]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨j, rfl⟩
      fin_cases j
      · left; exact hA
      · right; exact hC
      · left; exact hA
    · rintro (rfl | rfl)
      · exact ⟨0, hA⟩
      · exact ⟨1, hC⟩
  rw [h, segment_eq_image']
  constructor
  · intro σ h0 h1; exact ⟨σ, ⟨h0, h1⟩, rfl⟩
  · rintro b ⟨σ, ⟨h0, h1⟩, rfl⟩; exact ⟨σ, h0, h1, rfl⟩

/-- The line `A + t*D` follows the segment. -/
lemma follow {A Δ D : E3} {T e : ℝ} (h : ‖T • D - Δ‖ ≤ e) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    ‖(A + (σ * T) • D) - (A + σ • Δ)‖ ≤ e := by
  have e1 : (A + (σ * T) • D) - (A + σ • Δ) = σ • (T • D - Δ) := by module
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans h

lemma cauchy3 (a b : E3) : |a 0 * b 0| + |a 1 * b 1| + |a 2 * b 2| ≤ ‖a‖ * ‖b‖ := by
  have h := abs_real_inner_le_norm (WithLp.toLp 2 (fun k => |a k|) : E3) (WithLp.toLp 2 (fun k => |b k|))
  have e : ∀ c : E3, ‖(WithLp.toLp 2 (fun k => |c k|) : E3)‖ = ‖c‖ := fun c => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq3, norm_sq3]
    show |c 0| ^ 2 + |c 1| ^ 2 + |c 2| ^ 2 = _
    rw [sq_abs, sq_abs, sq_abs]
  rw [e, e] at h
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [abs_mul, mul_comm]

lemma inner3 (a b : E3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm]

/-- The projection `dot3(w, d_hat)`. -/
lemma dot_value {M : ℝ} (B : FmaSwapEvaluation.Budget fmt.interchange M) (hM : 0 < M)
    {w d : Vec3 fmt.interchange} {W D : Fin 3 → ℝ} (hw : ∀ k, Val fmt.interchange (w k) (W k : EReal))
    (hd : ∀ k, Val fmt.interchange (d k) (D k : EReal)) (hW : ∀ k, |W k| ≤ 201 / 100 * M)
    (hD : ∀ k, |D k| ≤ 4) :
    ∃ R : ℝ, Val fmt.interchange (dot3 fmt.interchange w d) (R : EReal) ∧
      |R - inner ℝ (WithLp.toLp 2 W : E3) (WithLp.toLp 2 D)| ≤
        3 * uu fmt * (1 + uu fmt) ^ 2 * ‖(WithLp.toLp 2 W : E3)‖ * ‖(WithLp.toLp 2 D : E3)‖ + 2 * et fmt := by
  choose a ha has using fun k => value_of_val (hw k)
  choose b hb hbs using fun k => value_of_val (hd k)
  obtain rfl : W = fun k => (a k : ℝ) := funext fun k => (has k).symm
  obtain rfl : D = fun k => (b k : ℝ) := funext fun k => (hbs k).symm
  have hk : ∀ k, |(a k : ℝ) * (b k : ℝ)| ≤ 201 / 100 * M * 4 := fun k => by
    rw [abs_mul]; exact mul_le_mul (hW k) (hD k) (abs_nonneg _) (by positivity)
  have hu := uu_pos fmt; have huM := mul_pos hu hM
  have h3 : et fmt ≤ uu fmt * (25 * M) := by
    have h1 := B.eta
    have h2 := B.rho
    have e : uu fmt ^ 2 * M = uu fmt * (uu fmt * M) := by ring
    rw [e] at h1
    have h4 : uu fmt * (uu fmt * M) ≤ 1 / 1024 * (uu fmt * M) := mul_le_mul_of_nonneg_right h2 huM.le
    linarith only [h1, h4, huM]
  obtain ⟨q, hq, he⟩ := DotWordBounds.dot3_finite_error_sum fmt.interchange ha hb (P := 25 * M) (by positivity)
    (by linarith only [hk 0, hk 1, hk 2, hM]) h3 B.rho (by linarith only [B.linear, hM])
  refine ⟨q, val_of_value hq, ?_⟩
  rw [inner3]
  exact he

/-! ### The contract -/

/-- The computed distance along the line is almost optimal. -/
lemma line_opt {u M T R : ℝ} {W W' D Δ : E3} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) (hM : 0 < M)
    (hW : ‖W‖ ≤ 7 / 2 * M) (hWW : ‖W' - W‖ ≤ 36 / 10 * (u * M)) {η : ℝ} (hη : η ≤ u * M / 1000)
    (hR : |R - inner ℝ W' D| ≤ 3 * u * (1 + u) ^ 2 * ‖W'‖ * ‖D‖ + 2 * η)
    (hTD : ‖T • D - Δ‖ ≤ 57 / 5 * (u * M)) (hT : 0 ≤ T)
    (hunit : 20 * (u * M) ≤ ‖Δ‖ → |‖D‖ - 1| ≤ 6 * u) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ T) :
    ‖W - (min (max 0 R) T) • D‖ ≤ ‖W - t • D‖ + 119 / 2 * (u * M) := by
  have huM := mul_pos hu hM
  by_cases hl : 20 * (u * M) ≤ ‖Δ‖
  · have hD := hunit hl
    have hD1 := abs_le.mp hD
    have hDu : ‖D‖ ≤ 1001 / 1000 := by linarith only [hD1.2, hu1]
    have huM1 : u * M ≤ M / 10000 := by nlinarith only [hu1, hM]
    have hW' : ‖W'‖ ≤ 351 / 100 * M := by
      have := norm_le_insert' W' W; linarith only [this, hW, hWW, huM1, hM]
    have a1 : ‖W'‖ * ‖D‖ ≤ 351 / 100 * M * (1001 / 1000) :=
      mul_le_mul hW' hDu (norm_nonneg _) (by positivity)
    have a2 : 3 * u * (1 + u) ^ 2 ≤ 301 / 100 * u := by
      have : (1 + u) ^ 2 ≤ 301 / 300 := by nlinarith only [hu, hu1]
      nlinarith only [this, hu]
    have a3 : 3 * u * (1 + u) ^ 2 * (‖W'‖ * ‖D‖) ≤ 301 / 100 * u * (351 / 100 * M * (1001 / 1000)) :=
      mul_le_mul a2 a1 (by positivity) (by positivity)
    have a4 : |inner ℝ W' D - inner ℝ W D| ≤ 36 / 10 * (u * M) * (1001 / 1000) := by
      rw [← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hWW hDu (norm_nonneg _) (by positivity))
    have a5 : |R - inner ℝ W D| ≤ 15 * (u * M) := by
      have := abs_sub_le R (inner ℝ W' D) (inner ℝ W D)
      linarith only [this, a4, a3, hR, hη, huM]
    have h := project_long (W := W) (D := D) hu.le hu1 hD a5 hW h0 h1
    have e : min (max 0 R) T = max 0 (min R T) := by rw [max_min_distrib_left, max_eq_right hT]
    rw [e]
    -- (15 + 12.5 * 3.5) * 1.01 = 59.3375.
    linarith only [h, huM]
  · push Not at hl
    have a1 : T * ‖D‖ ≤ 32 * (u * M) := by
      have h2 := norm_le_insert' (T • D) Δ
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT] at h2
      linarith only [h2, hl, hTD, huM]
    have e : W - (min (max 0 R) T) • D = (W - t • D) + (t - min (max 0 R) T) • D := by module
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have a2 : |t - min (max 0 R) T| ≤ T := by
      have b1 : 0 ≤ min (max 0 R) T := le_min (le_max_left _ _) hT
      have b2 : min (max 0 R) T ≤ T := min_le_right _ _
      exact abs_le.mpr ⟨by linarith only [b2, h0], by linarith only [b1, h1]⟩
    have := mul_le_mul_of_nonneg_right a2 (norm_nonneg D)
    linarith only [this, a1, huM]

set_option maxHeartbeats 1000000 in
/-- The contract for one line segment. -/
theorem seg_rules {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word} {H : ℝ}
    (hh : ScaleOK fmt h2 H) {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {v : EReal}
    (hv : Val fmt.interchange cutoff v) (hv0 : 0 < v) {b : Z3 × Z3}
    (hb : queryBounds fmt.interchange sz h2 pos cutoff = .ok b)
    {x : Segment fmt.interchange} {id : Ty} {src : List (Z3 × SegEntry fmt.interchange Ty)}
    (he : SegEmits sz h2 x id src) :
    ObjRules src pos (.segment x) v
      (objCalls (segHit fmt.interchange pos cutoff) (visited fmt.interchange sz h2 pos cutoff b) src) := by
  refine ⟨objCalls_source, ?_⟩
  intro L hadm
  obtain ⟨-, i, hi, rfl⟩ := he
  obtain ⟨⟨P', hP'⟩, ⟨X, hX⟩⟩ := admissible_vals hadm
  obtain ⟨P, hP, hPL⟩ : ∃ P : Fin 3 → ℝ, (∀ k, Val fmt.interchange (pos k) (P k : EReal)) ∧ ∀ k, |P k| ≤ L :=
    ⟨P' 0, fun k => (hP' 0 k).1, fun k => (hP' 0 k).2⟩
  obtain ⟨A, hA, hAL⟩ : ∃ A : Fin 3 → ℝ, (∀ k, Val fmt.interchange (x 0 k) (A k : EReal)) ∧ ∀ k, |A k| ≤ L :=
    ⟨X 0, fun k => (hX 0 k).1, fun k => (hX 0 k).2⟩
  obtain ⟨C, hC, hCL⟩ : ∃ C : Fin 3 → ℝ, (∀ k, Val fmt.interchange (x 1 k) (C k : EReal)) ∧ ∀ k, |C k| ≤ L :=
    ⟨X 1, fun k => (hX 1 k).1, fun k => (hX 1 k).2⟩
  have hL := hadm.1
  obtain ⟨hB1, hB2, -, hB0⟩ := big_facts fmt hL
  have B := big_budget (fmt := fmt) hL hadm.2.1
  have hBc := lim_le_cc fmt (big_lt hadm.2.1)
  have hu := uu_pos fmt; have het := et_pos fmt; have hm := mm_pos fmt; have hr := rt_pos fmt
  have hu1 : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  obtain ⟨M, hM⟩ : ∃ M, M = big fmt L := ⟨_, rfl⟩
  have huMm := u_big_le fmt hL
  rw [← hM] at hB1 hB2 hB0 B hBc huMm
  have huM : 0 < uu fmt * M := mul_pos hu hB0
  have huM1 : uu fmt * M ≤ M / 10000 := by nlinarith only [hu1, hB0]
  have hru : 1000 * rt fmt ≤ uu fmt * M := (k2 fmt).trans (mul_le_mul_of_nonneg_left hB2 hu.le)
  have hηr := (rt_small fmt).2
  have hηM : et fmt ≤ uu fmt * M / 1000000 := by linarith only [hru, hηr]
  -- the line
  obtain ⟨T, D, hd⟩ := ray_direction B hBc hB2 sz h2 hA hC (fun k => (hAL k).trans hB1) (fun k => (hCL k).trans hB1)
  have hΔ : ∀ k, |C k - A k| ≤ 2 * M := fun k => by
    have a := abs_le.mp ((hAL k).trans hB1); have c := abs_le.mp ((hCL k).trans hB1)
    exact abs_le.mpr ⟨by linarith only [a.2, c.1], by linarith only [a.1, c.2]⟩
  have hTDk : ∀ k, |T * D k| ≤ 201 / 100 * M := fun k => by
    have a := abs_le.mp (hd.prod k); have c := abs_le.mp (hΔ k)
    have e : (WithLp.toLp 2 fun k => C k - A k : E3) k = C k - A k := rfl
    rw [e] at a
    exact abs_le.mpr ⟨by linarith only [a.1, c.1, huM1, hB0], by linarith only [a.2, c.2, huM1, hB0]⟩
  obtain ⟨q0, hq0, hline⟩ := line_ok hB0 hBc hs hh hA (fun k => (hAL k).trans hB1) hd hTDk
  have hi' := clampCell_ok (x := (Ray.of fmt.interchange sz h2 (x 0) (x 1)).q0) hs hq0
  rw [hi'] at hi
  obtain rfl := Except.ok.inj hi
  -- the projection
  have hWe : ∀ k, ∃ w : ℝ, Val fmt.interchange (vsub fmt.interchange pos (x 0) k) (w : EReal) ∧
      |w - (P k - A k)| ≤ 201 / 100 * (uu fmt * M) := by
    intro k
    have a := abs_le.mp ((hAL k).trans hB1); have c := abs_le.mp ((hPL k).trans hB1)
    have h3 : |P k - A k| ≤ 2 * M := abs_le.mpr ⟨by linarith only [a.2, c.1], by linarith only [a.1, c.2]⟩
    obtain ⟨y, hy, -, hye⟩ := rnd_err (F := fmt.interchange.format) (x := P k - A k) (by linarith only [B.linear, h3, hB0])
    refine ⟨y, hy ▸ sub_val (hP k) (hA k), ?_⟩
    have := mul_le_mul_of_nonneg_left h3 hu.le
    linarith only [this, hye, hηM, huM]
  choose W' hW'v hW'e using hWe
  have hWk : ∀ k, |P k - A k| ≤ 2 * M := fun k => by
    have a := abs_le.mp ((hAL k).trans hB1); have c := abs_le.mp ((hPL k).trans hB1)
    exact abs_le.mpr ⟨by linarith only [a.2, c.1], by linarith only [a.1, c.2]⟩
  have hW'M : ∀ k, |W' k| ≤ 201 / 100 * M := fun k => by
    have a := abs_le.mp (hW'e k); have c := abs_le.mp (hWk k)
    exact abs_le.mpr ⟨by linarith only [a.1, c.1, huM1, hB0], by linarith only [a.2, c.2, huM1, hB0]⟩
  obtain ⟨R, hRv, hRe⟩ := dot_value B hB0 hW'v hd.dir hW'M hd.dir4
  -- the entry that owns the projection
  have hbox := clampCell_box hs hi'
  obtain ⟨m, hwalk⟩ := Walk.start hline
  obtain ⟨-, hown⟩ := walk_owner hline id (x 0) (max 0 R) ((sz 0 + sz 1 + sz 2).toNat + 1) _ _ _ 0 m hwalk
    (zero_val (I := fmt.interchange)) (by
      have hw := fun k => toWall_le (r := Ray.of fmt.interchange sz h2 (x 0) (x 1)) hbox k
      have h0 : toWall (Ray.of fmt.interchange sz h2 (x 0) (x 1)) _ 0 ≤ sz 0 := hw 0
      have h1 : toWall (Ray.of fmt.interchange sz h2 (x 0) (x 1)) _ 1 ≤ sz 1 := hw 1
      have h2 : toWall (Ray.of fmt.interchange sz h2 (x 0) (x 1)) _ 2 ≤ sz 2 := hw 2
      have b0 := hbox 0; have b1 := hbox 1; have b2 := hbox 2
      push_cast
      show toWall _ _ 0 + toWall _ _ 1 + toWall _ _ 2 < _
      have : ((sz 0 + sz 1 + sz 2).toNat : ℤ) = sz 0 + sz 1 + sz 2 := Int.toNat_of_nonneg (by omega)
      rw [this]
      exact lt_of_le_of_lt (add_le_add (add_le_add h0 h1) h2) (by omega))
  obtain ⟨pre, ⟨c, e⟩, post, hsplit, hpre, hpost, -, hp0, hdH, ⟨lo, hi, last, hacc, hmin⟩, hnear⟩ := hown (le_max_left _ _)
  have hsplit' : ddaCells (Ray.of fmt.interchange sz h2 (x 0) (x 1)) id (x 0) ((sz 0 + sz 1 + sz 2).toNat + 1)
      (fun k => cellOf (sz k) (clampR fmt (sz k) (q0 k)))
      ((Ray.of fmt.interchange sz h2 (x 0) (x 1)).tMax fmt.interchange fun k => cellOf (sz k) (clampR fmt (sz k) (q0 k)))
      (zero fmt.interchange) = pre ++ (c, e) :: post := hsplit
  have hsame : ∀ y ∈ pre ++ (c, e) :: post, y.2.p0 = x 0 ∧ y.2.dHat = (Ray.of fmt.interchange sz h2 (x 0) (x 1)).dHat := by
    rw [← hsplit']
    exact fun y hy => (ddaCells_same _ _ _ _ _ _ _ y hy).2
  have hdot : ∀ y ∈ pre ++ (c, e) :: post, Val fmt.interchange
      (dot3 fmt.interchange (vsub fmt.interchange pos y.2.p0) y.2.dHat) (R : EReal) := fun y hy => by
    rw [(hsame y hy).1, (hsame y hy).2]; exact hRv
  rw [hsplit', objCalls_owner (segHit fmt.interchange pos cutoff) _
    (fun y hy => segHit_reject (hdot y (by simp [hy])) (hpre y hy))
    (fun y hy => segHit_reject (hdot y (by simp [hy])) (hpost y hy))]
  have hhit := segHit_accept (pos := pos) (cutoff := cutoff) (i := c) (hdot (c, e) (by simp)) hacc
  have htv := segT_val hacc.1 (hdot (c, e) (by simp))
  rw [hmin] at htv
  dsimp only at hp0 hdH hnear htv
  obtain ⟨t, ht⟩ : ∃ t, t = min (max 0 R) T := ⟨_, rfl⟩
  rw [← ht] at htv hnear
  have hT0 := hd.len0
  have ht0 : 0 ≤ t := ht ▸ le_min (le_max_left _ _) hT0
  have htT : t ≤ T := ht ▸ min_le_right _ _
  -- `sep`
  have htD : ∀ k, |t * D k| ≤ 201 / 100 * M := fun k => by
    refine le_trans ?_ (hTDk k)
    rw [abs_mul, abs_mul, abs_of_nonneg ht0, abs_of_nonneg hT0]
    exact mul_le_mul_of_nonneg_right htT (abs_nonneg _)
  have hsep : ∀ k, ∃ s : ℝ, Val fmt.interchange (segSep pos e k) (s : EReal) ∧
      |s - (t * D k - (P k - A k))| ≤ 83 / 10 * (uu fmt * M) ∧ |s| ≤ 41 / 10 * M := by
    intro k
    obtain ⟨y, hy, -, hye⟩ := rnd_err (F := fmt.interchange.format) (x := t * D k)
      (by linarith only [B.linear, htD k, hB0])
    have h3 := mul_le_mul_of_nonneg_left (htD k) hu.le
    have a1 := abs_le.mp hye; have a2 := abs_le.mp (htD k); have a3 := abs_le.mp (hW'e k); have a4 := abs_le.mp (hWk k)
    have h4 : |y - W' k| ≤ 402 / 100 * M := abs_le.mpr
      ⟨by linarith only [a1.1, a2.1, a3.2, a4.2, h3, hηM, huM1, hB0], by linarith only [a1.2, a2.2, a3.1, a4.1, h3, hηM, huM1, hB0]⟩
    obtain ⟨s, hs', -, hse⟩ := rnd_err (F := fmt.interchange.format) (x := y - W' k)
      (by linarith only [B.linear, h4, hB0])
    have h5 := mul_le_mul_of_nonneg_left h4 hu.le
    have a5 := abs_le.mp hse; have a6 := abs_le.mp h4
    refine ⟨s, ?_, ?_, ?_⟩
    · rw [← hs']
      unfold segSep
      rw [hdH, hp0]
      exact sub_val (hy ▸ mul_val htv (hd.dir k)) (hW'v k)
    · exact abs_le.mpr ⟨by linarith only [a1.1, a3.2, a5.1, h3, h5, hηM, huM], by linarith only [a1.2, a3.1, a5.2, h3, h5, hηM, huM]⟩
    · exact abs_le.mpr ⟨by linarith only [a5.1, a6.1, h5, hηM, huM1, hB0], by linarith only [a5.2, a6.2, h5, hηM, huM1, hB0]⟩
  choose s hsv hse hsM using hsep
  obtain ⟨q, hqv, hqn, hqe⟩ := dot_norm B hsv (by positivity) hsM (by linarith only [hB0])
  -- vectors
  obtain ⟨Av, hAv⟩ : ∃ Av : E3, Av = WithLp.toLp 2 A := ⟨_, rfl⟩
  obtain ⟨Pv, hPv⟩ : ∃ Pv : E3, Pv = WithLp.toLp 2 P := ⟨_, rfl⟩
  obtain ⟨Dv, hDv⟩ : ∃ Dv : E3, Dv = WithLp.toLp 2 D := ⟨_, rfl⟩
  obtain ⟨Sv, hSv⟩ : ∃ Sv : E3, Sv = WithLp.toLp 2 s := ⟨_, rfl⟩
  have hdA : decodeVec fmt.interchange (x 0) = Av := by rw [decodeVec_val hA, hAv]
  have hdP : decodeVec fmt.interchange pos = Pv := by rw [decodeVec_val hP, hPv]
  have hdC : decodeVec fmt.interchange (x 1) = Av + WithLp.toLp 2 (fun k => C k - A k) := by
    rw [decodeVec_val hC, hAv]; ext k; show C k = A k + (C k - A k); ring
  obtain ⟨Δ, hΔv⟩ : ∃ Δ : E3, Δ = WithLp.toLp 2 (fun k => C k - A k) := ⟨_, rfl⟩
  rw [← hΔv] at hdC
  obtain ⟨hpar1, hpar2⟩ := segment_param hdA hdC
  rw [add_sub_cancel_left] at hpar1 hpar2
  have hTDv : ‖T • Dv - Δ‖ ≤ 57 / 5 * (uu fmt * M) := by
    have := norm_le_of_coords (x := T • Dv - Δ) (a := 13 / 2 * (uu fmt * M)) (by positivity) (fun k => by
      rw [hDv, hΔv]; exact hd.prod k)
    linarith only [this, huM]
  have hopt : ∀ t' : ℝ, 0 ≤ t' → t' ≤ T →
      ‖(Pv - Av) - t • Dv‖ ≤ ‖(Pv - Av) - t' • Dv‖ + 119 / 2 * (uu fmt * M) := by
    intro t' h0 h1
    rw [ht]
    refine line_opt (W' := WithLp.toLp 2 W') (Δ := Δ) (η := et fmt) hu hu1 hB0 ?_ ?_ (by linarith only [hηM, huM]) (by rw [hDv]; exact hRe)
      hTDv hT0 (by rw [hΔv, hDv]; exact hd.unit) h0 h1
    · have := norm_le_of_coords (x := Pv - Av) (a := 2 * M) (by positivity) (fun k => by rw [hPv, hAv]; exact hWk k)
      linarith only [this]
    · have := norm_le_of_coords (x := WithLp.toLp 2 W' - (Pv - Av)) (a := 201 / 100 * (uu fmt * M)) (by positivity)
        (fun k => by rw [hPv, hAv]; exact hW'e k)
      linarith only [this, huM]
  have hsepv : ‖Sv - (t • Dv - (Pv - Av))‖ ≤ 73 / 5 * (uu fmt * M) := by
    have := norm_le_of_coords (x := Sv - (t • Dv - (Pv - Av))) (a := 83 / 10 * (uu fmt * M)) (by positivity)
      (fun k => by rw [hSv, hDv, hPv, hAv]; exact hse k)
    linarith only [this, huM]
  -- the point of the line, and a point of the segment close to it
  obtain ⟨σ, hσ0, hσ1, hσt⟩ : ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ σ * T = t := by
    rcases hT0.eq_or_lt with h0 | h0
    · exact ⟨0, le_rfl, zero_le_one, by rw [zero_mul]; linarith only [ht0, htT, h0]⟩
    · exact ⟨t / T, div_nonneg ht0 hT0, (div_le_one h0).mpr htT, by field_simp⟩
  have hfol := follow (A := Av) hTDv hσ0 hσ1
  rw [hσt] at hfol
  have hmem := hpar1 σ hσ0 hσ1
  obtain ⟨d, hddef⟩ : ∃ d, d = distance fmt.interchange (.point pos) (.segment x) := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := hddef ▸ distance_nonneg _ _ _
  have hdL : d ≤ 7 / 2 * L := hddef ▸ distance_bound hadm
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = ‖(Pv - Av) - t • Dv‖ := ⟨_, rfl⟩
  have hφ0 : 0 ≤ φ := hφ ▸ norm_nonneg _
  -- Projection and endpoint errors cost at most (59.5 + 11.4) * u*M.
  -- Together with the 56 * u*M in visited_of_near this stays below 128 * u*M.
  have hφu : φ ≤ d + 71 * (uu fmt * M) := by
    obtain ⟨b', hb', hbd⟩ := closest_point pos (.segment x)
    obtain ⟨σ', h0, h1, rfl⟩ := hpar2 b' hb'
    have a1 := hopt (σ' * T) (mul_nonneg h0 hT0) (mul_le_of_le_one_left hT0 h1)
    have a2 := follow (A := Av) hTDv h0 h1
    have e1 : (Pv - Av) - (σ' * T) • Dv = (Pv - (Av + σ' • Δ)) - ((Av + (σ' * T) • Dv) - (Av + σ' • Δ)) := by abel
    have a3 := norm_sub_le (Pv - (Av + σ' • Δ)) ((Av + (σ' * T) • Dv) - (Av + σ' • Δ))
    rw [← e1, norm_sub_rev Pv] at a3
    rw [hdP, ← hddef] at hbd
    rw [← hbd, ] at a3
    rw [← hφ] at a1
    linarith only [a1, a2, a3, huM]
  have hφl : d ≤ φ + 12 * (uu fmt * M) := by
    have a1 := distance_le_point (pos := pos) hmem
    rw [hdP, ← hddef] at a1
    have e1 : Av + σ • Δ - Pv = -((Pv - Av) - t • Dv) - ((Av + t • Dv) - (Av + σ • Δ)) := by abel
    have a3 := norm_sub_le (-((Pv - Av) - t • Dv)) ((Av + t • Dv) - (Av + σ • Δ))
    rw [← e1, norm_neg, ← hφ] at a3
    linarith only [a1, a3, hfol, huM]
  have hSn : |‖Sv‖ - φ| ≤ 73 / 5 * (uu fmt * M) := by
    have := (abs_norm_sub_norm_le Sv (t • Dv - (Pv - Av))).trans hsepv
    rwa [norm_sub_rev (t • Dv), ← hφ] at this
  have hSn' := abs_le.mp hSn
  rw [← hSv] at hqe
  have hqe' := abs_le.mp hqe
  have h2un : 2 * uu fmt * ‖Sv‖ ≤ 15 * (uu fmt * M) := by
    have h1 := norm_le_of_coords (x := Sv) (a := 41 / 10 * M) (by positivity) (by rw [hSv]; exact hsM)
    have := mul_le_mul_of_nonneg_left h1 hu.le
    linarith only [this, huM]
  have hE := margin_eq fmt L
  have huL : 0 ≤ uu fmt * L := mul_nonneg hu.le hL
  refine rules_one hadm hv hv0 hhit hqv hqn hsv ?_ ?_ ?_ ?_
  · rw [← hddef, ← hM]
    exact abs_le.mpr ⟨by linarith only [hqe'.1, hSn'.1, hφl, h2un, hru, huM, hm], by linarith only [hqe'.2, hSn'.2, hφu, h2un, hru, huM, hm]⟩
  · rw [← hddef, ← hSv, hE]
    exact abs_le.mpr ⟨by linarith only [hSn'.1, hφl, huMm, huL, hm], by linarith only [hSn'.2, hφu, huMm, huL, hm]⟩
  · refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
    rw [dist_eq_norm, hdP, ← hSv, hE]
    have e1 : Pv + Sv - (Av + σ • Δ) = (Sv - (t • Dv - (Pv - Av))) + ((Av + t • Dv) - (Av + σ • Δ)) := by abel
    rw [e1]
    have := norm_add_le (Sv - (t • Dv - (Pv - Av))) ((Av + t • Dv) - (Av + σ • Δ))
    linarith only [this, hsepv, hfol, huMm, huL, hm]
  · intro h
    rw [← hddef] at h
    have hbc : InBox sz c := by
      obtain ⟨_, -, -, -, h5, -⟩ := dda_ok (Ray.of fmt.interchange sz h2 (x 0) (x 1)) id (x 0) (h2 := h2)
        ((sz 0 + sz 1 + sz 2).toNat + 1) (fun k => cellOf (sz k) (clampR fmt (sz k) (q0 k)))
        ((Ray.of fmt.interchange sz h2 (x 0) (x 1)).tMax fmt.interchange fun k => cellOf (sz k) (clampR fmt (sz k) (q0 k)))
        (zero fmt.interchange) ⟨Array.replicate (sz 0 * sz 1 * sz 2).toNat Cell.empty, sz, h2⟩ []
        (by
          have b0 := hbox 0; have b1 := hbox 1; have b2 := hbox 2
          have hpos : 0 ≤ sz 0 * sz 1 * sz 2 := mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
          refine ⟨by simp [Int.toNat_of_nonneg hpos], fun li hl hl' => ?_⟩
          simp only [Array.size_replicate] at hl'
          exact ⟨Cell.empty, by rw [Array.getElem?_replicate, if_pos (by omega)], by simpa [entriesAt] using Cell.good_empty⟩)
        rfl rfl hbox (wallInf_start _ _) (by
          have h0 : toWall (Ray.of fmt.interchange sz h2 (x 0) (x 1)) _ 0 ≤ sz 0 := toWall_le hbox 0
          have h1 : toWall (Ray.of fmt.interchange sz h2 (x 0) (x 1)) _ 1 ≤ sz 1 := toWall_le hbox 1
          have h2 : toWall (Ray.of fmt.interchange sz h2 (x 0) (x 1)) _ 2 ≤ sz 2 := toWall_le hbox 2
          have b0 := hbox 0; have b1 := hbox 1; have b2 := hbox 2
          push_cast
          have : ((sz 0 + sz 1 + sz 2).toNat : ℤ) = sz 0 + sz 1 + sz 2 := Int.toNat_of_nonneg (by omega)
          rw [this]
          exact lt_of_le_of_lt (add_le_add (add_le_add h0 h1) h2) (by omega))
      exact h5 (c, e) (by rw [hsplit']; simp)
    have hzpos : ∀ k, linePos (Ray.of fmt.interchange sz h2 (x 0) (x 1)) (fun k => |D k| * H) (fun k => A k * H) t k =
        (A k + t * D k) * H := by
      intro k
      unfold linePos
      dsimp only
      cases hbk : (Ray.of fmt.interchange sz h2 (x 0) (x 1)).back k with
      | true => rw [if_pos rfl, abs_of_nonpos (hd.back k hbk)]; ring
      | false => rw [if_neg (by simp), abs_of_nonneg (hd.front k hbk)]; ring
    refine visited_of_near hs hh (Z := fun k => A k + t * D k) (L := M) (D := φ) (ε := slack fmt (M * H))
      hP (fun k => (hPL k).trans hB1) hBc hB2 hv hbc (fun k => ?_) ?_ le_rfl hφ0
      (by linarith only [hφu, hdL, hB1, huM1, hB0]) ?_ ?_ hb
    · have := hnear k; rw [hzpos k] at this; exact this
    · unfold slack; have := hh.pos; positivity
    · rw [hφ, norm_sq3, hPv, hAv, hDv]
      have e1 : ∀ k, ((WithLp.toLp 2 P : E3) - WithLp.toLp 2 A - t • WithLp.toLp 2 D) k ^ 2 = (P k - (A k + t * D k)) ^ 2 := fun k => by
        show (P k - A k - t * D k) ^ 2 = _; ring
      rw [e1, e1, e1]
    · refine le_trans (EReal.coe_le_coe_iff.mpr ?_) h.le
      rw [hM] at hφu ⊢
      exact visit_budget hL hφu
end CellLists
