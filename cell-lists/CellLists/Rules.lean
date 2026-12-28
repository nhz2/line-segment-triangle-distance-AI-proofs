import CellLists.Contract
import DistanceAccuracy.FmaSwapFinal
import DistanceAccuracy.FmaSwapEvaluation

/-! From error bounds for one entry to the contract for its object. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

variable {fmt : DistanceAccuracy.Format}

/-! ### The constructor -/

lemma new_spec {I : Interchange} [I.Valid] {E : Type} {sz : Z3} {h : I.Word} {g : Grid I E}
    (hn : Grid.new I sz h = .ok g) :
    g.size = sz ∧ g.h2 = mul I (ofInt I 2) (inv I h) ∧ g.Holds [] := by
  unfold Grid.new Grid.allocate at hn
  dsimp only at hn
  split_ifs at hn with h0 hm h1 h2 h3 h4 h5 h6
  have hn := (Except.ok.inj hn).symm
  subst hn
  refine ⟨rfl, rfl, ?_, ?_⟩
  · have : 0 ≤ sz 0 * sz 1 * sz 2 := mul_nonneg (mul_nonneg h0.1 h0.2.1) h0.2.2
    simp [Int.toNat_of_nonneg this]
  · intro li hl hl'
    simp only [Array.size_replicate] at hl'
    exact ⟨Cell.empty, by rw [Array.getElem?_replicate, if_pos (by omega)], by simpa [entriesAt] using Cell.good_empty⟩

/-- The constructor checks the number of cells along each axis. -/
lemma new_size {E : Type} {sz : Z3} {h : fmt.interchange.Word} {g : Grid fmt.interchange E}
    (hn : Grid.new fmt.interchange sz h = .ok g) (k : Fin 3) : sz k ≤ maxint fmt := by
  unfold Grid.new Grid.allocate at hn
  dsimp only at hn
  split_ifs at hn with h0 hm
  rw [maxint_eq]; exact hm k

/-- Both checked products and the outer array's byte limit hold on every
successful construction, including grids with a zero dimension. -/
lemma new_counts {I : Interchange} [I.Valid] {E : Type} {sz : Z3} {h : I.Word} {g : Grid I E}
    (hn : Grid.new I sz h = .ok g) :
    sz 0 * sz 1 < 2 ^ 63 ∧ sz 0 * sz 1 * sz 2 < 2 ^ 59 := by
  unfold Grid.new Grid.allocate at hn
  dsimp only at hn
  split_ifs at hn
  constructor <;> omega

/-- The constructor only throws an `ArgumentError` or an `OverflowError`. -/
lemma new_error {I : Interchange} [I.Valid] {E : Type} {sz : Z3} {h : I.Word} {e : Err}
    (hn : Grid.new (E := E) I sz h = .error e) : e = .argument ∨ e = .overflow := by
  unfold Grid.new Grid.allocate at hn
  dsimp only at hn
  split_ifs at hn <;> simp_all

/-- The largest grid spacing is at most `floatmax(F)^(1/4)/4`. -/
lemma ScaleOK.of_spacing {w : fmt.interchange.Word} {h : ℝ} (hw : Val fmt.interchange w (h : EReal))
    (h1 : fourthRoot fmt.interchange.format.minNormal ≤ h) (h2 : h ≤ cc fmt) :
    ∃ H, ScaleOK fmt (mul fmt.interchange (ofInt fmt.interchange 2) (inv fmt.interchange w)) H := by
  have hm := mm_pos fmt; have hc := cc_pos fmt; have hc1 := cc_ge fmt
  have hh : 0 < h := lt_of_lt_of_le hm h1
  have hmc : 1 ≤ 4 * (cc fmt * mm fmt) := by
    have h3 : 1 ≤ 4 * (cc fmt * fmt.rootLower) := by
      cases fmt <;> norm_num [cc, DistanceAccuracy.Format.coordinateCeiling, DistanceAccuracy.Format.rootLower]
    have := mul_le_mul_of_nonneg_left (rootLower_le_mm fmt) hc.le
    linarith
  have hinv1 : 1 / h ≤ 4 * cc fmt := by
    rw [div_le_iff₀ hh]
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 4 * cc fmt)
    linarith
  have hinv2 : 1 ≤ cc fmt * (1 / h) := by
    rw [mul_one_div, le_div_iff₀ hh]; linarith
  have hinv0 : 0 < 1 / h := by positivity
  have hu := uu_pos fmt; have hu1 : uu fmt ≤ 1 / 1000 := (uu_le fmt).trans (by norm_num)
  have het := et_pos fmt
  have hη : cc fmt * et fmt ≤ 1 / 1000 := by
    have := k1 fmt; have := mm_le_one fmt
    have : uu fmt ^ 2 * (mm fmt / 64) ≤ 1 := by
      have : uu fmt ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (uu fmt)]
    nlinarith
  have hη1 : et fmt ≤ 1 / 1000 := (rt_small fmt).2.trans (by linarith [(rt_small fmt).1])
  have hcsq : cc fmt ≤ cc fmt ^ 2 := by nlinarith
  obtain ⟨r, hr, hr0, hr1, hr2⟩ := round_up fmt hinv0.le (by nlinarith)
  have hi : Val fmt.interchange (inv fmt.interchange w) (r : EReal) := by
    rw [← hr]; exact div_val (one_val fmt) hw hh.ne'
  have hr3 : r ≤ 5 * cc fmt := by nlinarith
  obtain ⟨H, hH, hH0, hH1, hH2⟩ := round_up fmt (x := ((2 : ℤ) : ℝ) * r) (by positivity)
    (by push_cast; nlinarith)
  have h2v := int_val fmt (n := 2) (by cases fmt <;> norm_num [maxint])
  refine ⟨H, hH ▸ mul_val h2v hi, ?_, ?_⟩
  · push_cast at hH2
    have a1 : cc fmt * r ≥ 1 - 1 / 100 := by
      have := mul_le_mul_of_nonneg_left hr2 hc.le
      nlinarith
    have := mul_le_mul_of_nonneg_left hH2 hc.le
    nlinarith
  · push_cast at hH1; nlinarith

/-! ### The cell of a point -/

lemma near_cell {n : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) {y w ε : ℝ} (hy : |y - w| ≤ ε) :
    (0 ≤ cellOf n (clampR fmt n y) ∧ cellOf n (clampR fmt n y) < n) ∧
    (cellOf n (clampR fmt n y) = 0 ∨ (face n (cellOf n (clampR fmt n y)) : ℝ) ≤ w + ε) ∧
    (cellOf n (clampR fmt n y) = n - 1 ∨ w - ε ≤ (face n (cellOf n (clampR fmt n y)) : ℝ) + 2) := by
  have hb := clampR_bounds (fmt := fmt) h1 h y
  have hsp := hiR_spec (fmt := fmt) h1 h
  have hr1 := cellOf_nonneg hb.1; have hr2 := cellOf_lt_size hb.2.2
  have hf := face_cellOf_le n (clampR fmt n y); have hf' := lt_face_cellOf n (clampR fmt n y)
  have hy' := abs_le.mp hy
  refine ⟨⟨hr1, hr2⟩, ?_, ?_⟩
  · rcases le_or_gt (clampR fmt n y) y with hc | hc
    · right; linarith
    · left
      have : clampR fmt n y = -n := by
        unfold clampR at hc ⊢
        rcases max_cases (-(n : ℝ)) (min y (hiR fmt n)) with ⟨h4, -⟩ | ⟨h4, -⟩
        · exact h4
        · rw [h4] at hc; exact absurd (min_le_left y (hiR fmt n)) (not_le.mpr hc)
      have h3 : cellOf n (clampR fmt n y) < 1 := by
        rw [cellOf_lt, this]; unfold face; push_cast; linarith
      omega
  · rcases le_or_gt y (clampR fmt n y) with hc | hc
    · right; linarith
    · left
      have : hiR fmt n ≤ clampR fmt n y := by
        unfold clampR at hc ⊢
        have h5 := lt_of_le_of_lt (le_max_right _ _) hc
        apply le_max_of_le_right
        rcases min_cases y (hiR fmt n) with ⟨h4, -⟩ | ⟨h4, -⟩
        · rw [h4] at h5; exact absurd h5 (lt_irrefl _)
        · rw [h4]
      have h3 : n - 1 ≤ cellOf n (clampR fmt n y) := by
        rw [le_cellOf]; unfold face; push_cast; linarith [hsp.2.2.1]
      omega

lemma clampCell_box {sz i : Z3} (hs : SizeOK fmt sz) {x : Vec3 fmt.interchange}
    (h : round2grid fmt.interchange (clampGrid fmt.interchange sz x) sz = .ok i) : InBox sz i := by
  intro k
  obtain ⟨y, hy, hi⟩ := round2grid_some h k
  have hn : isNaN fmt.interchange (x k) = false := by
    by_contra hn
    have := clamp_nan (lo := gridLo fmt.interchange (sz k)) (hi := gridHi fmt.interchange (sz k))
      (Bool.eq_true_of_not_eq_false hn)
    have h1 := hy.not_nan
    rw [clampGrid, this] at h1
    exact hn h1
  obtain ⟨v, hv⟩ := val_of_not_nan hn
  obtain ⟨z, hz, h1, h2⟩ := clampGrid_top hs hv
  have := EReal.coe_eq_coe_iff.mp (hy.unique hz)
  subst this
  rw [hi]
  exact ⟨cellOf_nonneg h1, cellOf_lt_size h2⟩

/-- The cell of finite coordinates. -/
lemma clampCell_ok {sz : Z3} (hs : SizeOK fmt sz) {x : Vec3 fmt.interchange} {y : Fin 3 → ℝ}
    (h : ∀ k, Val fmt.interchange (x k) (y k : EReal)) :
    round2grid fmt.interchange (clampGrid fmt.interchange sz x) sz =
      .ok fun k => cellOf (sz k) (clampR fmt (sz k) (y k)) :=
  round2grid_ok hs (fun k => clampGrid_val hs (h k)) fun k =>
    ⟨(clampR_bounds (hs k).1 (hs k).2 _).1, (clampR_bounds (hs k).1 (hs k).2 _).2.2.le⟩

lemma positive_of {E : Type} {g : Grid fmt.interchange E} (hs : SizeOK fmt g.size) : g.positive :=
  ⟨by linarith [(hs 0).1], by linarith [(hs 1).1], by linarith [(hs 2).1]⟩

/-! ### Distances -/

lemma admissible_vals {x y : Simplex fmt.interchange} {L : ℝ} (h : admissible fmt.interchange x y L) :
    (∃ X : Fin 3 → Fin 3 → ℝ, ∀ j k, Val fmt.interchange (vertices fmt.interchange x j k) (X j k : EReal) ∧ |X j k| ≤ L) ∧
    (∃ Y : Fin 3 → Fin 3 → ℝ, ∀ j k, Val fmt.interchange (vertices fmt.interchange y j k) (Y j k : EReal) ∧ |Y j k| ≤ L) := by
  constructor
  · choose X hX using h.2.2.1
    exact ⟨X, fun j k => ⟨val_iff_decode.mpr (hX j k).1, (hX j k).2⟩⟩
  · choose Y hY using h.2.2.2
    exact ⟨Y, fun j k => ⟨val_iff_decode.mpr (hY j k).1, (hY j k).2⟩⟩

lemma carrier_point (I : Interchange) (p : Vec3 I) : carrier I (.point p) = {decodeVec I p} := by
  show convexHull ℝ (Set.range (fun _ : Fin 3 => decodeVec I p)) = _
  rw [Set.range_const, convexHull_singleton]

lemma distance_le_point {pos : Vec3 fmt.interchange} {x : Simplex fmt.interchange} {b : E3}
    (hb : b ∈ carrier fmt.interchange x) :
    distance fmt.interchange (.point pos) x ≤ ‖b - decodeVec fmt.interchange pos‖ :=
  distance_le _ (by rw [carrier_point]; rfl) hb

lemma closest_point (pos : Vec3 fmt.interchange) (x : Simplex fmt.interchange) :
    ∃ b ∈ carrier fmt.interchange x,
      distance fmt.interchange (.point pos) x = ‖b - decodeVec fmt.interchange pos‖ := by
  obtain ⟨a, ha, b, hb, h⟩ := closest_pair fmt.interchange (.point pos) x
  rw [carrier_point] at ha
  rw [Set.mem_singleton_iff] at ha
  subst ha
  exact ⟨b, hb, h⟩

lemma distance_bound {pos : Vec3 fmt.interchange} {x : Simplex fmt.interchange} {L : ℝ}
    (h : admissible fmt.interchange (.point pos) x L) :
    distance fmt.interchange (.point pos) x ≤ 7 / 2 * L := by
  obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := admissible_vals h
  refine (distance_le_point (vertex_mem fmt.interchange x 0)).trans ?_
  rw [decodeVec_val (fun k => (hY 0 k).1), decodeVec_val (w := pos) (fun k => (hX 0 k).1)]
  have := norm_le_of_coords (x := WithLp.toLp 2 (Y 0) - WithLp.toLp 2 (X 0)) (a := 2 * L)
    (by linarith [h.1]) (fun k => by
      have a := abs_le.mp (hX 0 k).2; have b := abs_le.mp (hY 0 k).2
      show |Y 0 k - X 0 k| ≤ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
  linarith

lemma big_facts (fmt : DistanceAccuracy.Format) {L : ℝ} (hL : 0 ≤ L) :
    L ≤ big fmt L ∧ mm fmt / 64 ≤ big fmt L ∧ big fmt L ≤ L + mm fmt / 64 ∧ 0 < big fmt L := by
  have hm := mm_pos fmt
  refine ⟨le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith), ?_⟩
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- The extra scale used to control underflow is paid for by the absolute
term in the margin, even when the largest input coordinate is zero. -/
lemma u_big_le (fmt : DistanceAccuracy.Format) {L : ℝ} (hL : 0 ≤ L) :
    uu fmt * big fmt L ≤ uu fmt * L + mm fmt / 640000 := by
  have hu : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  have h := mul_le_mul_of_nonneg_left (big_facts fmt hL).2.2.1 (uu_pos fmt).le
  linarith only [h, mul_le_mul_of_nonneg_right hu (mm_pos fmt).le]

lemma big_lt {L : ℝ} (h : L < fourthRoot fmt.interchange.format.maxFinite / 4) :
    big fmt L < fourthRoot fmt.interchange.format.maxFinite / 4 :=
  max_lt h (by rw [mm_eq]; exact fmt.small_scale_admissible)

lemma big_budget {L : ℝ} (hL : 0 ≤ L) (h : L < fourthRoot fmt.interchange.format.maxFinite / 4) :
    FmaSwapEvaluation.Budget fmt.interchange (big fmt L) :=
  FmaSwapEvaluation.format_budget fmt (big_facts fmt hL).2.2.2.le (big_lt h)
    (by rw [← mm_eq]; exact (big_facts fmt hL).2.1)

/-- `sqrt(dot3(sep, sep))` is close to the exact norm. -/
lemma dot_norm {L K : ℝ} (B : FmaSwapEvaluation.Budget fmt.interchange L) {w : Vec3 fmt.interchange}
    {s : Fin 3 → ℝ} (hw : ∀ k, Val fmt.interchange (w k) (s k : EReal)) (hK : 0 ≤ K)
    (hs : ∀ k, |s k| ≤ K) (hKL : K ≤ 8 * L) :
    ∃ q : ℝ, Val fmt.interchange (dot3 fmt.interchange w w) (q : EReal) ∧ 0 ≤ q ∧
      |Real.sqrt q - ‖(WithLp.toLp 2 s : E3)‖| ≤
        2 * uu fmt * ‖(WithLp.toLp 2 s : E3)‖ + 2 * rt fmt := by
  choose r hr hrs using fun k => value_of_val (hw k)
  obtain rfl : s = fun k => (r k : ℝ) := funext fun k => (hrs k).symm
  have hKK : K * K ≤ (8 * L) * (8 * L) := mul_self_le_mul_self hK hKL
  obtain ⟨q, hq, hq0, he⟩ := ReconstructionIEEE.dot3_self_finite_error fmt.interchange hr hK hs B.rho B.eta1
    (by linarith [B.quadratic])
  refine ⟨q, val_of_value hq, by exact_mod_cast hq0, ?_⟩
  apply LowerBound.norm_evaluation (uu_pos fmt).le B.rho (et_pos fmt).le (norm_nonneg _) (by exact_mod_cast hq0)
  rw [norm_sq3]
  have e : ∀ k, (WithLp.toLp 2 (fun k => (r k : ℝ)) : E3) k ^ 2 = (r k : ℝ) * (r k : ℝ) := fun k => sq _
  rw [e, e, e]
  exact he

/-! ### Assembly -/

/-- A segment's projection can cost 71 units of `u*M`. The cell visit test
costs another 56. Points and triangles use `D = d` for this estimate. -/
theorem visit_budget {L d D : ℝ} (hL : 0 ≤ L)
    (hD : D ≤ d + 71 * (uu fmt * big fmt L)) :
    D + 56 * uu fmt * big fmt L + mm fmt / 50 ≤ d + margin fmt L := by
  rw [margin_eq]
  linarith only [hD, u_big_le fmt hL, mul_nonneg (uu_pos fmt).le hL, mm_pos fmt]

/-- Combine the error in the computed distance and the cost of comparing
against a rounded squared cutoff. The latter contributes at most 15 units
of `u*L` plus a small absolute term. -/
theorem cutoff_budget {L d q : ℝ} (hL : 0 ≤ L) (hd : d ≤ 7 / 2 * L)
    (hqd : |Real.sqrt q - d| ≤ 112 * (uu fmt * big fmt L) + mm fmt / 4) :
    |Real.sqrt q - d| + 4 * uu fmt * Real.sqrt q + 2 * rt fmt ≤ margin fmt L := by
  have hu := uu_pos fmt
  have hm := mm_pos fmt
  have hu' : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  have hub := u_big_le fmt hL
  have hs : Real.sqrt q ≤ 15 / 4 * L + mm fmt / 2 := by
    linarith only [(abs_le.mp hqd).2, hub, hd, mul_le_mul_of_nonneg_right hu' hL, hL, hm]
  rw [margin_eq]
  linarith only [hqd, hub, mul_le_mul_of_nonneg_left hs hu.le, mul_nonneg hu.le hL,
    mul_le_mul_of_nonneg_right hu' hm.le, k2 fmt, hm]

/-- Reduce the numerical rules to the one entry that passes the ownership test. -/
theorem rules_one {E : Type} {pos : Vec3 fmt.interchange}
    {x : Simplex fmt.interchange} {v : EReal} {L : ℝ} {cutoff : fmt.interchange.Word}
    (hadm : admissible fmt.interchange (.point pos) x L)
    (hv : Val fmt.interchange cutoff v) (hv0 : 0 < v)
    {hit : Z3 → E → Option (Vec3 fmt.interchange)} {vis : List Z3} {i : Z3} {e : E}
    {w : fmt.interchange.Word} {sep : Vec3 fmt.interchange} {q : ℝ} {s : Fin 3 → ℝ}
    (he : hit i e = if le fmt.interchange w (square fmt.interchange cutoff) = true then some sep else none)
    (hw : Val fmt.interchange w (q : EReal)) (hq : 0 ≤ q)
    (hs : ∀ k, Val fmt.interchange (sep k) (s k : EReal))
    (hqd : |Real.sqrt q - distance fmt.interchange (.point pos) x| ≤
      112 * (uu fmt * big fmt L) + mm fmt / 4)
    (hn : |‖(WithLp.toLp 2 s : E3)‖ - distance fmt.interchange (.point pos) x| ≤ margin fmt L)
    (h5 : Metric.infDist (decodeVec fmt.interchange pos + WithLp.toLp 2 s) (carrier fmt.interchange x)
      ≤ margin fmt L)
    (hvis : ((distance fmt.interchange (.point pos) x + margin fmt L : ℝ) : EReal) < v → i ∈ vis) :
    RulesAt pos x v (objCalls hit vis [(i, e)]) L := by
  classical
  unfold RulesAt
  intro d
  set calls := objCalls hit vis [(i, e)]
  have hc : |Real.sqrt q - d| + 4 * uu fmt * Real.sqrt q + 2 * rt fmt ≤ margin fmt L :=
    cutoff_budget hadm.1 (distance_bound hadm) hqd
  have hcalls : calls = if i ∈ vis then (if le fmt.interchange w (square fmt.interchange cutoff) = true
      then [(e, sep)] else []) else [] := by
    show objCalls hit vis [(i, e)] = _
    simp only [objCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil, he]
    split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : le fmt.interchange w (square fmt.interchange cutoff) = true := by
      apply cut_pass hw hq hv
      refine le_trans (EReal.coe_le_coe_iff.mpr ?_) h.le
      linarith only [hc, le_abs_self (Real.sqrt q - d)]
    rw [hcalls, if_pos (hvis h), if_pos h1]; rfl
  · intro h
    rw [hcalls]
    split_ifs with h1 h2
    · exfalso
      have h3 := cut_only hw hq hv hv0 h2
      have h4 := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt h3 h)
      linarith only [hc, h4, neg_le_abs (Real.sqrt q - d)]
    · rfl
    · rfl
  · rw [hcalls]; split_ifs <;> simp
  · intro c hc
    rw [hcalls] at hc
    split_ifs at hc
    · rw [List.mem_singleton] at hc
      subst hc
      refine ⟨fun k => ⟨s k, decode_of_val (hs k)⟩, ?_, ?_⟩
      · rw [decodeVec_val hs]; exact hn
      · rw [decodeVec_val hs]; exact h5
    · simp at hc
    · simp at hc
end CellLists
