import CellLists.Dda
import CellLists.Cross

/-! The rounded length and direction of a line segment. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry
open DistanceAccuracy.IEEEBridge

variable {fmt : DistanceAccuracy.Format}

/-- `inv(0)` is infinite. -/
lemma inv_zero {w : fmt.interchange.Word} (h : Val fmt.interchange w ((0 : ℝ) : EReal)) :
    isFinite fmt.interchange (inv fmt.interchange w) = false := by
  obtain ⟨s, hs⟩ := zero_datum h
  obtain ⟨h2, h3, h4, h5⟩ := datum_of_val (one_val fmt)
  have h4' : (Datum.decode fmt.interchange (one fmt.interchange)).isZero = false := by
    cases h : (Datum.decode fmt.interchange (one fmt.interchange)).isZero
    · rfl
    · exact absurd (h4 h) one_ne_zero
  have : Datum.decode fmt.interchange (inv fmt.interchange w) = .infinity s := by
    simp [inv, div, Software.div, Software.mixedDiv, Software.divisionCase, hs, h2, h3, h4',
      h5 one_pos, dInf, dZero, Software.executeDivisionCase]
  show (Datum.decode fmt.interchange (inv fmt.interchange w)).isFinite = false
  rw [this]; rfl

/-- The least positive number. -/
lemma le_of_rep {x : ℝ} (h : fmt.interchange.format.Representable x) (hx : 0 < x) : et fmt ≤ x := by
  obtain ⟨m, e, h1, h2, h3, rfl⟩ := h
  have he : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have hm : (1 : ℝ) ≤ m := by
    have : (0 : ℝ) < m := by
      by_contra hc; push Not at hc
      nlinarith
    exact_mod_cast this
  have h4 : et fmt ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) h1
  nlinarith

lemma norm_combine {x y : E3} {c e : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (h : ∀ k, |x k| ≤ c * |y k| + e) :
    ‖x‖ ≤ c * ‖y‖ + 2 * e := by
  apply le_of_sq_le_sq _ (by positivity)
  have := gap_norm (g := fun k => |x k|) (x := fun k => y k) (D := ‖y‖) (H := c) (e := e)
    (fun k => abs_nonneg _) (norm_nonneg _) hc he (norm_sq3 y).symm.le (fun k => by
      have := h k; dsimp only; linarith)
  simp only [sq_abs] at this
  rw [norm_sq3]; linarith

lemma coord_le_norm (x : E3) (k : Fin 3) : |x k| ≤ ‖x‖ := by
  apply abs_le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sq3]
  have h0 := sq_nonneg (x 0); have h1 := sq_nonneg (x 1); have h2 := sq_nonneg (x 2)
  fin_cases k
  · show x 0 ^ 2 ≤ _; linarith
  · show x 1 ^ 2 ≤ _; linarith
  · show x 2 ^ 2 ≤ _; linarith

/-- What the proof needs about the length `T` and direction `D` of the segment. -/
structure Direction (r : Ray fmt.interchange) (Δ : E3) (M T : ℝ) (D : Fin 3 → ℝ) : Prop where
  len : Val fmt.interchange r.len (T : EReal)
  len0 : 0 ≤ T
  lenM : T ≤ 4 * M
  dir : ∀ k, Val fmt.interchange (r.dHat k) (D k : EReal)
  dir4 : ∀ k, |D k| ≤ 4
  /-- `T*D` is close to the difference of the endpoints. -/
  prod : ∀ k, |T * D k - Δ k| ≤ 13 / 2 * (uu fmt * M)
  back : ∀ k, r.back k = true → D k ≤ 0
  front : ∀ k, r.back k = false → 0 ≤ D k
  /-- `D` is almost a unit vector if the segment is not tiny. -/
  unit : 20 * (uu fmt * M) ≤ ‖Δ‖ → |‖(WithLp.toLp 2 D : E3)‖ - 1| ≤ 6 * uu fmt

lemma le_big (fmt : DistanceAccuracy.Format) {x : ℝ} (h : x ≤ 4 * cc fmt) : x ≤ 2 ^ 40 * cc fmt ^ 2 := by
  have := cc_ge fmt
  nlinarith only [this, h]

lemma inv_tiny {r th T : ℝ} (hr : 0 < r) (hT : 0 < T) (h : th ≤ 1 / T) (h5 : 1 ≤ r * th) : T ≤ r := by
  have h4 : th * T ≤ 1 := by rwa [le_div_iff₀ hT] at h
  have h6 : r * (th * T) ≤ r * 1 := mul_le_mul_of_nonneg_left h4 hr.le
  have h7 := mul_le_mul_of_nonneg_right h5 hT.le
  linarith only [h6, h7]

lemma small_arith {u η r T q n δ Δ : ℝ} (_hu : 0 < u) (hu1 : u ≤ 1 / 10000) (hη : η ≤ r / 1000) (hr : 0 < r)
    (_hη0 : 0 < η) (hT : T ≤ r) (hTe : -(u * q + η / 2) ≤ T - q) (hq : 0 ≤ q) (hn : 0 ≤ n)
    (hnq : -(2 * u * n + 2 * r) ≤ q - n) (h4 : |δ| ≤ n) (h5 : |δ - Δ| ≤ u * |Δ| + η / 2) : |Δ| ≤ 4 * r := by
  have a1 : u * q ≤ q / 10000 := by nlinarith only [hu1, hq]
  have a2 : u * n ≤ n / 10000 := by nlinarith only [hu1, hn]
  have a3 : u * |Δ| ≤ |Δ| / 10000 := by nlinarith only [hu1, abs_nonneg Δ]
  have h1 : q ≤ 102 / 100 * r := by linarith only [a1, hTe, hT, hη, hr]
  have h3 : n ≤ 31 / 10 * r := by linarith only [a2, hnq, h1, hr]
  have h6 := abs_sub_abs_le_abs_sub Δ δ
  rw [abs_sub_comm] at h6
  linarith only [h6, h5, a3, h4, h3, hη, hr]

/-- The length is accurate when the segment isn't tiny. -/
lemma unit_arith {u η T q n x : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) (_hη0 : 0 < η) (hn : 0 < n)
    (hT : 0 < T) (h6l : -(2 * (101 / 100 * u) * n) ≤ q - n) (h6u : q - n ≤ 2 * (101 / 100 * u) * n)
    (h7 : η ≤ u * n / 16) (hηu : η ≤ u / 10 ^ 6) (hTl : -(u * q + η / 2) ≤ T - q) (hTu : T - q ≤ u * q + η / 2)
    (h12 : |T * x - n| ≤ 21 / 10 * u * n + 2 * (T * η / 2)) : |x - 1| ≤ 6 * u := by
  have hun0 : 0 < u * n := mul_pos hu hn
  have huT : 0 < u * T := mul_pos hu hT
  have hunn : u * (u * n) ≤ u * n / 10000 := by nlinarith only [hun0, hu1]
  have hun1 : u * n ≤ n / 10000 := by nlinarith only [hn, hu1]
  have h8 : u * q ≤ 101 / 100 * (u * n) := by
    have := mul_le_mul_of_nonneg_left (show q ≤ n + 202 / 100 * (u * n) by linarith only [h6u]) hu.le
    linarith only [this, hunn, hun0]
  have h9l : -(31 / 10 * (u * n)) ≤ T - n := by linarith only [h6l, h8, hTl, h7, hun0]
  have h9u : T - n ≤ 31 / 10 * (u * n) := by linarith only [h6u, h8, hTu, h7, hun0]
  have h13 : u * n ≤ 101 / 100 * (u * T) := by
    have := mul_le_mul_of_nonneg_left (show n ≤ 101 / 100 * T by linarith only [h9l, hun1, hn]) hu.le
    linarith only [this]
  have h14 : T * η ≤ u * T / 1000 := by
    have := mul_le_mul_of_nonneg_left hηu hT.le; linarith only [this, huT]
  have h12' := abs_le.mp h12
  have k1 : T * (x - 1) ≤ T * (6 * u) := by linarith only [h12'.2, h9l, h13, h14, huT]
  have k2 : T * (-(6 * u)) ≤ T * (x - 1) := by linarith only [h12'.1, h9u, h13, h14, huT]
  exact abs_le.mpr ⟨le_of_mul_le_mul_left k2 hT, le_of_mul_le_mul_left k1 hT⟩

set_option maxHeartbeats 1000000 in
theorem ray_direction {M : ℝ} (B : FmaSwapEvaluation.Budget fmt.interchange M) (hMc : M ≤ cc fmt)
    (hMm : mm fmt / 64 ≤ M) (sz : Z3) (h2 : fmt.interchange.Word) {p0 p1 : Vec3 fmt.interchange}
    {A C : Fin 3 → ℝ} (hA : ∀ k, Val fmt.interchange (p0 k) (A k : EReal))
    (hC : ∀ k, Val fmt.interchange (p1 k) (C k : EReal)) (hAM : ∀ k, |A k| ≤ M) (hCM : ∀ k, |C k| ≤ M) :
    ∃ T D, Direction (Ray.of fmt.interchange sz h2 p0 p1) (WithLp.toLp 2 fun k => C k - A k) M T D := by
  have hu := uu_pos fmt; have hu0 := uu_le fmt; have het := et_pos fmt; have hm := mm_pos fmt
  have hu1 : uu fmt ≤ 1 / 10000 := hu0.trans (by norm_num)
  have hrt := rt_pos fmt; have hrs := rt_sq fmt; have hηr := (rt_small fmt).2
  have hM : 0 < M := by linarith
  have huM : 0 < uu fmt * M := mul_pos hu hM
  have huM1 : uu fmt * M ≤ M / 10000 := by nlinarith
  have hru : 1000 * rt fmt ≤ uu fmt * M := (k2 fmt).trans (mul_le_mul_of_nonneg_left hMm hu.le)
  have hηu : et fmt ≤ uu fmt / 10 ^ 6 := by
    have h1 := k1 fmt; have h3 := mm_le_one fmt; have h4 := cc_ge fmt
    have h5 : uu fmt ^ 2 * (mm fmt / 64) ≤ uu fmt := by
      have : uu fmt * (uu fmt * (mm fmt / 64)) ≤ uu fmt * 1 := by
        apply mul_le_mul_of_nonneg_left _ hu.le; nlinarith
      nlinarith
    have h6 : 10 ^ 6 * et fmt * 1 ≤ 10 ^ 6 * et fmt * cc fmt :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hηC : ∀ T : ℝ, 0 ≤ T → T ≤ 4 * M → T * et fmt ≤ uu fmt / 1000 := by
    intro T h0 h1
    have h2 := k1 fmt; have h3 := mm_le_one fmt
    have h5 : uu fmt ^ 2 * (mm fmt / 64) ≤ uu fmt := by
      have : uu fmt * (uu fmt * (mm fmt / 64)) ≤ uu fmt * 1 := by
        apply mul_le_mul_of_nonneg_left _ hu.le; nlinarith
      nlinarith
    have h6 := mul_le_mul_of_nonneg_right (h1.trans (by linarith : 4 * M ≤ 4 * cc fmt)) het.le
    linarith
  -- the difference
  have hΔ : ∀ k, |C k - A k| ≤ 2 * M := fun k => by
    have a := abs_le.mp (hAM k); have c := abs_le.mp (hCM k)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ : ∀ k, ∃ δ : ℝ, Val fmt.interchange (vsub fmt.interchange p1 p0 k) (δ : EReal) ∧
      |δ - (C k - A k)| ≤ uu fmt * |C k - A k| + et fmt / 2 := by
    intro k
    obtain ⟨r, hr, -, hre⟩ := rnd_err (F := fmt.interchange.format) (x := C k - A k)
      (by linarith [B.linear, hΔ k])
    exact ⟨r, hr ▸ sub_val (hC k) (hA k), hre⟩
  choose δ hδv hδe using hδ
  have hδe' : ∀ k, |δ k - (C k - A k)| ≤ 201 / 100 * (uu fmt * M) := fun k => by
    have := mul_le_mul_of_nonneg_left (hΔ k) hu.le
    have := hδe k
    linarith
  have hδM : ∀ k, |δ k| ≤ 201 / 100 * M := fun k => by
    have a := abs_le.mp (hδe' k); have c := abs_le.mp (hΔ k)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨n, hn⟩ : ∃ n, n = ‖(WithLp.toLp 2 δ : E3)‖ := ⟨_, rfl⟩
  have hn0 : 0 ≤ n := hn ▸ norm_nonneg _
  have hnM : n ≤ 352 / 100 * M := by
    have := norm_le_of_coords (x := (WithLp.toLp 2 δ : E3)) (a := 201 / 100 * M) (by positivity) hδM
    rw [← hn] at this; linarith
  have hδn : ∀ k, |δ k| ≤ n := fun k => hn ▸ coord_le_norm (WithLp.toLp 2 δ) k
  -- its rounded squared norm
  have hdot : ∃ q : ℝ, Val fmt.interchange (dot3 fmt.interchange (vsub fmt.interchange p1 p0) (vsub fmt.interchange p1 p0)) (q : EReal) ∧
      0 ≤ q ∧ |q - n ^ 2| ≤ 3 * uu fmt * (1 + uu fmt) ^ 2 * n ^ 2 + 2 * et fmt := by
    choose z hz hzs using fun k => value_of_val (hδv k)
    obtain rfl : δ = fun k => (z k : ℝ) := funext fun k => (hzs k).symm
    obtain ⟨q, hq, hq0, he⟩ := ReconstructionIEEE.dot3_self_finite_error fmt.interchange hz
      (by positivity : 0 ≤ 201 / 100 * M) hδM B.rho B.eta1 (by nlinarith [B.quadratic, mul_self_nonneg M])
    refine ⟨q, val_of_value hq, by exact_mod_cast hq0, ?_⟩
    rw [hn, norm_sq3]
    have e : ∀ k, (WithLp.toLp 2 (fun k => (z k : ℝ)) : E3) k ^ 2 = (z k : ℝ) * (z k : ℝ) := fun k => sq _
    rw [e, e, e]; exact he
  obtain ⟨q, hqv, hq0, hqe⟩ := hdot
  have hsq := LowerBound.norm_evaluation hu.le B.rho het.le hn0 hq0 hqe
  have hsq' := abs_le.mp hsq
  have hun : uu fmt * n ≤ n / 10000 := by nlinarith
  have hs0 := Real.sqrt_nonneg q
  have hrM : rt fmt ≤ M / 1000 := by linarith
  have hsM : Real.sqrt q ≤ 36 / 10 * M := by linarith
  -- the length
  have hthq : |Real.sqrt q| < th fmt := by
    apply th_large; rw [abs_of_nonneg hs0]
    exact le_big fmt (by linarith only [hsM, hMc, hM])
  obtain ⟨T, hTr, hTrep, hTe⟩ := rnd_err hthq
  have hlen : Val fmt.interchange (Ray.of fmt.interchange sz h2 p0 p1).len (T : EReal) := by
    rw [← hTr]
    refine sqrt_val hqv hq0 ?_ hthq
    refine lt_of_lt_of_le ?_ (emax_ge fmt)
    have := cc_ge fmt
    have h3 : 0 < cc fmt ^ 2 := pow_pos (cc_pos fmt) 2
    have h4 : 2 ^ 20 * cc fmt ^ 3 = 2 ^ 20 * cc fmt ^ 2 * cc fmt := by ring
    rw [h4]
    have h5 : 1 ≤ cc fmt ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  rw [abs_of_nonneg hs0] at hTe
  have hTe' := abs_le.mp hTe
  have hus : uu fmt * Real.sqrt q ≤ Real.sqrt q / 10000 := by nlinarith
  have hT0 : 0 ≤ T := by
    have := rnd_nonneg (F := fmt.interchange.format) hs0
    rw [hTr] at this; exact_mod_cast this
  have hTM : T ≤ 4 * M := by linarith
  -- a tiny segment has direction zero
  have hsmall : T ≤ rt fmt → (∀ k, |C k - A k| ≤ 4 * rt fmt) := by
    exact fun hT k => small_arith hu hu1 hηr hrt het hT hTe'.1 hs0 hn0 hsq'.1 (hδn k) (hδe k)
  have tiny : T ≤ rt fmt → isFinite fmt.interchange (inv fmt.interchange (Ray.of fmt.interchange sz h2 p0 p1).len) = false →
      ∃ T D, Direction (Ray.of fmt.interchange sz h2 p0 p1) (WithLp.toLp 2 fun k => C k - A k) M T D := by
    intro hT hf
    refine ⟨T, fun _ => 0, hlen, hT0, hTM, ?_, by simp, ?_, by simp, by simp, ?_⟩
    · intro k
      have : (Ray.of fmt.interchange sz h2 p0 p1).dHat = fun _ => zero fmt.interchange := by
        show (if isFinite fmt.interchange (inv fmt.interchange (Ray.of fmt.interchange sz h2 p0 p1).len) = true
          then _ else _) = _
        rw [hf]; rfl
      rw [this]; exact zero_val
    · intro k
      have := hsmall hT k
      show |T * 0 - (C k - A k)| ≤ _
      rw [mul_zero, zero_sub, abs_neg]; linarith
    · intro hl
      have := norm_le_of_coords (x := (WithLp.toLp 2 fun k => C k - A k : E3)) (a := 4 * rt fmt)
        (by positivity) (hsmall hT)
      linarith
  rcases hT0.eq_or_lt with hT | hT
  · exact tiny (by rw [← hT]; exact hrt.le) (inv_zero (by rw [hT]; exact hlen))
  have hinv : Val fmt.interchange (inv fmt.interchange (Ray.of fmt.interchange sz h2 p0 p1).len)
    (rnd fmt.interchange.format (1 / T)) := div_val (one_val fmt) hlen hT.ne'
  have hT1 : 0 < 1 / T := by positivity
  by_cases hth : |1 / T| < th fmt
  swap
  · have h3 : T ≤ rt fmt := by
      rw [abs_of_pos hT1] at hth; push Not at hth
      exact inv_tiny hrt hT hth (k5 fmt)
    apply tiny h3
    by_contra hc
    obtain ⟨x, hx⟩ := isFinite_iff.mp (Bool.eq_true_of_not_eq_false hc)
    exact hth (rnd_real (hinv.unique hx))
  -- the usual case
  obtain ⟨ι, hι, -, hιe⟩ := rnd_err hth
  rw [hι] at hinv
  rw [abs_of_pos hT1] at hιe
  have hιe' := abs_le.mp hιe
  have hfin : isFinite fmt.interchange (inv fmt.interchange (Ray.of fmt.interchange sz h2 p0 p1).len) = true :=
    isFinite_iff.mpr ⟨_, hinv⟩
  have hdH : (Ray.of fmt.interchange sz h2 p0 p1).dHat = fun k => mul fmt.interchange
      (vsub fmt.interchange p1 p0 k) (inv fmt.interchange (Ray.of fmt.interchange sz h2 p0 p1).len) := by
    show (if isFinite fmt.interchange (inv fmt.interchange (Ray.of fmt.interchange sz h2 p0 p1).len) = true
      then _ else _) = _
    rw [hfin]; rfl
  have hι0 : 0 ≤ ι := by
    have := rnd_nonneg (F := fmt.interchange.format) hT1.le
    rw [hι] at this; exact_mod_cast this
  have hTT : T * (1 / T) = 1 := by field_simp
  have hTη := hηC T hT0 hTM
  have hTι : |T * ι - 1| ≤ uu fmt + uu fmt / 1000 := by
    have h1 := mul_le_mul_of_nonneg_left hιe'.1 hT0; have h2 := mul_le_mul_of_nonneg_left hιe'.2 hT0
    have e1 : T * (-(uu fmt * (1 / T) + et fmt / 2)) = -(uu fmt * (T * (1 / T)) + T * et fmt / 2) := by ring
    have e2 : T * (uu fmt * (1 / T) + et fmt / 2) = uu fmt * (T * (1 / T)) + T * et fmt / 2 := by ring
    have e3 : T * (ι - 1 / T) = T * ι - T * (1 / T) := by ring
    rw [e1, e3, hTT] at h1; rw [e2, e3, hTT] at h2
    exact abs_le.mpr ⟨by linarith only [h1, hTη, hu], by linarith only [h2, hTη, hu]⟩
  have hTι' := abs_le.mp hTι
  -- `n ≤ 3.1 T`
  have hq1 : 0 < q := by
    rcases hq0.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero] at hTr
      rw [rnd_zero] at hTr
      exact absurd (EReal.coe_eq_coe_iff.mp hTr) hT.ne
    · exact h
  have hrq : rt fmt ≤ Real.sqrt q := Real.sqrt_le_sqrt (le_of_rep (val_rep hqv) hq1)
  have hnT : n ≤ 31 / 10 * T := by linarith only [hrq, hsq'.1, hTe'.1, hus, hun, hηr, hrt, hs0]
  have hδι : ∀ k, |δ k * ι| ≤ 32 / 10 := by
    intro k
    rw [abs_mul, abs_of_nonneg hι0]
    have h1 := mul_le_mul_of_nonneg_right ((hδn k).trans hnT) hι0
    linarith only [h1, hTι'.2, hu1]
  have hDk : ∀ k, ∃ D : ℝ, Val fmt.interchange ((Ray.of fmt.interchange sz h2 p0 p1).dHat k) (D : EReal) ∧
      |D - δ k * ι| ≤ uu fmt * |δ k * ι| + et fmt / 2 ∧ (δ k ≤ 0 → D ≤ 0) ∧ (0 ≤ δ k → 0 ≤ D) := by
    intro k
    obtain ⟨D, hD, -, hDe⟩ := rnd_err (F := fmt.interchange.format) (x := δ k * ι)
      (th_large fmt (le_big fmt (by have := cc_ge fmt; have := hδι k; linarith only [this, cc_ge fmt])))
    refine ⟨D, by rw [hdH, ← hD]; exact mul_val (hδv k) hinv, hDe, ?_, ?_⟩
    · intro h
      have := rnd_mono (F := fmt.interchange.format) (mul_nonpos_of_nonpos_of_nonneg h hι0)
      rw [hD, rnd_zero] at this; exact_mod_cast this
    · intro h
      have := rnd_nonneg (F := fmt.interchange.format) (mul_nonneg h hι0)
      rw [hD] at this; exact_mod_cast this
  choose D hDv hDe hDn hDp using hDk
  have hprod : ∀ k, |T * D k - δ k| ≤ 21 / 10 * uu fmt * |δ k| + T * et fmt / 2 := by
    intro k
    have h1 : |T * (D k - δ k * ι)| ≤ uu fmt * (|δ k| * (T * ι)) + T * et fmt / 2 := by
      rw [abs_mul, abs_of_nonneg hT0]
      have := mul_le_mul_of_nonneg_left (hDe k) hT0
      rw [abs_mul, abs_of_nonneg hι0] at this; linarith only [this]
    have h3 : |δ k * (T * ι - 1)| ≤ |δ k| * (uu fmt + uu fmt / 1000) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hTι (abs_nonneg _)
    have h4 : |δ k| * (T * ι) ≤ |δ k| * (1001 / 1000) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h4 hu.le
    have e : T * D k - δ k = T * (D k - δ k * ι) + δ k * (T * ι - 1) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have : 0 ≤ uu fmt * |δ k| := by positivity
    linarith only [h1, h3, h5, this]
  refine ⟨T, D, hlen, hT0, hTM, hDv, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    have h1 := abs_le.mp (hDe k); have h3 := abs_le.mp (hδι k)
    have h4 : uu fmt * |δ k * ι| ≤ 1 / 1000 := by
      have := mul_le_mul_of_nonneg_left (hδι k) hu.le; linarith only [this, hu1]
    have h5 : et fmt ≤ 1 / 1000 := by linarith only [hηu, hu1]
    exact abs_le.mpr ⟨by linarith only [h1.1, h3.1, h4, h5], by linarith only [h1.2, h3.2, h4, h5]⟩
  · intro k
    have h1 := abs_le.mp (hprod k); have h3 := abs_le.mp (hδe' k)
    have h4 := mul_le_mul_of_nonneg_left (hδM k) (by positivity : 0 ≤ 21 / 10 * uu fmt)
    have h5 : T * et fmt ≤ uu fmt * M / 1000 := by
      have := mul_le_mul hTM hηu het.le (by positivity : 0 ≤ 4 * M)
      linarith only [this, huM]
    show |T * D k - (C k - A k)| ≤ _
    exact abs_le.mpr ⟨by linarith only [h1.1, h3.1, h4, h5, huM], by linarith only [h1.2, h3.2, h4, h5, huM]⟩
  · intro k h; exact hDn k ((signbit_of_val (hδv k)).1 h)
  · intro k h; exact hDp k ((signbit_of_val (hδv k)).2 h)
  · intro hl
    -- the length is accurate when the segment isn't tiny
    have h1 : ‖(WithLp.toLp 2 δ : E3) - WithLp.toLp 2 (fun k => C k - A k)‖ ≤ 7 / 4 * (201 / 100 * (uu fmt * M)) :=
      norm_le_of_coords (by positivity) hδe'
    have h3 : 16 * (uu fmt * M) ≤ n := by
      have := norm_sub_norm_le (WithLp.toLp 2 (fun k => C k - A k) : E3) (WithLp.toLp 2 δ)
      rw [norm_sub_rev, ← hn] at this; linarith only [this, h1, hl, huM]
    have hn1 : 0 < n := by linarith only [h3, huM]
    have h4 : et fmt ≤ uu fmt * n ^ 2 / 256 := by
      have a1 := k4 fmt
      have a2 := pow_le_pow_left₀ (by positivity) h3 2
      have a3 := pow_le_pow_left₀ (by positivity) hMm 2
      have a4 := mul_le_mul_of_nonneg_left a3 (pow_nonneg hu.le 3)
      have a5 := mul_le_mul_of_nonneg_left a2 hu.le
      have e : uu fmt * (16 * (uu fmt * M)) ^ 2 = 256 * (uu fmt ^ 3 * M ^ 2) := by ring
      rw [e] at a5; linarith only [a1, a4, a5]
    have h5 : |q - n ^ 2| ≤ 3 * (101 / 100 * uu fmt) * (1 + 101 / 100 * uu fmt) ^ 2 * n ^ 2 + 2 * 0 := by
      refine hqe.trans ?_
      have b1 : 3 * uu fmt * (1 + uu fmt) ^ 2 + uu fmt / 128 ≤ 3 * (101 / 100 * uu fmt) * (1 + 101 / 100 * uu fmt) ^ 2 := by
        nlinarith only [mul_pos hu hu, pow_pos hu 3, hu]
      have := mul_le_mul_of_nonneg_right b1 (sq_nonneg n)
      linarith only [this, h4]
    have h6 := abs_le.mp (LowerBound.norm_evaluation (by positivity) (by linarith only [hu1]) le_rfl hn0 hq0 h5)
    rw [Real.sqrt_zero, mul_zero, add_zero] at h6
    have h7 : et fmt ≤ uu fmt * n / 16 := by
      have a1 := B.eta
      have e : uu fmt ^ 2 * M = uu fmt * (uu fmt * M) := by ring
      rw [e] at a1
      have := mul_le_mul_of_nonneg_left h3 hu.le
      linarith only [this, a1]
    have h10 : ‖(WithLp.toLp 2 (fun k => T * D k) : E3) - WithLp.toLp 2 δ‖ ≤
        21 / 10 * uu fmt * n + 2 * (T * et fmt / 2) := by
      rw [hn]; exact norm_combine (by positivity) (by positivity) hprod
    have h11 : ‖(WithLp.toLp 2 (fun k => T * D k) : E3)‖ = T * ‖(WithLp.toLp 2 D : E3)‖ := by
      have : (WithLp.toLp 2 (fun k => T * D k) : E3) = T • WithLp.toLp 2 D := rfl
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT0]
    have h12 := (abs_norm_sub_norm_le _ _).trans h10
    rw [h11, ← hn] at h12
    exact unit_arith hu hu1 het hn1 hT h6.1 h6.2 h7 hηu hTe'.1 hTe'.2 h12
end CellLists
