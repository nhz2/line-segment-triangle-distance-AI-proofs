import CellLists.SegDir

/-! The computed distance along a line to a face of a cell, `Ray.cross`. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

variable {fmt : DistanceAccuracy.Format}

/-- What the traversal needs about one axis. `s` is the speed along the axis in
units of half of the grid spacing, `q` is the computed start, and `t` goes up to `T`. -/
structure AxisOK (r : Ray fmt.interchange) (k : Fin 3) (q s T N : ℝ) : Prop where
  start : Val fmt.interchange (r.q0 k) (q : EReal)
  startC : |q| ≤ 20 * cc fmt ^ 2
  tpu : ∃ s' : ℝ, 0 ≤ s' ∧ |s' - s| ≤ uu fmt * s + et fmt / 2 ∧
    ((s' = 0 ∧ Val fmt.interchange (r.tpu k) ⊤) ∨
      (0 < s' ∧ Val fmt.interchange (r.tpu k) (rnd fmt.interchange.format (1 / s'))))
  s0 : 0 ≤ s
  sC : s ≤ 64 * cc fmt
  T0 : 0 ≤ T
  TC : T ≤ 4 * cc fmt
  N0 : 0 ≤ N
  sT : s * T ≤ 201 / 100 * N
  size : 1 ≤ r.sz k ∧ r.sz k ≤ maxint fmt

lemma AxisOK.eta {r : Ray fmt.interchange} {k : Fin 3} {q s T N : ℝ} (h : AxisOK r k q s T N) :
    et fmt * s ≤ uu fmt / 1000 ∧ et fmt * s ≤ rt fmt / 100 := by
  have hu := uu_pos fmt; have hr := rt_pos fmt; have hr2 := rt_sq fmt
  have h3 := k3 fmt; have h6 := k6 fmt; have hm := mm_pos fmt
  have h1 := mul_le_mul_of_nonneg_left h.sC (et_pos fmt).le
  have e : et fmt * (64 * cc fmt) = 64 * (rt fmt * (rt fmt * cc fmt)) := by rw [← hr2]; ring
  rw [e] at h1
  have hu1 : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  have h4 : rt fmt * cc fmt ≤ uu fmt / 100000 := by linarith only [h3, h6]
  have h5 := mul_le_mul_of_nonneg_left h4 hr.le
  have h7 := (rt_small fmt).1
  have h8 : rt fmt * uu fmt ≤ 1 / 1000 * uu fmt := mul_le_mul_of_nonneg_right h7 hu.le
  have h9 : rt fmt * uu fmt ≤ rt fmt * (1 / 10000) := mul_le_mul_of_nonneg_left hu1 hr.le
  exact ⟨by linarith only [h1, h5, h8, hu], by linarith only [h1, h5, h9, hr]⟩

/-- The rounded distance from the start to a face. -/
lemma face_dist {r : Ray fmt.interchange} {k : Fin 3} {q s T N : ℝ} (h : AxisOK r k q s T N) {X : ℤ}
    (hX : 0 ≤ X ∧ X < r.sz k) :
    ∃ g' : ℝ, Val fmt.interchange (abs fmt.interchange (sub fmt.interchange
        (ofInt fmt.interchange (r.next k X)) (r.q0 k))) (g' : EReal) ∧ 0 ≤ g' ∧
      rnd fmt.interchange.format |(r.next k X : ℝ) - q| = (g' : EReal) ∧
      |g' - (|(r.next k X : ℝ) - q|)| ≤ uu fmt * |(r.next k X : ℝ) - q| + et fmt / 2 := by
  have hs := h.size
  have hB : |r.next k X| ≤ maxint fmt := by
    unfold Ray.next; split_ifs <;> exact abs_le.mpr ⟨by omega, by omega⟩
  have hBr : |(r.next k X : ℝ)| ≤ cc fmt := by
    refine le_trans ?_ (maxint_le fmt); exact_mod_cast hB
  have hcc := cc_ge fmt
  have hth : |(r.next k X : ℝ) - q| < th fmt := by
    apply th_large
    have h1 := abs_sub (r.next k X : ℝ) q
    have h2 := h.startC
    nlinarith only [h1, h2, hBr, hcc]
  obtain ⟨y, hy, -, hye⟩ := rnd_err hth
  have hv := sub_val (int_val fmt hB) h.start
  rw [hy] at hv
  have hr : rnd fmt.interchange.format |(r.next k X : ℝ) - q| = ((|y| : ℝ) : EReal) := by
    rcases abs_cases ((r.next k X : ℝ) - q) with ⟨e, h0⟩ | ⟨e, h0⟩
    · rw [e, hy]
      have := rnd_nonneg (F := fmt.interchange.format) h0
      rw [hy] at this
      rw [abs_of_nonneg (by exact_mod_cast this)]
    · rw [e, rnd_neg _ hth, hy]
      have := rnd_mono (F := fmt.interchange.format) h0.le
      rw [hy, rnd_zero] at this
      rw [abs_of_nonpos (by exact_mod_cast this)]; rfl
  exact ⟨|y|, abs_val hv, abs_nonneg _, hr, (abs_abs_sub_abs_le _ _).trans hye⟩

/-- The three possible values of `cross`. -/
lemma cross_cases {r : Ray fmt.interchange} {k : Fin 3} {q s T N : ℝ} (h : AxisOK r k q s T N) {X : ℤ}
    (hX : 0 ≤ X ∧ X < r.sz k) :
    ∃ g' : ℝ, 0 ≤ g' ∧ rnd fmt.interchange.format |(r.next k X : ℝ) - q| = (g' : EReal) ∧
      |g' - (|(r.next k X : ℝ) - q|)| ≤ uu fmt * |(r.next k X : ℝ) - q| + et fmt / 2 ∧
      ((Val fmt.interchange (r.tpu k) ⊤ ∧ s ≤ 110 * et fmt / uu fmt ∧
          (isNaN fmt.interchange (r.cross fmt.interchange k X) = true ∧ g' = 0 ∨
            Val fmt.interchange (r.cross fmt.interchange k X) ⊤)) ∨
        ∃ s' ρ : ℝ, 0 < s' ∧ |s' - s| ≤ uu fmt * s + et fmt / 2 ∧ 0 ≤ ρ ∧
          |ρ - 1 / s'| ≤ uu fmt * (1 / s') + et fmt / 2 ∧ Val fmt.interchange (r.tpu k) (ρ : EReal) ∧
          Val fmt.interchange (r.cross fmt.interchange k X) (rnd fmt.interchange.format (g' * ρ))) := by
  obtain ⟨g', hg, hg0, hgr, hge⟩ := face_dist h hX
  obtain ⟨s', hs0, hse, htp⟩ := h.tpu
  have hu := uu_pos fmt; have het := et_pos fmt
  have hu1 : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  have hs := h.s0
  refine ⟨g', hg0, hgr, hge, ?_⟩
  have top : Val fmt.interchange (r.tpu k) ⊤ →
      (isNaN fmt.interchange (r.cross fmt.interchange k X) = true ∧ g' = 0 ∨
        Val fmt.interchange (r.cross fmt.interchange k X) ⊤) := by
    intro ht
    rcases hg0.eq_or_lt with h0 | h0
    · left; exact ⟨zero_mul_top (by rw [h0]; exact hg) ht, h0.symm⟩
    · right; exact mul_top (Or.inl ⟨g', h0, hg⟩) ht
  have hsu : uu fmt * s ≤ s / 10000 := by nlinarith only [hu1, hs]
  rcases htp with ⟨h0, ht⟩ | ⟨h0, ht⟩
  · left
    refine ⟨ht, ?_, top ht⟩
    rw [le_div_iff₀ hu]
    have := (abs_le.mp hse).1
    have h1 : s ≤ et fmt := by linarith only [this, hsu, h0, het, hs]
    nlinarith only [h1, hu1, hu, het, hs]
  · by_cases hth : |1 / s'| < th fmt
    · right
      obtain ⟨ρ, hρ, -, hρe⟩ := rnd_err hth
      have hq : 0 < 1 / s' := by positivity
      rw [abs_of_pos hq] at hρe
      have hρ0 := rnd_nonneg (F := fmt.interchange.format) hq.le
      rw [hρ] at hρ0 ht
      exact ⟨s', ρ, h0, hse, by exact_mod_cast hρ0, hρe, ht, mul_val hg ht⟩
    · left
      have hq : 0 < 1 / s' := by positivity
      have hinf : rnd fmt.interchange.format (1 / s') = ⊤ := by
        unfold rnd; rw [if_neg hth, if_neg (not_lt.mpr hq.le)]
      rw [hinf] at ht
      refine ⟨ht, ?_, top ht⟩
      rw [abs_of_pos hq] at hth; push Not at hth
      have h1 : th fmt * s' ≤ 1 := by rwa [le_div_iff₀ h0] at hth
      have h2 := k7 fmt
      have h3 := mul_le_mul_of_nonneg_right h2 h0.le
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 50 * et fmt)
      have h5 : uu fmt * s' ≤ 50 * et fmt := by linarith only [h3, h4]
      rw [le_div_iff₀ hu]
      have h6 := (abs_le.mp hse).1
      have h7 : s ≤ 101 / 100 * s' + et fmt := by linarith only [h6, hsu, het, hs]
      have h8 := mul_le_mul_of_nonneg_right h7 hu.le
      nlinarith only [h8, h5, het, hu1, hu]

/-- Before the computed crossing, the line hasn't passed the face. This is also
true when there is no crossing. -/
theorem before_cross {r : Ray fmt.interchange} {k : Fin 3} {q s T N : ℝ} (h : AxisOK r k q s T N) {X : ℤ}
    (hX : 0 ≤ X ∧ X < r.sz k) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (ht : isNaN fmt.interchange (r.cross fmt.interchange k X) = true ∨
      ∃ m, Val fmt.interchange (r.cross fmt.interchange k X) m ∧ (t : EReal) ≤ m) :
    t * s ≤ |(r.next k X : ℝ) - q| + 9 * (uu fmt * N) + rt fmt / 20 := by
  obtain ⟨g', hg0, -, hge, hc⟩ := cross_cases h hX
  have hu := uu_pos fmt; have het := et_pos fmt; have hr := rt_pos fmt
  have hu1 : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  have hg := abs_nonneg ((r.next k X : ℝ) - q)
  have huN : 0 ≤ uu fmt * N := mul_nonneg hu.le h.N0
  have hsT : t * s ≤ 201 / 100 * N := by
    have := mul_le_mul_of_nonneg_right htT h.s0; linarith only [this, h.sT]
  have small : s ≤ 110 * et fmt / uu fmt →
      t * s ≤ |(r.next k X : ℝ) - q| + 9 * (uu fmt * N) + rt fmt / 20 := by
    intro hs
    have := tiny_move fmt ht0 (by linarith only [htT, h.TC, cc_pos fmt]) h.s0 hs
    linarith only [this, hg, huN, hr]
  rcases hc with ⟨-, hs, -⟩ | ⟨s', ρ, hs', hse, hρ0, hρe, -, hv⟩
  · exact small hs
  by_cases hbig : 100 * et fmt ≤ uu fmt * s
  swap
  · apply small; push Not at hbig; rw [le_div_iff₀ hu]; linarith only [hbig, het]
  obtain ⟨m, hm, htm⟩ : ∃ m, Val fmt.interchange (r.cross fmt.interchange k X) m ∧ (t : EReal) ≤ m := by
    rcases ht with ht | ht
    · rw [hv.not_nan] at ht; exact absurd ht (by simp)
    · exact ht
  rw [hm.unique hv] at htm
  have hgρ : 0 ≤ g' * ρ := mul_nonneg hg0 hρ0
  have htχ : t ≤ g' * ρ + uu fmt * (g' * ρ) + et fmt / 2 := by
    by_cases hth : |g' * ρ| < th fmt
    · obtain ⟨y, hy, -, hye⟩ := rnd_err hth
      rw [hy, EReal.coe_le_coe_iff] at htm
      rw [abs_of_nonneg hgρ] at hye
      linarith only [htm, (abs_le.mp hye).2]
    · rw [abs_of_nonneg hgρ] at hth; push Not at hth
      have h1 : t ≤ th fmt := by
        have h2 := th_ge fmt; have h3 := cc_ge fmt; have h4 := h.TC
        have h5 : cc fmt ≤ cc fmt ^ 3 := by
          have : 1 ≤ cc fmt ^ 2 := one_le_pow₀ (by linarith only [h3])
          nlinarith only [this, h3]
        linarith only [htT, h4, h5, h2, h3]
      have := mul_nonneg hu.le hgρ
      linarith only [h1, hth, this, het]
  exact cross_upper hu hu1 het hse hbig h.eta.1 h.eta.2 (rt_small fmt).2 hρe hg hge hg0 htχ hsT h.N0

/-- After the computed crossing, the line has reached the face. -/
theorem after_cross {r : Ray fmt.interchange} {k : Fin 3} {q s T N : ℝ} (h : AxisOK r k q s T N) {X : ℤ}
    (hX : 0 ≤ X ∧ X < r.sz k) {t m : ℝ} (htT : t ≤ T)
    (hm : Val fmt.interchange (r.cross fmt.interchange k X) (m : EReal)) (hmt : m ≤ t) :
    |(r.next k X : ℝ) - q| ≤ t * s + 9 * (uu fmt * N) + rt fmt / 20 := by
  obtain ⟨g', hg0, -, hge, hc⟩ := cross_cases h hX
  have hu := uu_pos fmt; have het := et_pos fmt; have hr := rt_pos fmt
  have hηr := (rt_small fmt).2
  have hu1 : uu fmt ≤ 1 / 10000 := (uu_le fmt).trans (by norm_num)
  have hg := abs_nonneg ((r.next k X : ℝ) - q)
  have huN : 0 ≤ uu fmt * N := mul_nonneg hu.le h.N0
  rcases hc with ⟨-, -, ⟨hn, -⟩ | ht⟩ | ⟨s', ρ, hs', hse, hρ0, hρe, -, hv⟩
  · rw [hm.not_nan] at hn; exact absurd hn (by simp)
  · exact absurd (hm.unique ht) (EReal.coe_ne_top _)
  have hgρ : 0 ≤ g' * ρ := mul_nonneg hg0 hρ0
  have hy := hm.unique hv
  obtain ⟨y, hy', -, hye⟩ := rnd_err (rnd_real hy.symm)
  rw [hy', EReal.coe_eq_coe_iff] at hy
  rw [abs_of_nonneg hgρ, ← hy] at hye
  have htχ : g' * ρ - uu fmt * (g' * ρ) - et fmt / 2 ≤ t := by
    linarith only [(abs_le.mp hye).1, hmt]
  have ht0 : 0 ≤ t := by
    have := rnd_nonneg (F := fmt.interchange.format) hgρ
    rw [← hm.unique hv] at this
    exact le_trans (by exact_mod_cast this) hmt
  have hsT : t * s ≤ 201 / 100 * N := by
    have := mul_le_mul_of_nonneg_right htT h.s0; linarith only [this, h.sT]
  by_cases hbig : 100 * et fmt ≤ uu fmt * s
  · exact cross_lower hu hu1 het hse hbig h.eta.1 h.eta.2 hηr hρe hg hge hg0 htχ hsT h.N0
  · push Not at hbig
    -- a tiny slope: the face is at the start
    have h1 : uu fmt * s' ≤ 102 * et fmt := by
      have h2 := (abs_le.mp hse).2
      have h3 := mul_le_mul_of_nonneg_left (show s' ≤ s + uu fmt * s + et fmt / 2 by linarith only [h2]) hu.le
      nlinarith only [h3, hbig, hu1, het, hu, h.s0]
    have hs1 : s' * (1 / s') = 1 := by field_simp
    have hηs : et fmt * s' ≤ 1 / 100 := by
      have h2 := (abs_le.mp hse).2
      have h3 := h.eta.1
      have h4 : s' ≤ 2 * s + et fmt := by nlinarith only [h2, hu1, h.s0, het]
      have h5 := mul_le_mul_of_nonneg_left h4 het.le
      have h6 := (rt_small fmt).1
      nlinarith only [h5, h3, hu1, hηr, h6, het]
    have h2 : 9 / 10 ≤ s' * ρ := by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hρe).1 hs'.le
      have e1 : s' * -(uu fmt * (1 / s') + et fmt / 2) = -(uu fmt * (s' * (1 / s'))) - et fmt * s' / 2 := by ring
      have e2 : s' * (ρ - 1 / s') = s' * ρ - s' * (1 / s') := by ring
      rw [e1, e2, hs1] at this
      linarith only [this, hηs, hu1]
    have h3 : g' * (9 / 10) ≤ (t * (101 / 100) + et fmt) * s' := by
      have a1 := mul_le_mul_of_nonneg_left h2 hg0
      have a2 : g' * ρ ≤ t * (101 / 100) + et fmt := by
        nlinarith only [htχ, hu1, hgρ, het, ht0]
      have a3 := mul_le_mul_of_nonneg_right a2 hs'.le
      linarith only [a1, a3]
    have hcc := cc_ge fmt
    have h4 : t * (101 / 100) + et fmt ≤ 5 * cc fmt := by
      linarith only [htT, h.TC, hcc, hηr, (rt_small fmt).1]
    have h5 := tiny_move fmt (by positivity) h4 hs'.le (by rw [le_div_iff₀ hu]; linarith only [h1, het])
    have h6 := (abs_le.mp hge).1
    have h7 : uu fmt * |(r.next k X : ℝ) - q| ≤ |(r.next k X : ℝ) - q| / 10000 := by nlinarith only [hu1, hg]
    have h8 : 0 ≤ t * s := mul_nonneg ht0 h.s0
    linarith only [h6, h7, h5, h3, h8, huN, hr, hηr]

/-- Crossings of faces further away are later. -/
theorem cross_mono {r : Ray fmt.interchange} {k : Fin 3} {q s T N : ℝ} (h : AxisOK r k q s T N) {X X' : ℤ}
    (hX : 0 ≤ X ∧ X < r.sz k) (hX' : 0 ≤ X' ∧ X' < r.sz k)
    (hd : |(r.next k X : ℝ) - q| ≤ |(r.next k X' : ℝ) - q|) {m : ℝ}
    (hm : Val fmt.interchange (r.cross fmt.interchange k X) (m : EReal)) :
    ∃ m', Val fmt.interchange (r.cross fmt.interchange k X') m' ∧ (m : EReal) ≤ m' := by
  obtain ⟨g, -, hgr, -, hc⟩ := cross_cases h hX
  obtain ⟨g', -, hgr', -, hc'⟩ := cross_cases h hX'
  have hgg : g ≤ g' := by
    have := rnd_mono (F := fmt.interchange.format) hd
    rw [hgr, hgr'] at this; exact_mod_cast this
  rcases hc with ⟨-, -, ⟨hn, -⟩ | ht⟩ | ⟨-, ρ, -, -, hρ0, -, hρv, hv⟩
  · rw [hm.not_nan] at hn; exact absurd hn (by simp)
  · exact absurd (hm.unique ht) (EReal.coe_ne_top _)
  rcases hc' with ⟨ht, -⟩ | ⟨-, ρ', -, -, -, -, hρv', hv'⟩
  · exact absurd (hρv.unique ht) (EReal.coe_ne_top _)
  have : ρ = ρ' := EReal.coe_eq_coe_iff.mp (hρv.unique hρv')
  subst this
  refine ⟨_, hv', ?_⟩
  rw [hm.unique hv]
  exact rnd_mono (mul_le_mul_of_nonneg_right hgg hρ0)

/-- The computed crossing isn't negative. -/
lemma cross_nonneg {r : Ray fmt.interchange} {k : Fin 3} {q s T N : ℝ} (h : AxisOK r k q s T N) {X : ℤ}
    (hX : 0 ≤ X ∧ X < r.sz k) {m : EReal} (hm : Val fmt.interchange (r.cross fmt.interchange k X) m) : 0 ≤ m := by
  obtain ⟨g, hg0, -, -, hc⟩ := cross_cases h hX
  rcases hc with ⟨-, -, ⟨hn, -⟩ | ht⟩ | ⟨-, ρ, -, -, hρ0, -, -, hv⟩
  · rw [hm.not_nan] at hn; exact absurd hn (by simp)
  · rw [hm.unique ht]; exact le_top
  · rw [hm.unique hv]; exact rnd_nonneg (mul_nonneg hg0 hρ0)
end CellLists
