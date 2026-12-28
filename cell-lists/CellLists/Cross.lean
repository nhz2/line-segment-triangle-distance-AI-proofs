import CellLists.Visited

/-! Real arithmetic for the distance along a line to a face of a cell. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm

/-! ### More constants -/

set_option exponentiation.threshold 2048 in
lemma k4 (fmt : DistanceAccuracy.Format) : et fmt ≤ uu fmt ^ 3 * (mm fmt / 64) ^ 2 := by
  have h : et fmt ≤ uu fmt ^ 3 * (fmt.rootLower / 64) ^ 2 := by
    rw [et_eq, uu_eq]
    cases fmt <;> norm_num [DistanceAccuracy.Format.leastSubnormal, DistanceAccuracy.Format.rho,
      DistanceAccuracy.Format.rootLower]
  have h0 : 0 ≤ fmt.rootLower := by cases fmt <;> norm_num [DistanceAccuracy.Format.rootLower]
  have h1 := pow_le_pow_left₀ (by positivity : 0 ≤ fmt.rootLower / 64)
    (div_le_div_of_nonneg_right (rootLower_le_mm fmt) (by norm_num : (0:ℝ) ≤ 64)) 2
  exact h.trans (mul_le_mul_of_nonneg_left h1 (pow_nonneg (uu_pos fmt).le 3))

set_option exponentiation.threshold 2048 in
/-- `floatmin(F)^(1/4)` is much smaller than the unit roundoff. -/
lemma k6 (fmt : DistanceAccuracy.Format) : 100 * mm fmt ≤ uu fmt := by
  have h : fourthRoot fmt.leastNormal ≤ fmt.rho / 100 := by
    have h0 : 0 ≤ fmt.leastNormal := by cases fmt <;> norm_num [DistanceAccuracy.Format.leastNormal]
    have h1 : 0 ≤ fmt.rho / 100 := by cases fmt <;> norm_num [DistanceAccuracy.Format.rho]
    apply (pow_le_pow_iff_left₀ (fourthRoot_nonneg _) h1 (by decide : (4:ℕ) ≠ 0)).mp
    rw [fourthRoot_pow_four h0]
    cases fmt <;> norm_num [DistanceAccuracy.Format.leastNormal, DistanceAccuracy.Format.rho]
  rw [mm_eq, uu_eq]; linarith

set_option exponentiation.threshold 2048 in
lemma k7 (fmt : DistanceAccuracy.Format) : uu fmt ≤ 50 * et fmt * th fmt := by
  rw [uu_eq, et_eq]
  cases fmt <;> norm_num [th, DistanceAccuracy.Format.leastSubnormal, DistanceAccuracy.Format.rho,
    DistanceAccuracy.Format.interchange, fp32, fp64,
    FP.IEEE.binary32, FP.IEEE.binary64, FP.IEEE.Format.overflowThreshold]

lemma k5 (fmt : DistanceAccuracy.Format) : 1 ≤ rt fmt * th fmt := by
  have h1 := k7 fmt; have h2 := k2 fmt; have h3 := mm_le_one fmt; have h4 := mm_pos fmt
  have hu := uu_pos fmt; have hr := rt_pos fmt; have hr2 := rt_sq fmt
  have hth : 0 < th fmt := lt_of_lt_of_le (by have := cc_pos fmt; positivity) (th_ge fmt)
  have h5 : 1000 * rt fmt ≤ uu fmt / 64 := by nlinarith
  have h6 : 1000 * rt fmt * 64 ≤ 50 * rt fmt ^ 2 * th fmt := by rw [hr2]; linarith
  have h7 : rt fmt * (1000 * 64) ≤ rt fmt * (50 * (rt fmt * th fmt)) := by nlinarith
  have := le_of_mul_le_mul_left h7 hr
  linarith

/-- For a direction with a tiny slope, nothing moves. `r` is the root of `η`. -/
lemma tiny_move (fmt : DistanceAccuracy.Format) {a t : ℝ} (_ht0 : 0 ≤ t) (ht : t ≤ 5 * cc fmt)
    (ha0 : 0 ≤ a) (ha : a ≤ 110 * et fmt / uu fmt) : t * a ≤ rt fmt / 100 := by
  have hu := uu_pos fmt; have hr := rt_pos fmt; have hr2 := rt_sq fmt; have hc := cc_pos fmt
  have h1 : t * a ≤ 5 * cc fmt * (110 * et fmt / uu fmt) := mul_le_mul ht ha ha0 (by linarith)
  refine h1.trans ?_
  have h3 := k3 fmt; have h6 := k6 fmt
  have e : 5 * cc fmt * (110 * et fmt / uu fmt) = 550 * (rt fmt * (rt fmt * cc fmt)) / uu fmt := by
    rw [← hr2]; ring
  rw [e, div_le_iff₀ hu]
  have : rt fmt * (rt fmt * cc fmt) ≤ rt fmt * (uu fmt / 100000) :=
    mul_le_mul_of_nonneg_left (by linarith) hr.le
  have := mul_pos hr hu
  linarith

/-! ### Crossing a face

`a` is the speed along the axis, `g` is the distance to the face, and `t` is a
distance along the line. `a'`, `ρ`, and `g'` are the rounded `a`, `1/a'`, and `g`. -/

lemma speed_arith {u η a a' ρ : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) (hη : 0 < η)
    (ha' : |a' - a| ≤ u * a + η / 2) (hbig : 100 * η ≤ u * a)
    (hηa : η * a ≤ u / 1000) (hρ : |ρ - 1 / a'| ≤ u * (1 / a') + η / 2) :
    0 < a ∧ 0 < a' ∧ a * ρ ≤ 1 + 21 / 10 * u ∧ 1 - 21 / 10 * u ≤ a * ρ := by
  have ha : 0 < a := by
    by_contra hc; push Not at hc
    nlinarith
  have h1 := abs_le.mp ha'; have h2 := abs_le.mp hρ
  have hua : 0 < u * a := mul_pos hu ha
  have hua1 : u * a ≤ a / 10000 := by nlinarith
  have ha0 : 0 < a' := by linarith
  have hi : a' * (1 / a') = 1 := by field_simp
  have hq : 0 < 1 / a' := by positivity
  have hηa' : η * a' ≤ u / 500 := by nlinarith
  -- `a' * ρ` is close to 1
  have k1 : a' * ρ ≤ 1 + u + u / 1000 := by
    have := mul_le_mul_of_nonneg_left (show ρ ≤ 1 / a' + (u * (1 / a') + η / 2) by linarith) ha0.le
    have e : a' * (1 / a' + (u * (1 / a') + η / 2)) = a' * (1 / a') + u * (a' * (1 / a')) + η * a' / 2 := by ring
    rw [e, hi] at this; linarith
  have k2 : 1 - u - u / 1000 ≤ a' * ρ := by
    have := mul_le_mul_of_nonneg_left (show 1 / a' - (u * (1 / a') + η / 2) ≤ ρ by linarith) ha0.le
    have e : a' * (1 / a' - (u * (1 / a') + η / 2)) = a' * (1 / a') - u * (a' * (1 / a')) - η * a' / 2 := by ring
    rw [e, hi] at this; linarith
  have hρ0 : 0 < ρ := by
    by_contra hc; push Not at hc; nlinarith
  have hap : 0 < a' * ρ := mul_pos ha0 hρ0
  have hup : u * (a * ρ) = a * ρ * u := by ring
  have m1 : (a - 201 / 200 * (u * a)) * ρ ≤ a' * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0.le
  have m2 : a' * ρ ≤ (a + 201 / 200 * (u * a)) * ρ := mul_le_mul_of_nonneg_right (by linarith) hρ0.le
  have hx : 0 < a * ρ := mul_pos ha hρ0
  have hx2 : a * ρ ≤ 11 / 10 := by nlinarith
  have hu2 : u * u ≤ u / 10000 := by nlinarith
  refine ⟨ha, ha0, ?_, ?_⟩
  · have e : (a - 201 / 200 * (u * a)) * ρ = (a * ρ) * (1 - 201 / 200 * u) := by ring
    rw [e] at m1
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : 0 < 1 - 201 / 200 * u)
    nlinarith
  · have e : (a + 201 / 200 * (u * a)) * ρ = (a * ρ) * (1 + 201 / 200 * u) := by ring
    rw [e] at m2
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc (by linarith : 0 < 1 + 201 / 200 * u)
    nlinarith

/-- Before the crossing, the line hasn't passed the face. -/
lemma cross_upper {u η r a a' ρ g g' t N : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) (hη : 0 < η)
    (ha' : |a' - a| ≤ u * a + η / 2) (hbig : 100 * η ≤ u * a)
    (hηa : η * a ≤ u / 1000) (hηa2 : η * a ≤ r / 100) (hηr : η ≤ r / 1000)
    (hρ : |ρ - 1 / a'| ≤ u * (1 / a') + η / 2)
    (hg0 : 0 ≤ g) (hg' : |g' - g| ≤ u * g + η / 2) (hg0' : 0 ≤ g')
    (ht : t ≤ g' * ρ + u * (g' * ρ) + η / 2) (htN : t * a ≤ 201 / 100 * N) (hN : 0 ≤ N) :
    t * a ≤ g + 9 * (u * N) + r / 20 := by
  obtain ⟨ha, -, hp, -⟩ := speed_arith hu hu1 hη ha' hbig hηa hρ
  have huN : 0 ≤ u * N := mul_nonneg hu.le hN
  rcases le_or_gt (201 / 100 * N) g with hc | hc
  · linarith
  have h1 := mul_le_mul_of_nonneg_right ht ha.le
  have e : (g' * ρ + u * (g' * ρ) + η / 2) * a = g' * ((a * ρ) * (1 + u)) + η * a / 2 := by ring
  rw [e] at h1
  have hu2 : u * u ≤ u / 10000 := by nlinarith
  have h2 : (a * ρ) * (1 + u) ≤ 1 + 32 / 10 * u := by
    have := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 1 + u); nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hg0'
  have h4 := (abs_le.mp hg').2
  have h5 := mul_le_mul_of_nonneg_right (show g' ≤ g + u * g + η / 2 by linarith) (by linarith : 0 ≤ 1 + 32 / 10 * u)
  have h6 : u * g ≤ 201 / 100 * (u * N) := by nlinarith
  have h7 : u * (u * g) ≤ u * g / 10000 := by nlinarith [mul_nonneg hu.le hg0]
  have h8 : η * u ≤ η := by nlinarith
  nlinarith

/-- After the crossing, the line has reached the face. -/
lemma cross_lower {u η r a a' ρ g g' t N : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 10000) (hη : 0 < η)
    (ha' : |a' - a| ≤ u * a + η / 2) (hbig : 100 * η ≤ u * a)
    (hηa : η * a ≤ u / 1000) (hηa2 : η * a ≤ r / 100) (hηr : η ≤ r / 1000)
    (hρ : |ρ - 1 / a'| ≤ u * (1 / a') + η / 2)
    (hg0 : 0 ≤ g) (hg' : |g' - g| ≤ u * g + η / 2) (hg0' : 0 ≤ g')
    (ht : g' * ρ - u * (g' * ρ) - η / 2 ≤ t) (htN : t * a ≤ 201 / 100 * N) (hN : 0 ≤ N) :
    g ≤ t * a + 9 * (u * N) + r / 20 := by
  obtain ⟨ha, -, -, hp⟩ := speed_arith hu hu1 hη ha' hbig hηa hρ
  have huN : 0 ≤ u * N := mul_nonneg hu.le hN
  have hr0 : 0 < r := by linarith
  have h1 := mul_le_mul_of_nonneg_right ht ha.le
  have e : (g' * ρ - u * (g' * ρ) - η / 2) * a = g' * ((a * ρ) * (1 - u)) - η * a / 2 := by ring
  rw [e] at h1
  have hu2 : u * u ≤ u / 10000 := by nlinarith
  have h2 : 1 - 32 / 10 * u ≤ (a * ρ) * (1 - u) := by
    have := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 1 - u); nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hg0'
  have h4 := (abs_le.mp hg').1
  have h5 := mul_le_mul_of_nonneg_right (show g - u * g - η / 2 ≤ g' by linarith) (by linarith : 0 ≤ 1 - 32 / 10 * u)
  have h7 : 0 ≤ u * (u * g) := mul_nonneg hu.le (mul_nonneg hu.le hg0)
  have h8 : 0 ≤ η * u := mul_nonneg hη.le hu.le
  have h9 : g - 42 / 10 * (u * g) ≤ t * a + r / 100 := by nlinarith
  have h10 : u * g ≤ g / 10000 := by nlinarith
  have h11 : g ≤ 202 / 100 * N + r / 50 := by linarith
  have h12 : u * g ≤ 202 / 100 * (u * N) + u * r / 50 := by nlinarith
  have h13 : u * r ≤ r / 10000 := by nlinarith
  linarith
end CellLists
