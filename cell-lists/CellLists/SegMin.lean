import Mathlib

/-! The closest point of a line, computed. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
abbrev E3' := EuclideanSpace ℝ (Fin 3)

/-! ### The closest point of a line, computed -/

/-- The projection onto an interval of the line is almost optimal. -/
lemma project_long {W D : E3'} {u r e T t K : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1 / 10000)
    (hD : |‖D‖ - 1| ≤ 6 * u) (hr : |r - inner ℝ W D| ≤ e) (hW : ‖W‖ ≤ K)
    (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖W - (max 0 (min r T)) • D‖ ≤ ‖W - t • D‖ + (e + 25 / 2 * u * K) * (101 / 100) := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hW
  have hD' := abs_le.mp hD
  have hDn : 0 < ‖D‖ := by linarith
  have hDu : ‖D‖ ≤ 101 / 100 := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = ‖D‖ ^ 2 := ⟨_, rfl⟩
  have hn0 : 0 < n := hn ▸ pow_pos hDn 2
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = inner ℝ W D / n := ⟨_, rfl⟩
  have hτn : inner ℝ W D = τ * n := by rw [hτ]; field_simp
  -- the exact projection is optimal
  have hexp : ∀ s : ℝ, ‖W - s • D‖ ^ 2 = ‖W‖ ^ 2 - τ ^ 2 * n + n * (s - τ) ^ 2 := by
    intro s
    rw [norm_sub_sq_real, inner_smul_right, hτn, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← hn]; ring
  have hT : 0 ≤ T := ht0.trans htT
  have hopt : ‖W - (max 0 (min τ T)) • D‖ ≤ ‖W - t • D‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hexp, hexp]
    have : (max 0 (min τ T) - τ) ^ 2 ≤ (t - τ) ^ 2 := by
      rcases le_total τ 0 with h | h
      · rw [min_eq_left (h.trans hT), max_eq_left h]; nlinarith
      · rcases le_total τ T with h' | h'
        · rw [min_eq_left h', max_eq_right h, sub_self]; nlinarith [sq_nonneg (t - τ)]
        · rw [min_eq_right h', max_eq_right hT]; nlinarith
    have := mul_le_mul_of_nonneg_left this hn0.le
    linarith
  -- the computed one is close to it
  have hcl : |max 0 (min r T) - max 0 (min τ T)| ≤ |r - τ| := by
    rw [max_comm 0, max_comm 0]
    exact (abs_max_sub_max_le_abs _ _ _).trans (abs_min_sub_min_le_max _ _ _ _ |>.trans (by simp))
  have hin : |inner ℝ W D| ≤ K * (101 / 100) :=
    (abs_real_inner_le_norm W D).trans (mul_le_mul hW hDu hDn.le hK)
  have hrτ : |r - τ| ≤ e + 25 / 2 * u * K := by
    have e1 : inner ℝ W D - τ = τ * (n - 1) := by rw [hτn]; ring
    have h1 : |n - 1| ≤ 121 / 10 * u := by
      rw [hn]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h2 := abs_le.mp h1
    have h3 : |τ| * n ≤ K * (101 / 100) := by
      rw [hτn, abs_mul, abs_of_pos hn0] at hin; exact hin
    have h4 : |τ| ≤ K * (102 / 100) := by
      have := abs_nonneg τ
      by_contra hc; push Not at hc
      nlinarith
    -- (102/100) * (121/10) = 12.342, so 12.5 suffices here.
    have h5 : |inner ℝ W D - τ| ≤ 25 / 2 * u * K := by
      rw [e1, abs_mul]
      have := mul_le_mul h4 h1 (abs_nonneg _) (by positivity)
      have : 0 ≤ K * u := by positivity
      linarith
    have := abs_sub_le r (inner ℝ W D) τ
    linarith
  have e2 : W - (max 0 (min r T)) • D = (W - (max 0 (min τ T)) • D) + (max 0 (min τ T) - max 0 (min r T)) • D := by
    module
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add hopt ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
  exact mul_le_mul (hcl.trans hrτ) hDu hDn.le (by have := abs_nonneg (r - τ); linarith)
end CellLists
