import CellLists.Cells

/-! A cell that holds something closer than the cutoff is visited by the query. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm

variable {fmt : DistanceAccuracy.Format}

lemma th_large (fmt : DistanceAccuracy.Format) {x : ℝ} (h : |x| ≤ 2 ^ 40 * cc fmt ^ 2) :
    |x| < th fmt := by
  have _h1 := th_ge fmt
  have h2 := cc_ge fmt
  have h3 : 0 < cc fmt ^ 2 := pow_pos (cc_pos fmt) 2
  have h4 : 2 ^ 20 * cc fmt ^ 3 = 2 ^ 20 * cc fmt * cc fmt ^ 2 := by ring
  have h5 : 2 ^ 40 * cc fmt ^ 2 < 2 ^ 20 * cc fmt * cc fmt ^ 2 :=
    mul_lt_mul_of_pos_right (by nlinarith) h3
  linarith

/-- Rounding of a nonnegative number that isn't huge. -/
lemma round_up (fmt : DistanceAccuracy.Format) {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2 ^ 40 * cc fmt ^ 2) :
    ∃ r : ℝ, rnd fmt.interchange.format x = (r : EReal) ∧ 0 ≤ r ∧
      r ≤ x + uu fmt * x + et fmt / 2 ∧ x - uu fmt * x - et fmt / 2 ≤ r := by
  obtain ⟨r, hr, -, he⟩ := rnd_err (th_large fmt (by rwa [abs_of_nonneg h0]))
  rw [abs_of_nonneg h0] at he
  have h1 := rnd_nonneg (F := fmt.interchange.format) h0
  rw [hr] at h1
  have := abs_le.mp he
  exact ⟨r, hr, by exact_mod_cast h1, by linarith, by linarith⟩

/-- Distance from a coordinate to the cube of a cell along one axis. -/
noncomputable def gapR (sz i : ℤ) (p : ℝ) : ℝ :=
  max ((face sz i : ℝ) - p) (max (p - (face sz i + 2)) 0)

lemma gapR_nonneg (sz i : ℤ) (p : ℝ) : 0 ≤ gapR sz i p := le_max_of_le_right (le_max_right _ _)

lemma faceGap_val {n i : ℤ} (_h1 : 1 ≤ n) (h : n ≤ maxint fmt) (hi : 0 ≤ i ∧ i < n)
    {w : fmt.interchange.Word} {p : ℝ} (hw : Val fmt.interchange w (p : EReal))
    (hp : -(n : ℝ) ≤ p ∧ p < n) :
    ∃ g : ℝ, Val fmt.interchange (faceGap fmt.interchange n i w) (g : EReal) ∧ 0 ≤ g ∧
      g ≤ gapR n i p + uu fmt * gapR n i p + et fmt / 2 ∧ gapR n i p ≤ 2 * cc fmt := by
  have hn : (n : ℝ) ≤ cc fmt := (Int.cast_le.mpr h).trans (maxint_le fmt)
  have hF1 : -(n : ℝ) ≤ (face n i : ℝ) := by
    have : -n ≤ face n i := by unfold face; omega
    exact_mod_cast this
  have hF2 : (face n i : ℝ) + 2 ≤ n := by
    have : face n i + 2 ≤ n := by unfold face; omega
    exact_mod_cast this
  have hcc := cc_ge fmt
  have hF : Val fmt.interchange (ofInt fmt.interchange (2 * i - n)) ((face n i : ℝ) : EReal) :=
    int_val fmt (abs_le.mpr ⟨by omega, by omega⟩)
  have hG : Val fmt.interchange (ofInt fmt.interchange (2 * i - n + 2)) (((face n i : ℝ) + 2 : ℝ) : EReal) := by
    have := int_val fmt (n := 2 * i - n + 2) (abs_le.mpr ⟨by omega, by omega⟩)
    have e : ((2 * i - n + 2 : ℤ) : ℝ) = (face n i : ℝ) + 2 := by unfold face; push_cast; ring
    rwa [e] at this
  have hA := sub_val hF hw
  have hB := sub_val hw hG
  have big : ∀ x : ℝ, |x| ≤ 2 * cc fmt → |x| ≤ 2 ^ 40 * cc fmt ^ 2 := by
    intro x hx; nlinarith
  have hu := uu_pos fmt
  have het := et_pos fmt
  have hz := rnd_zero (F := fmt.interchange.format)
  have hgb : gapR n i p ≤ 2 * cc fmt := by
    unfold gapR
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  rcases le_total (p : ℝ) (face n i) with hc | hc
  · obtain ⟨a, ha, ha0, ha1, -⟩ := round_up fmt (x := (face n i : ℝ) - p) (by linarith)
      (by have := big ((face n i : ℝ) - p) (by rw [abs_of_nonneg (by linarith)]; linarith)
          rwa [abs_of_nonneg (by linarith)] at this)
    obtain ⟨b, hb, -, -⟩ := rnd_err (F := fmt.interchange.format) (th_large fmt (big (p - (face n i + 2))
      (by rw [abs_of_nonpos (by linarith)]; linarith)))
    have hb0 : b ≤ 0 := by
      have := rnd_mono (F := fmt.interchange.format) (show p - ((face n i : ℝ) + 2) ≤ 0 by linarith)
      rw [hb, hz] at this; exact_mod_cast this
    rw [ha] at hA; rw [hb] at hB
    have hs := add_val (relu_val hA) (relu_val hB)
    rw [max_eq_left ha0, max_eq_right hb0, add_zero, rnd_rep (val_rep hA)] at hs
    refine ⟨a, hs, ha0, ?_, hgb⟩
    have : gapR n i p = (face n i : ℝ) - p := by
      unfold gapR; rw [max_eq_left]; exact max_le (by linarith) (by linarith)
    rw [this]; exact ha1
  · obtain ⟨a, ha, -, -⟩ := rnd_err (F := fmt.interchange.format) (th_large fmt (big ((face n i : ℝ) - p)
      (by rw [abs_of_nonpos (by linarith)]; linarith)))
    have ha0 : a ≤ 0 := by
      have := rnd_mono (F := fmt.interchange.format) (show (face n i : ℝ) - p ≤ 0 by linarith)
      rw [ha, hz] at this; exact_mod_cast this
    rw [ha] at hA
    rcases le_total p ((face n i : ℝ) + 2) with hd | hd
    · obtain ⟨b, hb, -, -⟩ := rnd_err (F := fmt.interchange.format) (th_large fmt (big (p - (face n i + 2))
        (by rw [abs_of_nonpos (by linarith)]; linarith)))
      have hb0 : b ≤ 0 := by
        have := rnd_mono (F := fmt.interchange.format) (show p - ((face n i : ℝ) + 2) ≤ 0 by linarith)
        rw [hb, hz] at this; exact_mod_cast this
      rw [hb] at hB
      have hs := add_val (relu_val hA) (relu_val hB)
      rw [max_eq_right ha0, max_eq_right hb0, add_zero, hz] at hs
      have hg0 := gapR_nonneg n i p
      exact ⟨0, hs, le_rfl, by nlinarith [mul_nonneg hu.le hg0], hgb⟩
    · obtain ⟨b, hb, hb0, hb1, -⟩ := round_up fmt (x := p - ((face n i : ℝ) + 2)) (by linarith)
        (by have := big (p - ((face n i : ℝ) + 2)) (by rw [abs_of_nonneg (by linarith)]; linarith)
            rwa [abs_of_nonneg (by linarith)] at this)
      rw [hb] at hB
      have hs := add_val (relu_val hA) (relu_val hB)
      rw [max_eq_right ha0, max_eq_left hb0, zero_add, rnd_rep (val_rep hB)] at hs
      refine ⟨b, hs, hb0, ?_, hgb⟩
      have : gapR n i p = p - ((face n i : ℝ) + 2) := by
        unfold gapR; rw [max_eq_right, max_eq_left] <;>
        first | linarith | exact le_max_of_le_left (by linarith)
      rw [this]; exact hb1

/-- The bounds of a query with a finite position, and which cells they include. -/
lemma queryBounds_val {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word}
    {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {p : Fin 3 → ℝ} {ρ : EReal}
    (hp : ∀ k, Val fmt.interchange (clampGrid fmt.interchange sz (fun k => mul fmt.interchange (pos k) h2) k) (p k : EReal))
    (hr : Val fmt.interchange (mul fmt.interchange cutoff h2) ρ) (hρ : 0 ≤ ρ) :
    ∃ b, queryBounds fmt.interchange sz h2 pos cutoff = .ok b ∧
      ∀ i, InBox sz i → (∀ k, ρ = ⊤ ∨ ∃ r : ℝ, ρ = r ∧
          rnd fmt.interchange.format (p k - r) < (((face (sz k) (i k) : ℝ) + 2 : ℝ) : EReal) ∧
          ((face (sz k) (i k) : ℝ) : EReal) ≤ rnd fmt.interchange.format (p k + r)) →
        ∀ k, b.1 k ≤ i k ∧ i k ≤ b.2 k := by
  -- values of the two sums, as extended reals
  have hv : ∀ k, ∃ a b : EReal,
      Val fmt.interchange (sub fmt.interchange (clampGrid fmt.interchange sz (fun k => mul fmt.interchange (pos k) h2) k)
        (mul fmt.interchange cutoff h2)) a ∧
      Val fmt.interchange (add fmt.interchange (clampGrid fmt.interchange sz (fun k => mul fmt.interchange (pos k) h2) k)
        (mul fmt.interchange cutoff h2)) b ∧
      ((ρ = ⊤ ∧ a = ⊥ ∧ b = ⊤) ∨ ∃ r : ℝ, ρ = r ∧ a = rnd fmt.interchange.format (p k - r) ∧
        b = rnd fmt.interchange.format (p k + r)) := by
    intro k
    by_cases ht : ρ = ⊤
    · subst ht; exact ⟨⊥, ⊤, sub_top (hp k) hr, add_top (hp k) hr, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · have hb : ρ ≠ ⊥ := by rintro rfl; exact absurd hρ (by simp)
      lift ρ to ℝ using ⟨ht, hb⟩
      exact ⟨_, _, sub_val (hp k) hr, add_val (hp k) hr, Or.inr ⟨ρ, rfl, rfl, rfl⟩⟩
  choose a b ha hb hab using hv
  have hpb : ∀ k, -(sz k : ℝ) ≤ p k ∧ p k < sz k := by
    intro k
    have hnn : ∃ v, Val fmt.interchange (mul fmt.interchange (pos k) h2) v := by
      apply val_of_not_nan
      by_contra hn
      have hn' := Bool.eq_true_of_not_eq_false hn
      have h1 := hp k
      rw [clampGrid, clamp_nan hn'] at h1
      rw [h1.not_nan] at hn'; exact absurd hn' (by simp)
    obtain ⟨v, hv⟩ := hnn
    obtain ⟨y, hy, h3, h4⟩ := clampGrid_top (x := fun k => mul fmt.interchange (pos k) h2) hs (k := k) hv
    have := EReal.coe_eq_coe_iff.mp ((hp k).unique hy)
    rw [this]; exact ⟨h3, h4⟩
  -- the clamped sums are real
  have hlo : ∀ k, ∃ y : ℝ, (y : EReal) = max (a k) ((-(sz k : ℝ) : ℝ) : EReal) ∧ y ≤ sz k := by
    intro k
    have h1 : ((-(sz k : ℝ) : ℝ) : EReal) ≤ max (a k) ((-(sz k : ℝ) : ℝ) : EReal) := le_max_right _ _
    have hszle : ((-(sz k : ℝ) : ℝ) : EReal) ≤ ((sz k : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      have : (1 : ℝ) ≤ sz k := by exact_mod_cast (hs k).1
      linarith
    have h2 : max (a k) ((-(sz k : ℝ) : ℝ) : EReal) ≤ ((sz k : ℝ) : EReal) := by
      refine max_le ?_ hszle
      rcases hab k with ⟨-, h, -⟩ | ⟨r, hr', h, -⟩
      · rw [h]; exact bot_le
      · rw [h]
        have hr0 : 0 ≤ r := by rw [hr'] at hρ; exact_mod_cast hρ
        exact rnd_le (int_rep fmt (abs_le.mpr ⟨by linarith [(hs k).1, (hs k).2], (hs k).2⟩))
          (by linarith [(hpb k).2])
    generalize max (a k) ((-(sz k : ℝ) : ℝ) : EReal) = w at h1 h2
    have hne : w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
    have hnb : w ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
    lift w to ℝ using ⟨hne, hnb⟩
    exact ⟨w, rfl, EReal.coe_le_coe_iff.mp h2⟩
  have hhi : ∀ k, ∃ y : ℝ, (y : EReal) = min (b k) (hiR fmt (sz k) : EReal) ∧ -(sz k : ℝ) ≤ y := by
    intro k
    have hsp := hiR_spec (hs k).1 (hs k).2
    have h2 : min (b k) (hiR fmt (sz k) : EReal) ≤ (hiR fmt (sz k) : EReal) := min_le_right _ _
    have h1 : ((-(sz k : ℝ) : ℝ) : EReal) ≤ min (b k) (hiR fmt (sz k) : EReal) := by
      refine le_min ?_ (EReal.coe_le_coe_iff.mpr (lo_le_hi (hs k).1 (hs k).2))
      rcases hab k with ⟨-, -, h⟩ | ⟨r, hr', -, h⟩
      · rw [h]; exact le_top
      · rw [h]
        have hr0 : 0 ≤ r := by rw [hr'] at hρ; exact_mod_cast hρ
        have hrep := int_rep fmt (n := -sz k) (abs_le.mpr ⟨by linarith [(hs k).2], by linarith [(hs k).1, (hs k).2]⟩)
        push_cast at hrep
        exact le_rnd hrep (by linarith [(hpb k).1])
    generalize min (b k) (hiR fmt (sz k) : EReal) = w at h1 h2
    have hne : w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) h2
    have hnb : w ≠ ⊥ := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h1
    lift w to ℝ using ⟨hne, hnb⟩
    exact ⟨w, rfl, EReal.coe_le_coe_iff.mp h1⟩
  choose lo hlo1 hlo2 using hlo
  choose hi hhi1 hhi2 using hhi
  have e1 := round2grid_ok hs (y := lo) (x := fun k => jmax fmt.interchange (sub fmt.interchange
      (clampGrid fmt.interchange sz (fun k => mul fmt.interchange (pos k) h2) k) (mul fmt.interchange cutoff h2))
      (gridLo fmt.interchange (sz k)))
    (fun k => by rw [hlo1]; exact jmax_val (ha k) (gridLo_val (hs k).1 (hs k).2))
    (fun k => ⟨EReal.coe_le_coe_iff.mp (hlo1 k ▸ le_max_right _ _), hlo2 k⟩)
  have e2 := round2grid_ok hs (y := hi) (x := fun k => jmin fmt.interchange (add fmt.interchange
      (clampGrid fmt.interchange sz (fun k => mul fmt.interchange (pos k) h2) k) (mul fmt.interchange cutoff h2))
      (gridHi fmt.interchange (sz k)))
    (fun k => by rw [hhi1]; exact jmin_val (hb k) (hiR_spec (hs k).1 (hs k).2).1)
    (fun k => ⟨hhi2 k, (EReal.coe_le_coe_iff.mp (hhi1 k ▸ min_le_right _ _)).trans
      (hiR_spec (hs k).1 (hs k).2).2.1.le⟩)
  refine ⟨(fun k => cellOf (sz k) (lo k), fun k => cellOf (sz k) (hi k)), ?_, ?_⟩
  · unfold queryBounds; dsimp only; rw [e1, e2]; rfl
  · intro i hi' hcond k
    have hik := hi' k
    have hF1 : -(sz k : ℝ) ≤ (face (sz k) (i k) : ℝ) := by
      have : -(sz k) ≤ face (sz k) (i k) := by unfold face; omega
      exact_mod_cast this
    have hF2 : (face (sz k) (i k) : ℝ) + 2 ≤ sz k := by
      have : face (sz k) (i k) + 2 ≤ sz k := by unfold face; omega
      exact_mod_cast this
    constructor
    · refine Int.lt_add_one_iff.mp (cellOf_lt.mpr ?_)
      have e : ((face (sz k) (i k + 1) : ℤ) : ℝ) = (face (sz k) (i k) : ℝ) + 2 := by
        unfold face; push_cast; ring
      rw [e, ← EReal.coe_lt_coe_iff, hlo1]
      refine max_lt ?_ (EReal.coe_lt_coe_iff.mpr (by linarith))
      rcases hab k with ⟨-, h, -⟩ | ⟨r, hr', h, -⟩
      · rw [h]; exact EReal.bot_lt_coe _
      · rcases hcond k with h' | ⟨r', hr'', h', -⟩
        · rw [h'] at hr'; exact absurd hr'.symm (EReal.coe_ne_top _)
        · have : r = r' := EReal.coe_eq_coe_iff.mp (hr'.symm.trans hr'')
          rw [h, this]; exact h'
    · refine le_cellOf.mpr ?_
      rw [← EReal.coe_le_coe_iff, hhi1]
      refine le_min ?_ (EReal.coe_le_coe_iff.mpr (by linarith [(hiR_spec (hs k).1 (hs k).2).2.2.1]))
      rcases hab k with ⟨-, -, h⟩ | ⟨r, hr', -, h⟩
      · rw [h]; exact le_top
      · rcases hcond k with h' | ⟨r', hr'', -, h'⟩
        · rw [h'] at hr'; exact absurd hr'.symm (EReal.coe_ne_top _)
        · have : r = r' := EReal.coe_eq_coe_iff.mp (hr'.symm.trans hr'')
          rw [h, this]; exact h'
end CellLists
