import CellLists.CellPass

/-! A cell that holds something closer than the cutoff is visited by the query. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm

variable {fmt : DistanceAccuracy.Format}

lemma rt_small (fmt : DistanceAccuracy.Format) : rt fmt ≤ 1 / 1000 ∧ et fmt ≤ rt fmt / 1000 := by
  have h1 := k2 fmt; have h2 := uu_le fmt; have h3 := mm_le_one fmt; have h4 := mm_pos fmt
  have h5 := uu_pos fmt; have h6 := rt_pos fmt; have h7 := rt_sq fmt
  have h8 : uu fmt * (mm fmt / 64) ≤ 1 := by
    have : uu fmt ≤ 1 := h2.trans (by norm_num)
    nlinarith
  have h9 : rt fmt ≤ 1 / 1000 := by linarith
  exact ⟨h9, by nlinarith⟩

/-- One rounded square of a gap. -/
lemma sq_arith {u η a g G s : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 1000) (hη0 : 0 < η) (hη1 : η ≤ 1 / 1000)
    (hg : 0 ≤ g) (hG : 0 ≤ G) (hGa : G ≤ a) (h : g ≤ G + u * G + η / 2)
    (e : s ≤ g * g + u * (g * g) + η / 2) : s ≤ G ^ 2 * (1 + u) ^ 3 + 4 * a * η + 3 * η := by
  have ha : 0 ≤ a := hG.trans hGa
  have p1 : g * g ≤ (G * (1 + u) + η / 2) * (G * (1 + u) + η / 2) :=
    mul_self_le_mul_self hg (by linarith)
  have p0 : G * (1 + u) ≤ 2 * a := by nlinarith
  have p2 : G * (1 + u) * η ≤ 2 * a * η := mul_le_mul_of_nonneg_right p0 hη0.le
  have p2' : η * η ≤ 1 * η := mul_le_mul_of_nonneg_right (by linarith) hη0.le
  have p3 : g * g ≤ G ^ 2 * (1 + u) ^ 2 + 2 * a * η + η := by linarith
  have p4 := mul_le_mul_of_nonneg_right p3 (by linarith : (0:ℝ) ≤ 1 + u)
  have p5 : (2 * a * η + η) * u ≤ (2 * a * η + η) * 1 :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have p6 : (G ^ 2 * (1 + u) ^ 2 + 2 * a * η + η) * (1 + u) =
      G ^ 2 * (1 + u) ^ 3 + (2 * a * η + η) + (2 * a * η + η) * u := by ring
  linarith

lemma pow5_arith {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1 / 1000) : (1 + u) ^ 5 ≤ 1 + 6 * u := by
  have p2 : u ^ 2 ≤ u / 1000 := by nlinarith
  have q : ∀ n, u ^ (n + 1) ≤ u := fun n => by
    rw [pow_succ]; exact mul_le_of_le_one_left hu.le (pow_le_one₀ hu.le (by linarith))
  have p3 : u ^ 3 ≤ u / 1000 := by
    have : u ^ 3 = u ^ 2 * u := by ring
    nlinarith [q 1]
  have p4 : u ^ 4 ≤ u / 1000 := by
    have : u ^ 4 = u ^ 3 * u := by ring
    nlinarith [q 2]
  have p5 : u ^ 5 ≤ u / 1000 := by
    have : u ^ 5 = u ^ 4 * u := by ring
    nlinarith [q 3]
  have : (1 + u) ^ 5 = 1 + 5 * u + 10 * u ^ 2 + 10 * u ^ 3 + 5 * u ^ 4 + u ^ 5 := by ring
  linarith

/-- The rounded sum of the rounded squares. -/
lemma sum_arith {u η a G0 G1 G2 s0 s1 s2 t1 S : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1 / 1000) (hη0 : 0 < η) (ha : 0 ≤ a)
    (hG : G0 ^ 2 + G1 ^ 2 + G2 ^ 2 ≤ a ^ 2)
    (k0 : s0 ≤ G0 ^ 2 * (1 + u) ^ 3 + 4 * a * η + 3 * η)
    (k1 : s1 ≤ G1 ^ 2 * (1 + u) ^ 3 + 4 * a * η + 3 * η)
    (k2 : s2 ≤ G2 ^ 2 * (1 + u) ^ 3 + 4 * a * η + 3 * η)
    (et : t1 ≤ (s2 + s1) + u * (s2 + s1) + η / 2) (eS : S ≤ (t1 + s0) + u * (t1 + s0) + η / 2) :
    S ≤ a ^ 2 * (1 + 6 * u) + 24 * a * η + 20 * η := by
  obtain ⟨W, hW⟩ : ∃ W, W = 4 * a * η + 3 * η := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = (G2 ^ 2 + G1 ^ 2) * (1 + u) ^ 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = G0 ^ 2 * (1 + u) ^ 3 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have h1u : (0:ℝ) ≤ 1 + u := by linarith
  have hsum : s2 + s1 ≤ A + 2 * W := by rw [hA, hW]; linarith
  have ht1 : t1 ≤ (A + 2 * W) * (1 + u) + η / 2 := by
    have := mul_le_mul_of_nonneg_right hsum h1u; linarith
  have hs0 : s0 ≤ B * (1 + u) + W := by
    have : 0 ≤ B * u := mul_nonneg hB0 hu.le
    rw [← hB] at k0; linarith
  have hS1 : S ≤ ((A + 2 * W) * (1 + u) + η / 2 + (B * (1 + u) + W)) * (1 + u) + η / 2 := by
    have := mul_le_mul_of_nonneg_right (add_le_add ht1 hs0) h1u
    linarith
  have w1 : u * W ≤ W / 1000 := by nlinarith
  have w2 : u * (u * W) ≤ W / 1000 := by
    have := mul_le_mul_of_nonneg_left w1 hu.le; nlinarith
  have w3 : u * η ≤ η / 1000 := by nlinarith
  have e1 : ((A + 2 * W) * (1 + u) + η / 2 + (B * (1 + u) + W)) * (1 + u) + η / 2 =
      (G0 ^ 2 + G1 ^ 2 + G2 ^ 2) * (1 + u) ^ 5 + (3 * W + 5 * (u * W) + 2 * (u * (u * W)))
        + η + u * η / 2 := by rw [hA, hB]; ring
  have := mul_le_mul hG (pow5_arith hu hu1) (by positivity) (by positivity)
  rw [e1] at hS1
  have : 6 * W = 24 * (a * η) + 18 * η := by rw [hW]; ring
  linarith

/-- Real arithmetic behind the cube test. -/
lemma cube_arith {u q η a M S r : ℝ}
    (hu : 0 < u) (hu1 : u ≤ 1 / 1000) (hq : 0 < q) (hη : q ^ 2 = η) (hηq : η ≤ q / 1000)
    (ha : 0 ≤ a) (haM : a ≤ 4 * M)
    (hS3 : S ≤ a ^ 2 * (1 + 6 * u) + 24 * a * η + 20 * η)
    (hr : (a + 30 * u * M + 10 * q) - u * (a + 30 * u * M + 10 * q) - η / 2 ≤ r) :
    S ≤ r * r * (1 - u) - η / 2 ∧ a + 25 * u * M + 9 * q ≤ r := by
  have hM : 0 ≤ M := by linarith
  have hη0 : 0 < η := hη ▸ pow_pos hq 2
  have huM : 0 ≤ u * M := mul_nonneg hu.le hM
  have hua : u * a ≤ 4 * (u * M) := by nlinarith
  have hr1 : a + 25 * u * M + 9 * q ≤ r := by
    have w1 : u * (30 * u * M) ≤ 30 * u * M / 1000 := by nlinarith
    have w2 : u * (10 * q) ≤ q / 100 := by nlinarith
    linarith
  refine ⟨?_, hr1⟩
  have hr2 : a * (1 + 6 * u) + 9 * q ≤ r := by linarith
  have hr3 : (a * (1 + 6 * u) + 9 * q) * (a * (1 + 6 * u) + 9 * q) ≤ r * r :=
    mul_self_le_mul_self (by positivity) hr2
  have hr4 : a ^ 2 * (1 + 12 * u) + 18 * (q * a) + 81 * η ≤ r * r := by
    have z1 : 0 ≤ a ^ 2 * u ^ 2 := by positivity
    have z2 : 0 ≤ a * u * q := by positivity
    have : (a * (1 + 6 * u) + 9 * q) * (a * (1 + 6 * u) + 9 * q) =
      a ^ 2 * (1 + 12 * u) + 18 * (q * a) + 81 * η + 36 * (a ^ 2 * u ^ 2) + 108 * (a * u * q) := by
      rw [← hη]; ring
    linarith
  have hr5 := mul_le_mul_of_nonneg_right hr4 (by linarith : (0:ℝ) ≤ 1 - u)
  have b0 : 0 ≤ a ^ 2 * u := by positivity
  have b1 : a ^ 2 * u * u ≤ a ^ 2 * u / 1000 := by nlinarith
  have hqa : 0 ≤ q * a := mul_nonneg hq.le ha
  have b2 : (q * a) * u ≤ (q * a) / 1000 := by nlinarith
  have b3 : η * u ≤ η / 1000 := by nlinarith
  have y2 : a * η ≤ (q * a) / 1000 := by
    have := mul_le_mul_of_nonneg_left hηq ha; linarith
  have e : (a ^ 2 * (1 + 12 * u) + 18 * (q * a) + 81 * η) * (1 - u) =
    a ^ 2 + 11 * (a ^ 2 * u) - 12 * (a ^ 2 * u * u) + 18 * (q * a) - 18 * ((q * a) * u) + 81 * η
      - 81 * (η * u) := by ring
  rw [e] at hr5
  linarith

lemma square_up {w : fmt.interchange.Word} {x : ℝ} (h : Val fmt.interchange w (x : EReal))
    (h0 : 0 ≤ x) (hx : x ≤ 4 * cc fmt) :
    ∃ y : ℝ, Val fmt.interchange (square fmt.interchange w) (y : EReal) ∧ 0 ≤ y ∧
      y ≤ x * x + uu fmt * (x * x) + et fmt / 2 := by
  have h1 : x * x ≤ (4 * cc fmt) * (4 * cc fmt) := mul_self_le_mul_self h0 hx
  obtain ⟨r, hr, hr0, hr1, -⟩ := round_up fmt (mul_self_nonneg x) (by nlinarith [sq_nonneg (cc fmt)])
  exact ⟨r, hr ▸ mul_val h h, hr0, hr1⟩

set_option maxHeartbeats 1000000 in
/-- A cell with gaps `G` that fit in the rounded cutoff is visited. -/
theorem visited_core {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word}
    {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word} {p : Fin 3 → ℝ} {ρ : EReal}
    (hp : ∀ k, Val fmt.interchange (clampGrid fmt.interchange sz (fun k => mul fmt.interchange (pos k) h2) k) (p k : EReal))
    (hpb : ∀ k, -(sz k : ℝ) ≤ p k ∧ p k < sz k)
    (hr : Val fmt.interchange (mul fmt.interchange cutoff h2) ρ)
    {i : Z3} (hi : InBox sz i) {a M : ℝ} (ha : 0 ≤ a) (haM : a ≤ 4 * M) (hM : M ≤ 4 * cc fmt)
    (hpM : ∀ k, |p k| ≤ 2 * M + rt fmt)
    (hG : gapR (sz 0) (i 0) (p 0) ^ 2 + gapR (sz 1) (i 1) (p 1) ^ 2 + gapR (sz 2) (i 2) (p 2) ^ 2 ≤ a ^ 2)
    (hX : rnd fmt.interchange.format (a + 30 * uu fmt * M + 10 * rt fmt) ≤ ρ)
    {b : Z3 × Z3} (hb : queryBounds fmt.interchange sz h2 pos cutoff = .ok b) :
    i ∈ visited fmt.interchange sz h2 pos cutoff b := by
  have hu := uu_pos fmt; have hu' := uu_le fmt; have hq := rt_pos fmt
  have hq' := (rt_small fmt).1; have hηq := (rt_small fmt).2; have hη := rt_sq fmt
  have hcc := cc_ge fmt; have het := et_pos fmt
  have hM0 : 0 ≤ M := by linarith
  have huM : uu fmt * M ≤ M / 1000 := by
    have : uu fmt ≤ 1 / 1000 := hu'.trans (by norm_num)
    nlinarith
  have hX0 : 0 ≤ a + 30 * uu fmt * M + 10 * rt fmt := by positivity
  obtain ⟨r', hr', hr0, hrU, hrL⟩ := round_up fmt hX0 (by nlinarith [sq_nonneg (cc fmt)])
  rw [hr'] at hX
  have hρ : 0 ≤ ρ := le_trans (by exact_mod_cast hr0) hX
  choose g hg hg0 hgG hG2 using fun k => faceGap_val (hs k).1 (hs k).2 (hi k) (hp k) (hpb k)
  have hgC : ∀ k, g k ≤ 4 * cc fmt := by
    intro k
    have h1 := hgG k; have h2 := hG2 k; have h0 := gapR_nonneg (sz k) (i k) (p k)
    have : uu fmt * gapR (sz k) (i k) (p k) ≤ gapR (sz k) (i k) (p k) / 1000 := by
      have : uu fmt ≤ 1 / 1000 := hu'.trans (by norm_num)
      nlinarith
    linarith
  choose s hs1 hs0 hsU using fun k => square_up (hg k) (hg0 k) (hgC k)
  have hsC : ∀ k, s k ≤ 2 ^ 10 * cc fmt ^ 2 := by
    intro k
    have h1 : g k * g k ≤ (4 * cc fmt) * (4 * cc fmt) := mul_self_le_mul_self (hg0 k) (hgC k)
    have h2 := hsU k
    have h3 : uu fmt * (g k * g k) ≤ 1 * (g k * g k) :=
      mul_le_mul_of_nonneg_right (hu'.trans (by norm_num)) (mul_self_nonneg _)
    nlinarith
  have hc1 : 1 ≤ cc fmt ^ 2 := one_le_pow₀ (le_trans (by norm_num) hcc)
  obtain ⟨t, ht, ht0, htU, -⟩ := round_up fmt (add_nonneg (hs0 2) (hs0 1)) (by linarith [hsC 1, hsC 2])
  have htC : t ≤ 2 ^ 13 * cc fmt ^ 2 := by
    have : uu fmt * (s 2 + s 1) ≤ 1 * (s 2 + s 1) :=
      mul_le_mul_of_nonneg_right (hu'.trans (by norm_num)) (add_nonneg (hs0 2) (hs0 1))
    linarith [hsC 1, hsC 2]
  obtain ⟨S, hS, hS0, hSU, -⟩ := round_up fmt (add_nonneg ht0 (hs0 0)) (by linarith [hsC 0])
  have hu1 : uu fmt ≤ 1 / 1000 := hu'.trans (by norm_num)
  have hGa : ∀ k, gapR (sz k) (i k) (p k) ≤ a := by
    have h0 := sq_nonneg (gapR (sz 0) (i 0) (p 0)); have h1 := sq_nonneg (gapR (sz 1) (i 1) (p 1))
    have h2 := sq_nonneg (gapR (sz 2) (i 2) (p 2))
    intro k
    apply le_of_sq_le_sq _ ha
    fin_cases k
    · show gapR (sz 0) (i 0) (p 0) ^ 2 ≤ _; linarith
    · show gapR (sz 1) (i 1) (p 1) ^ 2 ≤ _; linarith
    · show gapR (sz 2) (i 2) (p 2) ^ 2 ≤ _; linarith
  have hsq := fun k => sq_arith hu hu1 het (by linarith) (hg0 k) (gapR_nonneg _ _ _) (hGa k) (hgG k) (hsU k)
  obtain ⟨hfin, hgap⟩ := cube_arith hu hu1 hq hη hηq ha haM
    (sum_arith hu hu1 het ha hG (hsq 0) (hsq 1) (hsq 2) htU hSU) hrL
  have hsumv := add_val (ht ▸ add_val (hs1 2) (hs1 1)) (hs1 0)
  rw [hS] at hsumv
  rw [mem_visited]
  constructor
  · obtain ⟨b', hb', hin⟩ := queryBounds_val hs hp hr hρ
    rw [hb] at hb'
    have := Except.ok.inj hb'
    subst this
    apply hin i hi
    intro k
    by_cases ht : ρ = ⊤
    · exact Or.inl ht
    right
    have hbt : ρ ≠ ⊥ := by rintro rfl; exact absurd hρ (by simp)
    lift ρ to ℝ using ⟨ht, hbt⟩
    have hrr : r' ≤ ρ := EReal.coe_le_coe_iff.mp hX
    have hF1 : |face (sz k) (i k) + 2| ≤ maxint fmt := by
      have := hi k; have := hs k; unfold face; exact abs_le.mpr ⟨by omega, by omega⟩
    have hF2 : |face (sz k) (i k)| ≤ maxint fmt := by
      have := hi k; have := hs k; unfold face; exact abs_le.mpr ⟨by omega, by omega⟩
    refine ⟨ρ, rfl, ?_, ?_⟩
    · refine lt_of_le_of_lt (rnd_mono (show p k - ρ ≤ p k - r' by linarith)) ?_
      rcases lt_or_ge (p k) ((face (sz k) (i k) : ℝ) + 2) with hc | hc
      · refine lt_of_le_of_lt (rnd_mono (show p k - r' ≤ p k by linarith)) ?_
        rw [rnd_rep (val_rep (hp k))]; exact_mod_cast hc
      · have hx := hpM k
        have hrB : r' ≤ 5 * M + 11 * rt fmt := by
          have : uu fmt * (a + 30 * uu fmt * M + 10 * rt fmt) ≤ (a + 30 * uu fmt * M + 10 * rt fmt) / 1000 := by
            have : uu fmt ≤ 1 / 1000 := hu'.trans (by norm_num)
            nlinarith
          linarith
        have hxa : |p k - r'| ≤ 7 * M + 12 * rt fmt := by
          have := abs_le.mp hx
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        obtain ⟨y, hy, -, he⟩ := rnd_err (F := fmt.interchange.format) (th_large fmt (x := p k - r') (by
          have h40 : cc fmt * 1 ≤ cc fmt * cc fmt := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          have : cc fmt ^ 2 = cc fmt * cc fmt := sq _
          linarith))
        rw [hy, EReal.coe_lt_coe_iff]
        have he' := (abs_le.mp he).2
        have h1 := mul_le_mul_of_nonneg_left hxa hu.le
        have h2 : p k - (face (sz k) (i k) + 2) ≤ a :=
          le_trans (le_max_of_le_right (le_max_left _ _)) (hGa k)
        have h3 : uu fmt * rt fmt ≤ rt fmt / 1000 := by
          have : uu fmt ≤ 1 / 1000 := hu'.trans (by norm_num)
          nlinarith
        have h4 : 0 ≤ uu fmt * M := mul_nonneg hu.le hM0
        linarith
    · apply le_rnd (int_rep fmt hF2)
      have h2 : (face (sz k) (i k) : ℝ) - p k ≤ a := le_trans (le_max_left _ _) (hGa k)
      have h4 : 0 ≤ uu fmt * M := mul_nonneg hu.le hM0
      linarith
  · have hr2 : ∃ w : EReal, Val fmt.interchange (square fmt.interchange (mul fmt.interchange cutoff h2)) w ∧
        (S : EReal) ≤ w := by
      by_cases ht : ρ = ⊤
      · subst ht
        exact ⟨⊤, mul_top (Or.inr hr) hr, le_top⟩
      have hbt : ρ ≠ ⊥ := by rintro rfl; exact absurd hρ (by simp)
      lift ρ to ℝ using ⟨ht, hbt⟩
      have hrr : r' ≤ ρ := EReal.coe_le_coe_iff.mp hX
      refine ⟨_, mul_val hr hr, ?_⟩
      exact (rnd_lower (mul_self_nonneg r') hfin).trans (rnd_mono (mul_self_le_mul_self hr0 hrr))
    obtain ⟨w, hw, hSw⟩ := hr2
    exact (le_val hsumv hw).mpr hSw

/-- The point `Z` is in the cell `i`, up to `ε` in units of half of the grid spacing.
The outer cells go on forever. -/
def Near (sz i : Z3) (H : ℝ) (Z : Fin 3 → ℝ) (ε : ℝ) : Prop :=
  ∀ k, (i k = 0 ∨ (face (sz k) (i k) : ℝ) ≤ Z k * H + ε) ∧
    (i k = sz k - 1 ∨ Z k * H - ε ≤ (face (sz k) (i k) : ℝ) + 2)

/-- The gap of the clamped position to a cell is at most the distance to a point in it. -/
lemma gap_le {n i : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) (hi : 0 ≤ i ∧ i < n) {y z e ε : ℝ}
    (hy : |y - z| ≤ e) (hε : 0 ≤ ε) (he : 0 ≤ e) {w : ℝ}
    (hl : i = 0 ∨ (face n i : ℝ) ≤ w + ε) (hu : i = n - 1 ∨ w - ε ≤ (face n i : ℝ) + 2) :
    gapR n i (clampR fmt n y) ≤ |z - w| + (ε + e) := by
  have hsp := hiR_spec h1 h
  have hy' := abs_le.mp hy
  have h2 := neg_abs_le (z - w); have h3 := le_abs_self (z - w); have h0 := abs_nonneg (z - w)
  unfold gapR
  refine max_le ?_ (max_le ?_ (by linarith))
  · by_cases hn : (face n i : ℝ) ≤ clampR fmt n y
    · linarith
    · push Not at hn
      have hF : (face n i : ℝ) + 2 ≤ n := by
        have : face n i + 2 ≤ n := by unfold face; omega
        exact_mod_cast this
      rcases hl with hl | hl
      · have := (clampR_bounds h1 h y).1
        rw [hl] at hn; unfold face at hn; push_cast at hn; linarith
      · have : y ≤ clampR fmt n y := by
          unfold clampR at hn ⊢
          apply le_max_of_le_right
          have := lt_of_le_of_lt (le_max_right _ _) hn
          rcases le_total y (hiR fmt n) with hc | hc
          · rw [min_eq_left hc]
          · rw [min_eq_right hc] at this; linarith [hsp.2.2.1]
        linarith
  · by_cases hn : clampR fmt n y ≤ (face n i : ℝ) + 2
    · linarith
    · push Not at hn
      have hF : -(n : ℝ) ≤ face n i := by
        have : -n ≤ face n i := by unfold face; omega
        exact_mod_cast this
      rcases hu with hu | hu
      · have := (clampR_bounds h1 h y).2.2
        rw [hu] at hn; unfold face at hn; push_cast at hn; linarith
      · have : clampR fmt n y ≤ y := by
          unfold clampR at hn ⊢
          rcases max_cases (-(n : ℝ)) (min y (hiR fmt n)) with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · rw [h4] at hn; linarith
          · rw [h4]; exact min_le_left _ _
        linarith

lemma clampR_abs {n : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) (y : ℝ) : |clampR fmt n y| ≤ |y| := by
  have hsp := (hiR_spec h1 h).2.2.1
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h1
  unfold clampR
  have h2 := neg_abs_le y; have h3 := le_abs_self y; have h0 := abs_nonneg y
  refine abs_le.mpr ⟨?_, max_le (by linarith) ((min_le_left _ _).trans h3)⟩
  exact le_max_of_le_right (le_min h2 (by linarith))

/-- The triangle inequality for the gaps. -/
lemma gap_norm {g x : Fin 3 → ℝ} {D H e : ℝ} (hg0 : ∀ k, 0 ≤ g k) (hD : 0 ≤ D) (hH : 0 ≤ H) (he : 0 ≤ e)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ D ^ 2) (hg : ∀ k, g k ≤ |x k| * H + e) :
    g 0 ^ 2 + g 1 ^ 2 + g 2 ^ 2 ≤ (D * H + 2 * e) ^ 2 := by
  have hs : ∀ k, g k ^ 2 ≤ (|x k| * H) ^ 2 + 2 * (|x k| * H) * e + e ^ 2 := fun k => by
    have := pow_le_pow_left₀ (hg0 k) (hg k) 2
    have e2 : (|x k| * H + e) ^ 2 = (|x k| * H) ^ 2 + 2 * (|x k| * H) * e + e ^ 2 := by ring
    linarith
  have h1 : |x 0| + |x 1| + |x 2| ≤ 2 * D := by
    apply le_of_sq_le_sq _ (by linarith)
    have a0 := sq_abs (x 0); have a1 := sq_abs (x 1); have a2 := sq_abs (x 2)
    nlinarith [sq_nonneg (|x 0| - |x 1|), sq_nonneg (|x 0| - |x 2|), sq_nonneg (|x 1| - |x 2|)]
  have h2 : (|x 0| * H) ^ 2 + (|x 1| * H) ^ 2 + (|x 2| * H) ^ 2 ≤ (D * H) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hx (sq_nonneg H)
    have e1 : (|x 0| * H) ^ 2 + (|x 1| * H) ^ 2 + (|x 2| * H) ^ 2 =
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * H ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; ring
    rw [e1, mul_pow]; exact this
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hH he)
  have e3 : (D * H + 2 * e) ^ 2 = (D * H) ^ 2 + 4 * D * (H * e) + 4 * e ^ 2 := by ring
  have := hs 0; have := hs 1; have := hs 2
  have := sq_nonneg e
  rw [e3]
  linarith

/-- Half of the grid spacing, inverted, for the allowed grid spacings. -/
structure ScaleOK (fmt : DistanceAccuracy.Format) (h2 : fmt.interchange.Word) (H : ℝ) : Prop where
  val : Val fmt.interchange h2 (H : EReal)
  low : 1 ≤ cc fmt * H
  high : H ≤ 16 * cc fmt

lemma ScaleOK.pos {h2 : fmt.interchange.Word} {H : ℝ} (h : ScaleOK fmt h2 H) : 0 < H := by
  have := h.low; have := cc_pos fmt
  by_contra hc; push Not at hc; nlinarith

lemma ScaleOK.rt_le {h2 : fmt.interchange.Word} {H : ℝ} (h : ScaleOK fmt h2 H) :
    1000 * rt fmt ≤ mm fmt * H := by
  have h1 := mul_le_mul_of_nonneg_right (k3 fmt) h.pos.le
  have h2 := mul_le_mul_of_nonneg_left h.low (by linarith [rt_pos fmt] : 0 ≤ 1000 * rt fmt)
  linarith

/-- The scaled coordinate `pos .* inv_half_grid_spacing`. -/
lemma scaled {h2 : fmt.interchange.Word} {H : ℝ} (h : ScaleOK fmt h2 H) {w : fmt.interchange.Word}
    {x L : ℝ} (hx : Val fmt.interchange w (x : EReal)) (hL : |x| ≤ L) (hLc : L ≤ cc fmt) :
    ∃ y : ℝ, Val fmt.interchange (mul fmt.interchange w h2) (y : EReal) ∧
      fmt.interchange.format.Representable y ∧ |y - x * H| ≤ uu fmt * (L * H) + et fmt / 2 := by
  have hH := h.pos
  have hb : |x * H| ≤ L * H := by
    rw [abs_mul, abs_of_pos hH]; exact mul_le_mul_of_nonneg_right hL hH.le
  have hL0 : 0 ≤ L := (abs_nonneg _).trans hL
  have hb2 : L * H ≤ cc fmt * (16 * cc fmt) := mul_le_mul hLc h.high hH.le (cc_pos fmt).le
  obtain ⟨r, hr, hrep, he⟩ := rnd_err (F := fmt.interchange.format) (th_large fmt (x := x * H)
    (by nlinarith [sq_nonneg (cc fmt)]))
  refine ⟨r, hr ▸ mul_val hx h.val, hrep, he.trans ?_⟩
  have := mul_le_mul_of_nonneg_left hb (uu_pos fmt).le
  linarith

/-- The bounds of a query exist for a finite position. -/
lemma queryBounds_exists {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word} {H : ℝ}
    (hh : ScaleOK fmt h2 H) {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word}
    {P : Fin 3 → ℝ} {v : EReal} {L : ℝ}
    (hP : ∀ k, Val fmt.interchange (pos k) (P k : EReal)) (hPL : ∀ k, |P k| ≤ L) (hL : L ≤ cc fmt)
    (hv : Val fmt.interchange cutoff v) (hv0 : 0 < v) :
    ∃ b, queryBounds fmt.interchange sz h2 pos cutoff = .ok b := by
  choose y hy _ _ using fun k => scaled hh (hP k) (hPL k) hL
  have hp := fun k => clampGrid_val (x := fun k => mul fmt.interchange (pos k) h2) hs (hy k)
  obtain ⟨ρ, hr, hρ⟩ : ∃ ρ, Val fmt.interchange (mul fmt.interchange cutoff h2) ρ ∧ 0 ≤ ρ := by
    by_cases ht : v = ⊤
    · subst ht; exact ⟨⊤, top_mul hh.pos hv hh.val, le_top⟩
    · lift v to ℝ using ⟨ht, by rintro rfl; exact absurd hv0 (by simp)⟩
      exact ⟨_, mul_val hv hh.val, rnd_nonneg (mul_nonneg (by exact_mod_cast hv0.le) hh.pos.le)⟩
  obtain ⟨b, hb, -⟩ := queryBounds_val hs hp hr hρ
  exact ⟨b, hb⟩

/-- If a cell has a point `Z` whose distance to `pos` is less than the cutoff by
a small margin, then the query visits the cell. -/
theorem visited_of_near {sz : Z3} (hs : SizeOK fmt sz) {h2 : fmt.interchange.Word} {H : ℝ}
    (hh : ScaleOK fmt h2 H) {pos : Vec3 fmt.interchange} {cutoff : fmt.interchange.Word}
    {P Z : Fin 3 → ℝ} {v : EReal} {L D ε : ℝ}
    (hP : ∀ k, Val fmt.interchange (pos k) (P k : EReal)) (hPL : ∀ k, |P k| ≤ L) (hL : L ≤ cc fmt)
    (hLm : mm fmt / 64 ≤ L) (hv : Val fmt.interchange cutoff v)
    {i : Z3} (hi : InBox sz i) (hn : Near sz i H Z ε) (hε0 : 0 ≤ ε)
    (hε : ε ≤ 12 * uu fmt * (L * H) + rt fmt)
    (hD : 0 ≤ D) (hD2 : D ≤ 18 / 5 * L)
    (hPZ : (P 0 - Z 0) ^ 2 + (P 1 - Z 1) ^ 2 + (P 2 - Z 2) ^ 2 ≤ D ^ 2)
    (hcut : ((D + 56 * uu fmt * L + mm fmt / 50 : ℝ) : EReal) ≤ v)
    {b : Z3 × Z3} (hb : queryBounds fmt.interchange sz h2 pos cutoff = .ok b) :
    i ∈ visited fmt.interchange sz h2 pos cutoff b := by
  have hu := uu_pos fmt; have hu1 : uu fmt ≤ 1 / 2 ^ 24 := uu_le fmt
  have hq := rt_pos fmt; have het := et_pos fmt; have hηq := (rt_small fmt).2
  have hH := hh.pos; have hmq := hh.rt_le; have hcc := cc_ge fmt; have hm := mm_pos fmt
  have hL0 : 0 < L := by linarith
  have hLH : 0 < L * H := mul_pos hL0 hH
  have hqL : rt fmt ≤ 64 / 1000 * (L * H) := by
    have := mul_le_mul_of_nonneg_right hLm hH.le; linarith
  choose y hy _ hye using fun k => scaled hh (hP k) (hPL k) hL
  have hp := fun k => clampGrid_val (x := fun k => mul fmt.interchange (pos k) h2) hs (hy k)
  have hpb := fun k => clampR_bounds (fmt := fmt) (hs k).1 (hs k).2 (y k)
  have hey : 0 ≤ uu fmt * (L * H) + et fmt / 2 := by positivity
  set e := ε + (uu fmt * (L * H) + et fmt / 2) with he
  have he0 : 0 ≤ e := by linarith
  have huLH : uu fmt * (L * H) ≤ L * H / 10000 := by
    have : uu fmt ≤ 1 / 10000 := hu1.trans (by norm_num)
    nlinarith
  have heb : 2 * e ≤ 26 * (uu fmt * (L * H)) + 21 / 10 * rt fmt := by rw [he]; linarith
  have hg : ∀ k, gapR (sz k) (i k) (clampR fmt (sz k) (y k)) ≤ |P k - Z k| * H + e := by
    intro k
    have := gap_le (fmt := fmt) (hs k).1 (hs k).2 (hi k) (hye k) hε0 hey (hn k).1 (hn k).2
    have h3 : |P k * H - Z k * H| = |P k - Z k| * H := by
      rw [← sub_mul, abs_mul, abs_of_pos hH]
    rwa [h3] at this
  have hsum := gap_norm (fun k => gapR_nonneg (sz k) (i k) (clampR fmt (sz k) (y k))) hD hH.le he0 hPZ hg
  obtain ⟨T, hT⟩ : ∃ T, T = gapR (sz 0) (i 0) (clampR fmt (sz 0) (y 0)) ^ 2
    + gapR (sz 1) (i 1) (clampR fmt (sz 1) (y 1)) ^ 2
    + gapR (sz 2) (i 2) (clampR fmt (sz 2) (y 2)) ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have ha1 : Real.sqrt T ≤ D * H + 2 * e := Real.sqrt_le_iff.mpr ⟨by positivity, hT ▸ hsum⟩
  have ha2 : Real.sqrt T ≤ 4 * cc fmt := by
    apply Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hG2 : ∀ k, gapR (sz k) (i k) (clampR fmt (sz k) (y k)) ^ 2 ≤ (2 * cc fmt) ^ 2 := fun k => by
      obtain ⟨g, -, -, -, h4⟩ := faceGap_val (hs k).1 (hs k).2 (hi k) (hp k) ⟨(hpb k).1, (hpb k).2.2⟩
      exact pow_le_pow_left₀ (gapR_nonneg _ _ _) h4 2
    have := hG2 0; have := hG2 1; have := hG2 2
    have := sq_nonneg (cc fmt)
    rw [hT]; linarith
  have hDH : D * H ≤ 18 / 5 * (L * H) := by
    have := mul_le_mul_of_nonneg_right hD2 hH.le; linarith
  have huLH0 : 0 < uu fmt * (L * H) := mul_pos hu hLH
  obtain ⟨ρ, hr, hX⟩ : ∃ ρ, Val fmt.interchange (mul fmt.interchange cutoff h2) ρ ∧
      rnd fmt.interchange.format (Real.sqrt T + 30 * uu fmt * min (L * H) (4 * cc fmt) + 10 * rt fmt) ≤ ρ := by
    by_cases ht : v = ⊤
    · subst ht; exact ⟨⊤, top_mul hH hv hh.val, le_top⟩
    · lift v to ℝ using ⟨ht, by rintro rfl; exact absurd (le_bot_iff.mp hcut) (EReal.coe_ne_bot _)⟩
      refine ⟨_, mul_val hv hh.val, rnd_mono ?_⟩
      have h1 := mul_le_mul_of_nonneg_right (EReal.coe_le_coe_iff.mp hcut) hH.le
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (L * H) (4 * cc fmt)) hu.le
      linarith
  refine visited_core hs hp (fun k => ⟨(hpb k).1, (hpb k).2.2⟩) hr hi (Real.sqrt_nonneg T) ?_
    (min_le_right (L * H) (4 * cc fmt)) ?_ ?_ hX hb
  · rcases min_cases (L * H) (4 * cc fmt) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · linarith
    · linarith
  · intro k
    rcases min_cases (L * H) (4 * cc fmt) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · have h1 := clampR_abs (fmt := fmt) (hs k).1 (hs k).2 (y k)
      have h2 := abs_le.mp (hye k)
      have h3 : |P k * H| ≤ L * H := by
        rw [abs_mul, abs_of_pos hH]; exact mul_le_mul_of_nonneg_right (hPL k) hH.le
      have h4 := abs_le.mp h3
      have h5 : |y k| ≤ 2 * (L * H) + rt fmt := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · have h1 : ((sz k : ℤ) : ℝ) ≤ cc fmt := (Int.cast_le.mpr (hs k).2).trans (maxint_le fmt)
      have := hpb k
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [Real.sq_sqrt hT0, hT]
end CellLists
