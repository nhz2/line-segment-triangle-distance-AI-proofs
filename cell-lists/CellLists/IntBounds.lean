import CellLists.Triangle

/-!
# Bounds for the integer arithmetic on 64-bit Julia

The model computes offsets in ℤ. Here we check the range of the intermediate
integers, including the addition before the shift in `round2grid`. The latter
needs bounds on both ends of the search interval even before entering the loops.
-/
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm

variable {fmt : DistanceAccuracy.Format} {I : Interchange} [I.Valid] {E : Type}

/-- A successful constructor produces a finite nonnegative scale even if the
spacing was outside the numerical contract. -/
theorem new_scale_nonneg {sz : Z3} {spacing : fmt.interchange.Word} {g : Grid fmt.interchange E}
    (hn : Grid.new fmt.interchange sz spacing = .ok g) :
    ∃ H : ℝ, Val fmt.interchange g.h2 (H : EReal) ∧ 0 ≤ H := by
  rw [(new_spec hn).2.1]
  unfold Grid.new Grid.allocate at hn
  dsimp only at hn
  split_ifs at hn with _ _ hpos hfin hscale
  obtain ⟨h, hh⟩ := isFinite_iff.mp (Bool.eq_true_of_not_eq_false hfin)
  have hh0 : 0 < h := by
    exact_mod_cast (gt_val hh zero_val).mp (Bool.eq_true_of_not_eq_false hpos)
  obtain ⟨H, hH⟩ := isFinite_iff.mp (Bool.eq_true_of_not_eq_false hscale)
  refine ⟨H, hH, ?_⟩
  have h2 := int_val fmt (n := 2) (by cases fmt <;> norm_num [maxint])
  have hr := div_val (one_val fmt) hh hh0.ne'
  generalize rnd fmt.interchange.format (1 / h) = r at hr
  have hr0 : 0 ≤ r := by
    rw [hr.unique (div_val (one_val fmt) hh hh0.ne')]
    exact rnd_nonneg (by positivity)
  by_cases ht : r = ⊤
  · subst r
    exact absurd (hH.unique (mul_top (Or.inl ⟨_, by norm_num, h2⟩) hr)) (EReal.coe_ne_top H)
  have hb : r ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hr0
  lift r to ℝ using ⟨ht, hb⟩
  have hr0' : 0 ≤ r := by exact_mod_cast hr0
  have hH0 : 0 ≤ (H : EReal) := by
    rw [hH.unique (mul_val h2 hr)]
    exact rnd_nonneg (by positivity)
  exact_mod_cast hH0

omit [I.Valid] in
private lemma quiet_nan {w : I.Word} (h : (Datum.decode I w).classify = .quietNaN) :
    isNaN I w = true := by
  unfold isNaN Software.isNaN
  cases hd : Datum.decode I w with
  | quietNaN | signalingNaN => rfl
  | _ s => rw [hd] at h; cases s <;> simp [Datum.classify] at h

private lemma ordered_operands (op : BinaryOp) {a b : I.Word}
    (h : isNaN I (Software.binary I op .nearestEven a b).value = false) :
    isNaN I a = false ∧ isNaN I b = false := by
  by_contra hc
  have hor : ((Datum.decode I a).isNaN || (Datum.decode I b).isNaN) = true := by
    simpa [isNaN, Software.isNaN, ← Bool.or_eq_false_iff] using hc
  have hq := (Software.nanResult_spec I [Datum.decode I a, Datum.decode I b]).quiet
  apply Bool.false_ne_true
  rw [← h]
  apply quiet_nan
  simpa only [Software.binary, Software.arithmeticCase, hor, if_true, Software.executeArithmeticCase] using hq

private lemma radius_nonneg {h2 cutoff : I.Word} {H : ℝ}
    (hH : Val I h2 (H : EReal)) (hH0 : 0 ≤ H) (hc : le I cutoff (zero I) = false)
    (hn : isNaN I (mul I cutoff h2) = false) :
    ∃ r, Val I (mul I cutoff h2) r ∧ 0 ≤ r := by
  obtain ⟨v, hv⟩ := val_of_not_nan (ordered_operands .mul hn).1
  have hv0 : 0 < v := by
    apply lt_of_not_ge
    intro h
    exact Bool.false_ne_true (hc.symm.trans ((le_val hv zero_val).mpr (by simpa using h)))
  by_cases ht : v = ⊤
  · subst v
    rcases hH0.eq_or_lt with rfl | hpos
    · obtain ⟨s, hs⟩ := zero_datum hH
      have he : isNaN I (mul I cutoff h2) = true := by
        apply quiet_nan
        simpa [mul, Software.mul, Software.binary, Software.arithmeticCase, infinity_of_top hv, hs,
          dInf, dZero, Software.executeArithmeticCase] using (Software.invalidResult_spec I).1
      exact absurd (hn.symm.trans he) Bool.false_ne_true
    · exact ⟨⊤, top_mul hpos hv hH, le_top⟩
  have hb : v ≠ ⊥ := ne_bot_of_gt hv0
  lift v to ℝ using ⟨ht, hb⟩
  have hv0' : 0 < v := by exact_mod_cast hv0
  exact ⟨_, mul_val hv hH, rnd_nonneg (mul_nonneg hv0'.le hH0)⟩

private lemma interval_ordered {sz : Z3} (hs : SizeOK fmt sz)
    {h2 cutoff : fmt.interchange.Word} {H : ℝ} (hH : Val fmt.interchange h2 (H : EReal))
    (hH0 : 0 ≤ H) (hc : le fmt.interchange cutoff (zero fmt.interchange) = false)
    {x : Vec3 fmt.interchange} {k : Fin 3} {y z : ℝ}
    (hy : Val fmt.interchange (jmax fmt.interchange
      (sub fmt.interchange (clampGrid fmt.interchange sz x k) (mul fmt.interchange cutoff h2))
      (gridLo fmt.interchange (sz k))) (y : EReal))
    (hz : Val fmt.interchange (jmin fmt.interchange
      (add fmt.interchange (clampGrid fmt.interchange sz x k) (mul fmt.interchange cutoff h2))
      (gridHi fmt.interchange (sz k))) (z : EReal)) :
    y ≤ z := by
  have hn : isNaN fmt.interchange
      (sub fmt.interchange (clampGrid fmt.interchange sz x k) (mul fmt.interchange cutoff h2)) = false := by
    by_contra hf
    have := jmax_nan (b := gridLo fmt.interchange (sz k)) (Or.inl (Bool.eq_true_of_not_eq_false hf))
    exact Bool.false_ne_true (hy.not_nan.symm.trans this)
  obtain ⟨hp, hr⟩ := ordered_operands .sub hn
  obtain ⟨r, hr, hr0⟩ := radius_nonneg hH hH0 hc hr
  obtain ⟨a, ha⟩ := val_of_not_nan (show isNaN fmt.interchange (x k) = false by
    by_contra hf
    rw [clampGrid, clamp_nan (Bool.eq_true_of_not_eq_false hf)] at hp
    exact hf hp)
  obtain ⟨p, hpp, hpl, -⟩ := clampGrid_top hs ha
  have h1 := gridLo_val (hs k).1 (hs k).2
  have h2' := (hiR_spec (hs k).1 (hs k).2).1
  have hlh := EReal.coe_le_coe_iff.mpr (lo_le_hi (hs k).1 (hs k).2)
  have hph : (p : EReal) ≤ (hiR fmt (sz k) : EReal) := by
    rw [hpp.unique (clamp_val ha h1 h2' hlh)]
    exact max_le hlh (min_le_right _ _)
  have hpl' := EReal.coe_le_coe_iff.mpr hpl
  apply EReal.coe_le_coe_iff.mp
  by_cases ht : r = ⊤
  · subst r
    rw [hy.unique (jmax_val (sub_top hpp hr) h1), hz.unique (jmin_val (add_top hpp hr) h2')]
    exact (max_le bot_le hpl').trans (le_min le_top hph)
  have hb : r ≠ ⊥ := ne_bot_of_le_ne_bot (by simp) hr0
  lift r to ℝ using ⟨ht, hb⟩
  have hr0' : 0 ≤ r := by exact_mod_cast hr0
  rw [hy.unique (jmax_val (sub_val hpp hr) h1), hz.unique (jmin_val (add_val hpp hr) h2')]
  exact (max_le (rnd_le (val_rep hpp) (sub_le_self _ hr0')) hpl').trans
    (le_min (le_rnd (val_rep hpp) (le_add_of_nonneg_right hr0')) hph)

/-- Every successful query box calculation reached from a constructor has both
endpoints inside the grid. There are no accuracy hypotheses on any input. -/
theorem queryBounds_inBox {sz : Z3} {spacing cutoff : fmt.interchange.Word}
    {g : Grid fmt.interchange E} (hn : Grid.new fmt.interchange sz spacing = .ok g)
    (hs : SizeOK fmt sz) {pos : Vec3 fmt.interchange} {b : Z3 × Z3}
    (hc : le fmt.interchange cutoff (zero fmt.interchange) = false)
    (hb : queryBounds fmt.interchange sz g.h2 pos cutoff = .ok b) :
    InBox sz b.1 ∧ InBox sz b.2 := by
  obtain ⟨H, hH, hH0⟩ := new_scale_nonneg hn
  have hsafe := queryBounds_safe hs hb
  have hle (k : Fin 3) : b.1 k ≤ b.2 k := by
    unfold queryBounds at hb
    simp only [bind, Except.bind] at hb
    split at hb
    · cases hb
    next lo hlo =>
      split at hb
      · cases hb
      next hi hhi =>
        obtain ⟨y, hy, hy'⟩ := round2grid_some hlo k
        obtain ⟨z, hz, hz'⟩ := round2grid_some hhi k
        cases Except.ok.inj hb
        change lo k ≤ hi k
        rw [hy', hz']
        exact cellOf_mono (interval_ordered hs hH hH0 hc hy hz)
  exact ⟨fun k => ⟨(hsafe k).1, (hle k).trans_lt (hsafe k).2⟩,
    fun k => ⟨(hsafe k).1.trans (hle k), (hsafe k).2⟩⟩

/-- The range of a Julia `Int` on a 64-bit system. -/
def FitsInt64 (n : ℤ) : Prop := -(2 ^ 63) ≤ n ∧ n < 2 ^ 63

/-- The integer floor and the sum before `>> 1` fit. For a clamped coordinate,
`clampCell_box` gives `hi`. For either end of a query use `queryBounds_inBox`. -/
theorem round2grid_int64 {sz i : Z3} (hs : SizeOK fmt sz) {x : Vec3 fmt.interchange}
    (hr : round2grid fmt.interchange x sz = .ok i) (hi : InBox sz i) (k : Fin 3) :
    ∃ n, floorInt fmt.interchange (x k) = some n ∧ FitsInt64 n ∧ FitsInt64 (n + sz k) := by
  have hk : ∃ n, floorInt fmt.interchange (x k) = some n ∧ i k = (n + sz k) >>> (1 : ℕ) := by
    unfold round2grid at hr
    split at hr
    · next a b c ha hb hc =>
      cases Except.ok.inj hr
      fin_cases k
      · exact ⟨a, ha, rfl⟩
      · exact ⟨b, hb, rfl⟩
      · exact ⟨c, hc, rfl⟩
    · cases hr
  obtain ⟨n, hn, he⟩ := hk
  rw [shift_one] at he
  have h := hi k
  have hm := (hs k).2.trans (maxint_le62 fmt)
  exact ⟨n, hn, by unfold FitsInt64; omega, by unfold FitsInt64; omega⟩

/-- Both faces and the doubled coordinate used to compute either face
fit, including at the endpoints of a traversal. -/
theorem faces_int64 {sz i : Z3} (hs : SizeOK fmt sz) (hi : InBox sz i) (k : Fin 3) :
    FitsInt64 (2 * i k) ∧ FitsInt64 (2 * (i k + 1)) ∧
    FitsInt64 (face (sz k) (i k)) ∧ FitsInt64 (face (sz k) (i k) + 2) := by
  have h := hi k
  have hm := (hs k).2.trans (maxint_le62 fmt)
  unfold FitsInt64 face
  omega

/-- The strides, the products and partial sums in a linear index, the signed
steps of the segment traversal, and the one-based array index all fit. -/
theorem linear_int64 {sz i : Z3} {spacing : I.Word} {g : Grid I E}
    (hn : Grid.new I sz spacing = .ok g) (hi : InBox sz i) :
    FitsInt64 (linear sz i) ∧ FitsInt64 (linear sz i + 1) ∧ FitsInt64 (i 0 + i 1 * sz 0) ∧
    ∀ k, FitsInt64 (strides sz k) ∧ FitsInt64 (i k * strides sz k) ∧
      FitsInt64 (linear sz i - strides sz k) ∧ FitsInt64 (linear sz i + strides sz k) := by
  have h0 := hi 0
  have h1 := hi 1
  have h2 := hi 2
  have hx : 1 ≤ sz 0 := by omega
  have hy : 1 ≤ sz 1 := by omega
  have hz : 1 ≤ sz 2 := by omega
  have hxy := one_le_mul_of_one_le_of_one_le hx hy
  have hcount := (new_counts hn).2
  have hxy' := lt_of_le_of_lt (le_mul_of_one_le_right (by omega) hz) hcount
  have hx' := lt_of_le_of_lt (le_mul_of_one_le_right (by omega) hy) hxy'
  have hli := linear_bounds hi
  have he := linear_eq sz i
  have hiy := mul_nonneg h1.1 (show 0 ≤ sz 0 by omega)
  have hiz := mul_nonneg h2.1 (show 0 ≤ sz 0 * sz 1 by omega)
  unfold FitsInt64
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro k
  fin_cases k <;> simp [strides] <;> omega

/-- Even doubling an existing buffer cannot wrap. We need only that each
entry occupies at least two bytes and that the *old* allocation was valid.
Whether Julia can allocate the new buffer is a separate assumption. -/
theorem growth_int64 {width : ℤ} {capacity len : ℕ} (hw : 2 ≤ width)
    (hb : width * capacity < 2 ^ 63 - 2) (hl : len ≤ capacity) :
    FitsInt64 (2 * capacity) ∧ FitsInt64 ((len : ℤ) + 1) := by
  have := mul_le_mul_of_nonneg_right hw (Int.natCast_nonneg capacity)
  unfold FitsInt64
  omega

end CellLists
