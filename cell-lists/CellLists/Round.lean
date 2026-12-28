import CellLists.Float

/-! Order, error, and infinity facts for rounding, and exact integer conversion. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm
open DistanceAccuracy.IEEEBridge DistanceAccuracy.OperationBounds

section format
variable {F : FP.IEEE.Format}

lemma eta_pos : 0 < F.minSubnormal := by unfold FP.IEEE.Format.minSubnormal; positivity

lemma maxFinite_lt : F.maxFinite < F.overflowThreshold := by
  unfold FP.IEEE.Format.maxFinite FP.IEEE.Format.overflowThreshold
  exact mul_lt_mul_of_pos_right (by linarith) (by positivity)

lemma rep_lt {x : ℝ} (hx : F.Representable x) : |x| < F.overflowThreshold :=
  (Software.representable_le_max F x hx).trans_lt maxFinite_lt

lemma rnd_rep {x : ℝ} (hx : F.Representable x) : rnd F x = (x : EReal) := by
  rw [rnd_fin (rep_lt hx), F.roundFinite_exact hx]

lemma round_rep {x : ℝ} (h : |x| < F.overflowThreshold) : F.Representable (F.roundFinite x) :=
  F.roundFinite_representable h

lemma round_mono {x y : ℝ} (hx : |x| < F.overflowThreshold) (hy : |y| < F.overflowThreshold)
    (h : x ≤ y) : F.roundFinite x ≤ F.roundFinite y := by
  by_contra hc
  push Not at hc
  have h1 := F.roundFinite_nearest x _ (round_rep hy)
  have h2 := F.roundFinite_nearest y _ (round_rep hx)
  set a := F.roundFinite x
  set b := F.roundFinite y
  have e1 : x ≥ (a + b) / 2 := by
    rcases abs_cases (a - x) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases (b - x) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  have e2 : y ≤ (a + b) / 2 := by
    rcases abs_cases (b - y) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    rcases abs_cases (a - y) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> linarith
  have : x = y := by linarith
  subst this
  exact lt_irrefl _ hc

lemma rnd_mono {x y : ℝ} (h : x ≤ y) : rnd F x ≤ rnd F y := by
  by_cases hx : |x| < F.overflowThreshold <;> by_cases hy : |y| < F.overflowThreshold
  · rw [rnd_fin hx, rnd_fin hy, EReal.coe_le_coe_iff]; exact round_mono hx hy h
  · have : ¬ y < 0 := by
      intro hn; apply hy; rw [abs_of_neg hn]
      have := neg_abs_le x; linarith
    simp [rnd, hy, this]
  · have : x < 0 := by
      by_contra hn; apply hx; rw [abs_of_nonneg (not_lt.mp hn)]
      have := le_abs_self y; linarith
    simp [rnd, hx, this]
  · unfold rnd
    rw [if_neg hx, if_neg hy]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact bot_le
    · exact absurd (h.trans_lt h3) h1
    · exact le_rfl

lemma rnd_err {x : ℝ} (h : |x| < F.overflowThreshold) :
    ∃ r : ℝ, rnd F x = (r : EReal) ∧ F.Representable r ∧
      |r - x| ≤ F.unitRoundoff * |x| + F.minSubnormal / 2 :=
  ⟨_, rnd_fin h, round_rep h, F.roundFinite_mixed_error x⟩

lemma rnd_le {x z : ℝ} (hz : F.Representable z) (h : x ≤ z) : rnd F x ≤ (z : EReal) :=
  rnd_rep hz ▸ rnd_mono h
lemma le_rnd {x z : ℝ} (hz : F.Representable z) (h : z ≤ x) : (z : EReal) ≤ rnd F x :=
  rnd_rep hz ▸ rnd_mono h

lemma rnd_zero : rnd F 0 = ((0 : ℝ) : EReal) := rnd_rep F.representable_zero
lemma rnd_nonneg {x : ℝ} (h : 0 ≤ x) : (0 : EReal) ≤ rnd F x := by
  have := le_rnd F.representable_zero h; simpa using this

lemma rnd_neg (x : ℝ) (hx : |x| < F.overflowThreshold) : rnd F (-x) = -rnd F x := by
  rw [rnd_fin hx, rnd_fin (by rwa [abs_neg]), F.roundFinite_neg]; rfl

/-- A finite rounded value is not an overflow. -/
lemma rnd_real {x r : ℝ} (h : rnd F x = (r : EReal)) : |x| < F.overflowThreshold := by
  by_contra hc
  rw [rnd, if_neg hc] at h
  split_ifs at h
  · exact absurd h.symm (EReal.coe_ne_bot r)
  · exact absurd h.symm (EReal.coe_ne_top r)

lemma rnd_ne_bot {x : ℝ} (h : 0 ≤ x) : rnd F x ≠ ⊥ := by
  have := rnd_nonneg (F := F) h
  intro hb; rw [hb] at this; exact absurd this (by simp)

/-- A lower bound for a rounded nonnegative number, whether or not it overflows. -/
lemma rnd_lower {x a : ℝ} (hx : 0 ≤ x)
    (ha : a ≤ x * (1 - F.unitRoundoff) - F.minSubnormal / 2) : (a : EReal) ≤ rnd F x := by
  by_cases h : |x| < F.overflowThreshold
  · obtain ⟨r, hr, -, he⟩ := rnd_err h
    rw [hr, EReal.coe_le_coe_iff]
    rw [abs_of_nonneg hx] at he
    have := (abs_le.mp he).1
    nlinarith
  · rw [rnd, if_neg h, if_neg (not_lt.mpr hx)]; exact le_top

lemma rep_int {n : ℤ} (h : |n| ≤ 2 ^ F.precision)
    (he0 : F.emin - F.fractionBits ≤ 0) (he1 : 1 ≤ F.emax - F.fractionBits) :
    F.Representable (n : ℝ) := by
  have hp : (1 : ℕ) ≤ F.precision := by unfold FP.IEEE.Format.precision; omega
  rcases lt_or_eq_of_le h with h | h
  · refine ⟨n, 0, he0, by omega, ?_, by simp⟩
    rw [← Int.cast_abs]; exact_mod_cast h
  · have hs : (2 : ℤ) ^ F.precision = 2 ^ (F.precision - 1) * 2 := by
      rw [← pow_succ]; congr 1
    have hlt : |((2 ^ (F.precision - 1) : ℤ) : ℝ)| < 2 ^ F.precision := by
      push_cast
      rw [abs_of_pos (by positivity)]
      exact pow_lt_pow_right₀ (by norm_num) (by omega)
    rcases abs_eq (by positivity : (0:ℤ) ≤ 2 ^ F.precision) |>.mp h with h | h
    · refine ⟨2 ^ (F.precision - 1), 1, he0.trans (by norm_num), he1, hlt, ?_⟩
      rw [h, hs]; push_cast; simp
    · refine ⟨-2 ^ (F.precision - 1), 1, he0.trans (by norm_num), he1, by push_cast at hlt ⊢; rwa [abs_neg], ?_⟩
      rw [h, hs]; push_cast; simp
end format

section words
variable {I : Interchange} [I.Valid]

lemma val_rep {w : I.Word} {x : ℝ} (h : Val I w (x : EReal)) : I.format.Representable x := by
  obtain ⟨q, hq, rfl⟩ := value_of_val h
  exact Software.rat_representable_of_decode I w q hq

lemma neg_val {a : I.Word} {x : ℝ} (ha : Val I a (x : EReal)) :
    Val I (neg I a) ((-x : ℝ) : EReal) := by
  obtain ⟨q, hq, rfl⟩ := value_of_val ha
  have := val_of_value (ReconstructionIEEE.neg_value I hq)
  simpa using this

lemma abs_datum (w : I.Word) : Datum.decode I (abs I w) = (Datum.decode I w).withSign false := by
  have h : (Datum.decode I (abs I w)).fields = ((Datum.decode I w).withSign false).fields := by
    rw [Datum.fields_withSign, Datum.decode, Datum.decode, Datum.fields_ofFields,
      Datum.fields_ofFields, abs, Software.abs_fields]
  rw [← Datum.ofFields_fields (Datum.decode I (abs I w)), h, Datum.ofFields_fields]

lemma neg_datum (w : I.Word) : Datum.decode I (neg I w) =
    (Datum.decode I w).withSign (!I.negative w) := by
  have h : (Datum.decode I (neg I w)).fields =
      ((Datum.decode I w).withSign (!I.negative w)).fields := by
    rw [Datum.fields_withSign, Datum.decode, Datum.decode, Datum.fields_ofFields,
      Datum.fields_ofFields, neg, Software.negate_fields]
  rw [← Datum.ofFields_fields (Datum.decode I (neg I w)), h, Datum.ofFields_fields]

lemma negative_eq (w : I.Word) : I.negative w = (Datum.decode I w).fields.negative := by
  rw [Datum.decode, Datum.fields_ofFields]; rfl

/-- The sign bit is the sign of the value, except for a zero. -/
lemma signbit_of_val {a : I.Word} {x : ℝ} (ha : Val I a (x : EReal)) :
    (signbit I a = true → x ≤ 0) ∧ (signbit I a = false → 0 ≤ x) := by
  obtain ⟨q, hq, rfl⟩ := value_of_val ha
  have h1 : (Datum.decode I a).fields.rationalValue = q := by
    unfold value? Datum.toRat? at hq
    split_ifs at hq; exact Option.some.inj hq
  rw [signbit, negative_eq]
  have h2 := Fields.rationalValue_cast (Datum.decode I a).fields
  constructor
  · intro hs
    have : q ≤ 0 := by
      rw [← h1]; unfold Fields.rationalValue; rw [hs, if_pos rfl]
      rw [neg_one_mul, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _))
    exact_mod_cast this
  · intro hs
    have : 0 ≤ q := by
      rw [← h1]; unfold Fields.rationalValue; rw [hs, if_neg (by simp), one_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (zpow_nonneg (by norm_num) _)
    exact_mod_cast this

lemma abs_val {a : I.Word} {x : ℝ} (ha : Val I a (x : EReal)) :
    Val I (abs I a) ((|x| : ℝ) : EReal) := by
  have hs := signbit_of_val ha
  cases h : signbit I a with
  | true =>
    have : abs I a = neg I a := by
      unfold signbit at h
      simp only [abs, neg, Software.abs, Software.negate, h, Bool.not_true]
    rw [this, abs_of_nonpos (hs.1 h)]; exact neg_val ha
  | false =>
    have : abs I a = a := by
      have h' : (Fields.unpack I a).withSign false = Fields.unpack I a := by
        unfold signbit at h; rw [← h]; rfl
      simp only [abs, Software.abs, Result.pure, h', Fields.pack_unpack]
    rw [this, abs_of_nonneg (hs.2 h)]; exact ha

lemma abs_nan {a : I.Word} (h : isNaN I a = true) : isNaN I (abs I a) = true := by
  unfold isNaN Software.isNaN at *; rw [abs_datum]; simpa using h

lemma abs_top {a : I.Word} (h : Val I a ⊤ ∨ Val I a ⊥) : Val I (abs I a) ⊤ := by
  have : ∃ s, Datum.decode I a = .infinity s := by
    rcases h with h | h
    · exact ⟨_, infinity_of_top h⟩
    · exact ⟨_, infinity_of_bot h⟩
  obtain ⟨s, hs⟩ := this
  have := abs_datum a
  rw [hs] at this
  simpa using val_of_infinity this

lemma ite_ne {p : Prop} [Decidable p] (h : ¬p) {a b : ℕ} (hb : b ≠ 0) :
    (if p then a else b) ≠ 0 := by rw [if_neg h]; exact hb

/-- A zero value is a zero datum. -/
lemma zero_datum {a : I.Word} (ha : Val I a ((0 : ℝ) : EReal)) :
    ∃ s, Datum.decode I a = .zero s := by
  obtain ⟨q, hq, h0⟩ := value_of_val ha
  have hq0 : q = 0 := by exact_mod_cast h0
  subst hq0
  have h1 : (Datum.decode I a).fields.rationalValue = 0 := by
    unfold value? Datum.toRat? at hq
    split_ifs at hq; exact Option.some.inj hq
  have hz : ∀ k : ℤ, (2:ℚ) ^ k ≠ 0 := fun k => zpow_ne_zero _ (by norm_num)
  cases hd : Datum.decode I a with
  | zero s => exact ⟨s, rfl⟩
  | subnormal s f hf =>
    exfalso; rw [hd] at h1
    have hf' : f.toNat ≠ 0 := fun h => hf (BitVec.eq_of_toNat_eq (by simpa using h))
    cases s <;> simp [Fields.rationalValue, Datum.fields, hf'] at h1 <;> exact hz _ h1
  | normal s e f he hm =>
    exfalso; rw [hd] at h1
    have hf' : 2 ^ I.format.fractionBits + f.toNat ≠ 0 := by positivity
    cases s <;> simp [Fields.rationalValue, Datum.fields] at h1 <;>
      rcases h1 with h1 | h1 <;>
      first | exact hz _ h1 | exact ite_ne he hf' h1
  | infinity s => simp [value?, hd, Datum.toRat?, Datum.isFinite] at hq
  | quietNaN => simp [value?, hd, Datum.toRat?, Datum.isFinite] at hq
  | signalingNaN => simp [value?, hd, Datum.toRat?, Datum.isFinite] at hq

/-- Below the top binade, rounding a real does not overflow. -/
lemma no_overflow {F : FP.IEEE.Format} {x : ℝ} (hx : 0 < x) (h : x < 2 ^ F.emax) :
    ¬ Spec.OverflowWithMode F .nearestEven x := by
  unfold Spec.OverflowWithMode Spec.precisionRoundWithMode
  rw [not_lt]
  dsimp only
  have hl : Int.log 2 |x| < F.emax := by
    rw [abs_of_pos hx]; exact (Int.lt_zpow_iff_log_lt (by norm_num) hx).mp h
  set e := Int.log 2 |x| - F.fractionBits with he
  have hp : (0:ℝ) < 2 ^ e := by positivity
  have hs : (2:ℝ) ^ (F.fractionBits + 1) * 2 ^ e = 2 ^ (Int.log 2 |x| + 1) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    congr 1; rw [he]; push_cast; ring
  have hx1 : |x| < 2 ^ (Int.log 2 |x| + 1) := by
    have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
    exact_mod_cast this
  have hr : |x / 2 ^ e| < ((2 ^ (F.fractionBits + 1) : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]; push_cast; rw [hs]; exact hx1
  have hm := Spec.roundInteger_abs_le .nearestEven (x / 2 ^ e) _ hr
  have hm' : |((Spec.roundInteger .nearestEven (x / 2 ^ e) : ℤ) : ℝ)| ≤ 2 ^ (F.fractionBits + 1) := by
    exact_mod_cast hm
  rw [abs_mul, abs_of_pos hp]
  calc _ ≤ (2:ℝ) ^ (F.fractionBits + 1) * 2 ^ e := mul_le_mul_of_nonneg_right hm' hp.le
    _ = 2 ^ (Int.log 2 |x| + 1) := hs
    _ ≤ 2 ^ F.emax := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = (2:ℝ) ^ F.fractionBits * 2 ^ (F.emax - F.fractionBits) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]; congr 1; ring
    _ ≤ F.maxFinite := by
      unfold FP.IEEE.Format.maxFinite
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [pow_succ]
      have : (1:ℝ) ≤ 2 ^ F.fractionBits := one_le_pow₀ (by norm_num)
      linarith

lemma sqrt_val {a : I.Word} {x : ℝ} (ha : Val I a (x : EReal)) (hx : 0 ≤ x)
    (hm : Real.sqrt x < 2 ^ I.format.emax) (hl : |Real.sqrt x| < I.format.overflowThreshold) :
    Val I (sqrt I a) (rnd I.format (Real.sqrt x)) := by
  obtain ⟨q, hq, rfl⟩ := value_of_val ha
  have hq0 : 0 ≤ q := by exact_mod_cast hx
  rcases hq0.eq_or_lt with h | h
  · subst h
    have hz := zero_datum (a := a) (by simpa using ha)
    obtain ⟨s, hs⟩ := hz
    have : sqrt I a = (Datum.zero (I := I) s).encode := by
      simp [sqrt, Software.sqrt, Software.mixedSqrt, hs, Datum.isNaN, Datum.isZero, Result.pure,
        Datum.fields]
    rw [this]
    simp only [Rat.cast_zero, Real.sqrt_zero, rnd_zero]
    have := val_of_value (I := I) (w := (Datum.zero (I := I) s).encode) (q := 0) (by simp [value?])
    simpa using this
  · rw [sqrt, Software.sqrt, Software.mixedSqrt_positive I I .nearestEven a q hq h]
    have hs := Software.roundSqrt_spec I .nearestEven q h.le
    have hr0 : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast h)
    rw [rnd_fin hl, val_iff_decode]
    exact hs.finite (no_overflow hr0 hm)
end words
end CellLists
