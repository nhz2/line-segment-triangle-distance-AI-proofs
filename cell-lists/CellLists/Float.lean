import DistanceAccuracy.FmaSwapFinal
import FP.IEEE.Software.Sqrt
import FP.IEEE.Software.Neighbors

/-!
# Julia's scalar float operations on IEEE words

`DistanceAccuracy.IEEEAlgorithm` already has `add`, `sub`, `mul`, `div`, `fma`,
`neg`, and `dot3`. This file adds the other operations the cell lists use, and
one value semantics for all of them, `Val w v`: the word `w` is not a NaN and
has the extended real value `v`. Overflow is kept as an infinite value.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm
open DistanceAccuracy.IEEEBridge DistanceAccuracy.OperationBounds

section ops
variable (I : Interchange) [I.Valid]

def le (a b : I.Word) : Bool := (Software.compare I I .quiet .le a b).value
def isNaN (a : I.Word) : Bool := Software.isNaN I a
def signbit (a : I.Word) : Bool := I.negative a
def abs (a : I.Word) : I.Word := (Software.abs I a).value
def sqrt (a : I.Word) : I.Word := (Software.sqrt I .nearestEven a).value
def prevfloat (a : I.Word) : I.Word := (Software.nextDown I a).value
/-- `inv(x) = one(x)/x` -/
def inv (a : I.Word) : I.Word := div I (one I) a
/-- `F(n)` for an `Int` `n`. -/
def ofInt (n : ℤ) : I.Word := (Software.roundWithMode I .nearestEven (n : ℚ) false).value
/-- `F(Inf)` -/
def inf : I.Word := (Datum.infinity (I := I) false).encode
/-- `min` of two floats, IEEE `minimum`: NaN if either is. -/
def jmin (a b : I.Word) : I.Word :=
  if isNaN I a then a else if isNaN I b then b
  else if lt I a b then a else if lt I b a then b else if signbit I a then a else b
/-- `max` of two floats, IEEE `maximum`: NaN if either is. -/
def jmax (a b : I.Word) : I.Word :=
  if isNaN I a then a else if isNaN I b then b
  else if lt I b a then a else if lt I a b then b else if signbit I a then b else a
/-- `clamp(x, lo, hi)` -/
def clamp (x lo hi : I.Word) : I.Word :=
  if gt I x hi then hi else if lt I x lo then lo else x
def relu (x : I.Word) : I.Word := if gt I x (zero I) then x else zero I
/-- `floor(Int, x)`, or `none` where Julia throws an `InexactError`: for NaN,
infinities, and results that don't fit in an `Int64`. -/
def floorInt (x : I.Word) : Option ℤ :=
  match value? I x with
  | none => none
  | some q => if -2^63 ≤ ⌊q⌋ ∧ ⌊q⌋ < 2^63 then some ⌊q⌋ else none
end ops

section val
variable (I : Interchange)

/-- The extended real value of a rational, `⊥`, or `⊤`. -/
noncomputable def toE : Software.ExtendedReal → EReal
  | none => ⊥
  | some none => ⊤
  | some (some q) => ((q : ℝ) : EReal)

/-- The word `w` is not a NaN, and has the extended real value `v`. -/
def Val (w : I.Word) (v : EReal) : Prop :=
  (Software.orderedValue (Datum.decode I w)).map toE = some v

variable {I}

lemma Val.unique {w : I.Word} {a b : EReal} (ha : Val I w a) (hb : Val I w b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

lemma toE_lt {a b : Software.ExtendedReal} : toE a < toE b ↔ a < b := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · simp only [toE, bot_lt_top, true_iff]; exact WithBot.bot_lt_coe _
  · simp only [toE, EReal.bot_lt_coe, true_iff]; exact WithBot.bot_lt_coe _
  · simp only [toE, not_top_lt, false_iff]; exact not_lt.mpr bot_le
  · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · simp only [toE, not_top_lt, false_iff]
    exact not_lt.mpr (WithBot.coe_le_coe.mpr le_top)
  · simp only [toE, not_lt_bot, false_iff]; exact not_lt.mpr bot_le
  · simp only [toE, EReal.coe_lt_top, true_iff]
    exact WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top a)
  · simp only [toE, EReal.coe_lt_coe_iff, Rat.cast_lt]
    exact (WithBot.coe_lt_coe.trans WithTop.coe_lt_coe).symm

lemma toE_inj {a b : Software.ExtendedReal} : toE a = toE b ↔ a = b := by
  constructor
  · intro h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · exact absurd h (toE_lt.mpr h1).ne
    · exact h1
    · exact absurd h (toE_lt.mpr h1).ne'
  · rintro rfl; rfl

lemma compare_val {a b : I.Word} {x y : EReal} (r : Software.Relation)
    (ha : Val I a x) (hb : Val I b y) :
    (Software.compare I I .quiet r a b).value =
      if x < y then r.less else if x = y then r.equal else r.greater := by
  unfold Val at ha hb
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hb
  simp only [Software.compare, Software.compareDatum, hp, hq, toE_lt, toE_inj, compareOfLessAndEq]
  split_ifs <;> rfl

lemma lt_val {a b : I.Word} {x y : EReal} (ha : Val I a x) (hb : Val I b y) :
    lt I a b = true ↔ x < y := by
  rw [lt, compare_val _ ha hb]
  split_ifs with h1 h2 <;> simp [Software.Relation.lt, h1]

lemma gt_val {a b : I.Word} {x y : EReal} (ha : Val I a x) (hb : Val I b y) :
    gt I a b = true ↔ y < x := by
  rw [gt, compare_val _ ha hb]
  split_ifs with h1 h2
  · simp [Software.Relation.gt, h1.le]
  · simp [Software.Relation.gt, h2]
  · simp only [Software.Relation.gt, true_iff]
    exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)

lemma le_val {a b : I.Word} {x y : EReal} (ha : Val I a x) (hb : Val I b y) :
    le I a b = true ↔ x ≤ y := by
  rw [le, compare_val _ ha hb]
  split_ifs with h1 h2
  · simp [Software.Relation.le, h1.le]
  · simp [Software.Relation.le, h2]
  · simp only [Software.Relation.le, Bool.false_eq_true, false_iff, not_le]
    exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)

/-- Either a NaN, or some value. -/
lemma nan_or_val (w : I.Word) : isNaN I w = true ∨ ∃ v, Val I w v := by
  have h := Software.orderedValue_none (Datum.decode I w)
  cases ho : Software.orderedValue (Datum.decode I w) with
  | none => left; simpa [ho, isNaN, Software.isNaN] using h.symm
  | some v => right; exact ⟨toE v, by simp [Val, ho]⟩

lemma Val.not_nan {w : I.Word} {v : EReal} (h : Val I w v) : isNaN I w = false := by
  have h' := Software.orderedValue_none (Datum.decode I w)
  obtain ⟨p, hp, -⟩ := Option.map_eq_some_iff.mp h
  simpa [hp, isNaN, Software.isNaN] using h'.symm

lemma compare_nan {a b : I.Word} (r : Software.Relation) (h : isNaN I a = true ∨ isNaN I b = true) :
    (Software.compare I I .quiet r a b).value = r.unordered := by
  have h' := Software.compareDatum_unordered (Datum.decode I a) (Datum.decode I b)
  have : ((Datum.decode I a).isNaN || (Datum.decode I b).isNaN) = true := by
    simpa [isNaN, Software.isNaN] using h
  rw [this, Option.isNone_iff_eq_none] at h'
  simp [Software.compare, h', Software.Relation.holds]

lemma lt_nan {a b : I.Word} (h : isNaN I a = true ∨ isNaN I b = true) : lt I a b = false :=
  compare_nan _ h
lemma gt_nan {a b : I.Word} (h : isNaN I a = true ∨ isNaN I b = true) : gt I a b = false :=
  compare_nan _ h
lemma le_nan {a b : I.Word} (h : isNaN I a = true ∨ isNaN I b = true) : le I a b = false :=
  compare_nan _ h

lemma val_of_value {w : I.Word} {q : ℚ} (h : value? I w = some q) : Val I w ((q : ℝ) : EReal) := by
  simp [Val, Software.orderedValue_of_toRat _ q h]
  rfl

lemma value_of_val {w : I.Word} {x : ℝ} (h : Val I w (x : EReal)) :
    ∃ q : ℚ, value? I w = some q ∧ (q : ℝ) = x := by
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  cases hd : Datum.decode I w with
  | infinity s =>
    rw [hd] at hp
    cases s
    · simp only [Software.orderedValue, Bool.false_eq_true, if_false, Option.some.injEq] at hp
      subst hp; exact absurd he (EReal.coe_ne_top x).symm
    · simp only [Software.orderedValue, if_true, Option.some.injEq] at hp
      subst hp; exact absurd he (EReal.coe_ne_bot x).symm
  | quietNaN => rw [hd] at hp; simp [Software.orderedValue] at hp
  | signalingNaN => rw [hd] at hp; simp [Software.orderedValue] at hp
  | zero s =>
    rw [hd] at hp
    simp only [Software.orderedValue, Option.some.injEq] at hp
    subst hp
    exact ⟨_, by simp [value?, hd, Datum.toRat?, Datum.isFinite], EReal.coe_eq_coe_iff.mp he⟩
  | subnormal s f h' =>
    rw [hd] at hp
    simp only [Software.orderedValue, Option.some.injEq] at hp
    subst hp
    exact ⟨_, by simp [value?, hd, Datum.toRat?, Datum.isFinite], EReal.coe_eq_coe_iff.mp he⟩
  | normal s e f h1 h2 =>
    rw [hd] at hp
    simp only [Software.orderedValue, Option.some.injEq] at hp
    subst hp
    exact ⟨_, by simp [value?, hd, Datum.toRat?, Datum.isFinite], EReal.coe_eq_coe_iff.mp he⟩

lemma val_of_infinity {w : I.Word} {s : Bool} (h : Datum.decode I w = .infinity s) :
    Val I w (if s then ⊥ else ⊤) := by
  cases s <;> simp [Val, h, Software.orderedValue] <;> rfl

lemma infinity_of_top {w : I.Word} (h : Val I w ⊤) : Datum.decode I w = .infinity false := by
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  cases hd : Datum.decode I w with
  | infinity s =>
    cases s
    · rfl
    · rw [hd] at hp; simp only [Software.orderedValue, if_true, Option.some.injEq] at hp
      subst hp; exact absurd he bot_ne_top
  | quietNaN => rw [hd] at hp; simp [Software.orderedValue] at hp
  | signalingNaN => rw [hd] at hp; simp [Software.orderedValue] at hp
  | _ => rw [hd] at hp; simp only [Software.orderedValue, Option.some.injEq] at hp
         subst hp; exact absurd he (EReal.coe_ne_top _)

lemma infinity_of_bot {w : I.Word} (h : Val I w ⊥) : Datum.decode I w = .infinity true := by
  obtain ⟨p, hp, he⟩ := Option.map_eq_some_iff.mp h
  cases hd : Datum.decode I w with
  | infinity s =>
    cases s
    · rw [hd] at hp; simp only [Software.orderedValue, Bool.false_eq_true, if_false, Option.some.injEq] at hp
      subst hp; exact absurd he.symm bot_ne_top
    · rfl
  | quietNaN => rw [hd] at hp; simp [Software.orderedValue] at hp
  | signalingNaN => rw [hd] at hp; simp [Software.orderedValue] at hp
  | _ => rw [hd] at hp; simp only [Software.orderedValue, Option.some.injEq] at hp
         subst hp; exact absurd he (EReal.coe_ne_bot _)

variable [I.Valid]

lemma val_iff_decode {w : I.Word} {x : ℝ} : Val I w (x : EReal) ↔ I.decode? w = some x := by
  constructor
  · intro h
    obtain ⟨q, hq, rfl⟩ := value_of_val h
    exact real_decode I hq
  · intro h
    obtain ⟨q, hq, rfl⟩ := rat_of_real I h
    exact val_of_value hq

/-! ### min, max, clamp, relu -/

lemma jmin_val {a b : I.Word} {x y : EReal} (ha : Val I a x) (hb : Val I b y) :
    Val I (jmin I a b) (min x y) := by
  unfold jmin
  rw [if_neg (by simp [ha.not_nan]), if_neg (by simp [hb.not_nan])]
  split_ifs with h1 h2 h3
  · rwa [min_eq_left ((lt_val ha hb).mp h1).le]
  · rwa [min_eq_right ((lt_val hb ha).mp h2).le]
  · rw [lt_val ha hb] at h1; rwa [min_eq_left]; rw [lt_val hb ha] at h2; exact not_lt.mp h2
  · rw [lt_val ha hb] at h1; rwa [min_eq_right]; exact not_lt.mp h1

lemma jmax_val {a b : I.Word} {x y : EReal} (ha : Val I a x) (hb : Val I b y) :
    Val I (jmax I a b) (max x y) := by
  unfold jmax
  rw [if_neg (by simp [ha.not_nan]), if_neg (by simp [hb.not_nan])]
  split_ifs with h1 h2 h3
  · rwa [max_eq_left ((lt_val hb ha).mp h1).le]
  · rwa [max_eq_right ((lt_val ha hb).mp h2).le]
  · rw [lt_val hb ha] at h1; rwa [max_eq_right]; exact not_lt.mp h1
  · rw [lt_val ha hb] at h2; rwa [max_eq_left]; exact not_lt.mp h2

omit [I.Valid] in
lemma jmin_nan {a b : I.Word} (h : isNaN I a = true ∨ isNaN I b = true) :
    isNaN I (jmin I a b) = true := by
  unfold jmin
  by_cases h1 : isNaN I a = true
  · simp [h1]
  · have h2 := h.resolve_left h1; simp [h1, h2]

omit [I.Valid] in
lemma jmax_nan {a b : I.Word} (h : isNaN I a = true ∨ isNaN I b = true) :
    isNaN I (jmax I a b) = true := by
  unfold jmax
  by_cases h1 : isNaN I a = true
  · simp [h1]
  · have h2 := h.resolve_left h1; simp [h1, h2]

lemma clamp_val {x lo hi : I.Word} {a l h : EReal} (hx : Val I x a) (hl : Val I lo l)
    (hh : Val I hi h) (hlh : l ≤ h) : Val I (clamp I x lo hi) (max l (min a h)) := by
  unfold clamp
  split_ifs with h1 h2
  · rw [gt_val hx hh] at h1; rwa [min_eq_right h1.le, max_eq_right hlh]
  · rw [lt_val hx hl] at h2; rwa [min_eq_left (h2.le.trans hlh), max_eq_left h2.le]
  · rw [gt_val hx hh, not_lt] at h1; rw [lt_val hx hl, not_lt] at h2
    rwa [min_eq_left h1, max_eq_right h2]

omit [I.Valid] in
lemma clamp_nan {x lo hi : I.Word} (h : isNaN I x = true) : clamp I x lo hi = x := by
  simp [clamp, gt_nan (Or.inl h), lt_nan (Or.inl h)]

lemma zero_val : Val I (zero I) ((0 : ℝ) : EReal) := by
  have := val_of_value (zero_value I); simpa using this

lemma relu_val {x : I.Word} {a : ℝ} (hx : Val I x (a : EReal)) :
    Val I (relu I x) ((max a 0 : ℝ) : EReal) := by
  unfold relu
  split_ifs with h
  · rw [gt_val hx zero_val, EReal.coe_lt_coe_iff] at h; rwa [max_eq_left h.le]
  · rw [gt_val hx zero_val, EReal.coe_lt_coe_iff, not_lt] at h
    rw [max_eq_right h]; exact zero_val

/-! ### rounding with overflow to infinity -/

/-- Round to nearest even, with overflow to a signed infinity. -/
noncomputable def rnd (F : FP.IEEE.Format) (x : ℝ) : EReal :=
  if |x| < F.overflowThreshold then (F.roundFinite x : EReal) else if x < 0 then ⊥ else ⊤

omit [I.Valid] in
lemma rnd_fin {F : FP.IEEE.Format} {x : ℝ} (h : |x| < F.overflowThreshold) :
    rnd F x = (F.roundFinite x : EReal) := if_pos h

lemma round_val (q : ℚ) (s : Bool) :
    Val I (Software.roundWithMode I .nearestEven q s).value (rnd I.format (q : ℝ)) := by
  by_cases h : |(q : ℝ)| < I.format.overflowThreshold
  · rw [rnd_fin h, val_iff_decode, Software.roundWithMode_even_cast, FP.IEEE.Format.round?, if_pos h]
  · have hs := (Software.roundWithMode_spec I .nearestEven q s).overflow_infinite
    have ho : Spec.OverflowWithMode I.format .nearestEven (q : ℝ) := by
      by_contra hc
      have h1 : Software.overflowWithMode I.format .nearestEven q = false := by
        cases hh : Software.overflowWithMode I.format .nearestEven q
        · rfl
        · exact absurd ((Software.overflowWithMode_spec _ _ _).mp hh) hc
      exact hc ((Software.overflow_even_real_iff I.format q).mpr h)
    have hd := hs ho (by simp [Spec.OverflowToInfinity])
    have hv := val_of_infinity hd
    have hq0 : (q : ℝ) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at h; exact h I.format.overflowThreshold_pos
    have : (if Spec.realSign (q : ℝ) s then (⊥ : EReal) else ⊤) = rnd I.format (q : ℝ) := by
      rw [rnd, if_neg h]
      by_cases hn : (q : ℝ) < 0
      · simp [Spec.realSign, hn, hn.ne]
      · simp [Spec.realSign, hn, hq0]
    rwa [this] at hv

lemma binary_val (op : BinaryOp) {a b : I.Word} {x y : ℝ}
    (ha : Val I a (x : EReal)) (hb : Val I b (y : EReal)) :
    Val I (Software.binary I op .nearestEven a b).value (rnd I.format (Spec.binaryExact op x y)) := by
  obtain ⟨p, hp, rfl⟩ := value_of_val ha
  obtain ⟨q, hq, rfl⟩ := value_of_val hb
  rw [Software.binary_finite I op .nearestEven a b p q hp hq, ← Software.binaryExact_cast]
  exact round_val _ _

lemma add_val {a b : I.Word} {x y : ℝ} (ha : Val I a (x : EReal)) (hb : Val I b (y : EReal)) :
    Val I (add I a b) (rnd I.format (x + y)) := binary_val .add ha hb
lemma sub_val {a b : I.Word} {x y : ℝ} (ha : Val I a (x : EReal)) (hb : Val I b (y : EReal)) :
    Val I (sub I a b) (rnd I.format (x - y)) := binary_val .sub ha hb
lemma mul_val {a b : I.Word} {x y : ℝ} (ha : Val I a (x : EReal)) (hb : Val I b (y : EReal)) :
    Val I (mul I a b) (rnd I.format (x * y)) := binary_val .mul ha hb

lemma div_val {a b : I.Word} {x y : ℝ} (ha : Val I a (x : EReal)) (hb : Val I b (y : EReal))
    (hy : y ≠ 0) : Val I (div I a b) (rnd I.format (x / y)) := by
  obtain ⟨p, hp, rfl⟩ := value_of_val ha
  obtain ⟨q, hq, rfl⟩ := value_of_val hb
  have hq0 : q ≠ 0 := by rintro rfl; exact hy (by simp)
  have := round_val (I := I) (p / q)
    ((Datum.decode I a).fields.negative ^^ (Datum.decode I b).fields.negative)
  rw [Rat.cast_div] at this
  rw [div, Software.div, Software.mixedDiv_finite I I I .nearestEven a b p q hp hq hq0]
  exact this

lemma fma_val {a b c : I.Word} {x y z : ℝ} (ha : Val I a (x : EReal)) (hb : Val I b (y : EReal))
    (hc : Val I c (z : EReal)) : Val I (fma I a b c) (rnd I.format (x * y + z)) := by
  obtain ⟨p, hp, rfl⟩ := value_of_val ha
  obtain ⟨q, hq, rfl⟩ := value_of_val hb
  obtain ⟨r, hr, rfl⟩ := value_of_val hc
  have h := Software.mixedFma_finite I I I I .nearestEven a b c p q r hp hq hr
  have h2 := round_val (I := I) (p * q + r)
    (Spec.fmaZeroSign .nearestEven (Datum.decode I a) (Datum.decode I b) (Datum.decode I c))
  push_cast at h2
  rw [fma, Software.fma, h]
  exact h2

lemma ofInt_val (n : ℤ) : Val I (ofInt I n) (rnd I.format (n : ℝ)) := by
  have := round_val (I := I) (n : ℚ) false
  rw [Rat.cast_intCast] at this
  exact this

end val
end CellLists
