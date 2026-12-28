import CellLists.Round

/-! Numeric facts about the two formats, infinite operands, and conversions. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 3000
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm
open DistanceAccuracy.IEEEBridge DistanceAccuracy.OperationBounds

section infinite
variable {I : Interchange} [I.Valid]

lemma dInf (s : Bool) : (Datum.infinity (I := I) s).isNaN = false ∧
    (Datum.infinity (I := I) s).isInfinite = true ∧ (Datum.infinity (I := I) s).isZero = false ∧
    (Datum.infinity (I := I) s).fields.negative = s := ⟨rfl, rfl, rfl, rfl⟩
lemma dZero (s : Bool) : (Datum.zero (I := I) s).isNaN = false ∧
    (Datum.zero (I := I) s).isInfinite = false ∧ (Datum.zero (I := I) s).isZero = true ∧
    (Datum.zero (I := I) s).fields.negative = s := ⟨rfl, rfl, rfl, rfl⟩

lemma datum_of_val {w : I.Word} {x : ℝ} (h : Val I w (x : EReal)) :
    (Datum.decode I w).isNaN = false ∧ (Datum.decode I w).isInfinite = false ∧
      ((Datum.decode I w).isZero = true → x = 0) ∧
      (0 < x → (Datum.decode I w).fields.negative = false) := by
  have hs := signbit_of_val h
  rw [signbit, negative_eq] at hs
  obtain ⟨q, hq, rfl⟩ := value_of_val h
  refine ⟨h.not_nan, ?_, ?_, ?_⟩
  · cases hd : Datum.decode I w <;> simp_all [value?, Datum.toRat?, Datum.isFinite, Datum.isInfinite]
  · intro hz
    cases hd : Datum.decode I w <;> simp_all [value?, Datum.isZero]
  · intro hp
    cases hn : (Datum.decode I w).fields.negative with
    | false => rfl
    | true => exact absurd (hs.1 hn) (not_le.mpr hp)

lemma sub_top {a b : I.Word} {x : ℝ} (ha : Val I a (x : EReal)) (hb : Val I b ⊤) :
    Val I (sub I a b) ⊥ := by
  obtain ⟨h1, h2, -, -⟩ := datum_of_val ha
  have h3 := infinity_of_top hb
  have : sub I a b = (Datum.infinity (I := I) true).encode := by
    simp [sub, Software.sub, Software.binary, Software.arithmeticCase, h1, h2, h3,
      dInf, dZero, Software.executeArithmeticCase, Result.pure]
  rw [this]
  simpa using val_of_infinity (I := I) (w := (Datum.infinity (I := I) true).encode) (s := true)
    (Datum.decode_encode _)

lemma inf_val : Val I (inf I) ⊤ := by
  simpa using val_of_infinity (I := I) (w := inf I) (s := false) (Datum.decode_encode _)

lemma add_top {a b : I.Word} {x : ℝ} (ha : Val I a (x : EReal)) (hb : Val I b ⊤) :
    Val I (add I a b) ⊤ := by
  obtain ⟨h1, h2, -, -⟩ := datum_of_val ha
  have h3 := infinity_of_top hb
  have : add I a b = inf I := by
    simp [add, inf, Software.add, Software.binary, Software.arithmeticCase, h1, h2, h3,
      dInf, dZero, Software.executeArithmeticCase, Result.pure]
  rw [this]; exact inf_val

lemma mul_top {a b : I.Word} (ha : (∃ x : ℝ, 0 < x ∧ Val I a (x : EReal)) ∨ Val I a ⊤)
    (hb : Val I b ⊤) : Val I (mul I a b) ⊤ := by
  have h3 := infinity_of_top hb
  have : mul I a b = inf I := by
    rcases ha with ⟨x, hx, ha⟩ | ha
    · obtain ⟨h1, h2, h4, h5⟩ := datum_of_val ha
      have h4' : (Datum.decode I a).isZero = false := by
        cases h : (Datum.decode I a).isZero
        · rfl
        · exact absurd (h4 h) hx.ne'
      simp [mul, inf, Software.mul, Software.binary, Software.arithmeticCase, h1, h2, h3, h4', h5 hx,
        dInf, dZero, Software.executeArithmeticCase,
        Result.pure]
    · have h4 := infinity_of_top ha
      simp [mul, inf, Software.mul, Software.binary, Software.arithmeticCase, h3, h4,
        dInf, dZero, Software.executeArithmeticCase,
        Result.pure]
  rw [this]; exact inf_val

lemma top_mul {a b : I.Word} {x : ℝ} (hx : 0 < x) (ha : Val I a ⊤) (hb : Val I b (x : EReal)) :
    Val I (mul I a b) ⊤ := by
  have h3 := infinity_of_top ha
  obtain ⟨h1, h2, h4, h5⟩ := datum_of_val hb
  have h4' : (Datum.decode I b).isZero = false := by
    cases h : (Datum.decode I b).isZero
    · rfl
    · exact absurd (h4 h) hx.ne'
  have : mul I a b = inf I := by
    simp [mul, inf, Software.mul, Software.binary, Software.arithmeticCase, h1, h2, h3, h4', h5 hx,
      dInf, dZero, Software.executeArithmeticCase,
      Result.pure]
  rw [this]; exact inf_val

/-- `0*Inf` is a NaN. -/
lemma zero_mul_top {a b : I.Word} (ha : Val I a ((0 : ℝ) : EReal)) (hb : Val I b ⊤) :
    isNaN I (mul I a b) = true := by
  obtain ⟨s, hs⟩ := zero_datum ha
  have h3 := infinity_of_top hb
  have hc : (Datum.decode I (mul I a b)).classify = .quietNaN := by
    have h := (Software.invalidResult_spec I).1
    simpa [mul, Software.mul, Software.binary, Software.arithmeticCase, h3, hs,
      dInf, dZero, Software.executeArithmeticCase] using h
  unfold isNaN Software.isNaN
  cases hd : Datum.decode I (mul I a b) with
  | zero s => rw [hd] at hc; cases s <;> simp [Datum.classify] at hc
  | subnormal s => rw [hd] at hc; cases s <;> simp [Datum.classify] at hc
  | normal s => rw [hd] at hc; cases s <;> simp [Datum.classify] at hc
  | infinity s => rw [hd] at hc; cases s <;> simp [Datum.classify] at hc
  | quietNaN => rfl
  | signalingNaN => rfl

/-- `inv(abs(0)) == Inf` -/
lemma inv_abs_zero {a : I.Word} (hone : Val I (one I) ((1 : ℝ) : EReal))
    (ha : Val I a ((0 : ℝ) : EReal)) : Val I (inv I (abs I a)) ⊤ := by
  obtain ⟨s, hs⟩ := zero_datum ha
  have h1 : Datum.decode I (abs I a) = .zero false := by rw [abs_datum, hs]; rfl
  obtain ⟨h2, h3, h4, h5⟩ := datum_of_val hone
  have h4' : (Datum.decode I (one I)).isZero = false := by
    cases h : (Datum.decode I (one I)).isZero
    · rfl
    · exact absurd (h4 h) one_ne_zero
  have : inv I (abs I a) = inf I := by
    simp [inv, div, inf, Software.div, Software.mixedDiv, Software.divisionCase, h1, h2, h3, h4',
      h5 one_pos, dInf, dZero,
      Software.executeDivisionCase]
  rw [this]; exact inf_val

lemma floorInt_val {w : I.Word} {x : ℝ} (h : Val I w (x : EReal)) (hx : |x| ≤ 2 ^ 62) :
    floorInt I w = some ⌊x⌋ := by
  obtain ⟨q, hq, rfl⟩ := value_of_val h
  have hb := abs_le.mp hx
  have hf : ⌊(q : ℝ)⌋ = ⌊q⌋ := Rat.floor_cast q
  have h1 : (-2 ^ 62 : ℤ) ≤ ⌊(q : ℝ)⌋ := Int.le_floor.mpr (by push_cast; linarith [hb.1])
  have h2 : ⌊(q : ℝ)⌋ ≤ (2 ^ 62 : ℤ) := by
    have := (Int.floor_le (q : ℝ)).trans hb.2
    exact_mod_cast this
  rw [hf] at h1 h2
  simp only [floorInt, hq, hf]
  rw [if_pos ⟨by omega, by omega⟩]

lemma floorInt_some {w : I.Word} {n : ℤ} (h : floorInt I w = some n) :
    ∃ x : ℝ, Val I w (x : EReal) ∧ n = ⌊x⌋ := by
  unfold floorInt at h
  cases hv : value? I w with
  | none => simp [hv] at h
  | some q =>
    simp only [hv] at h
    split_ifs at h
    exact ⟨q, val_of_value hv, by rw [Rat.floor_cast]; exact (Option.some.inj h).symm⟩
end infinite

/-! ### Format constants -/

/-- `maxintfloat(F)` -/
def maxint : Format → ℤ
  | .binary32 => 2 ^ 24
  | .binary64 => 2 ^ 53

variable (fmt : Format)

/-- half of `eps(F)` -/
noncomputable abbrev uu : ℝ := fmt.interchange.format.unitRoundoff
/-- the least subnormal -/
noncomputable abbrev et : ℝ := fmt.interchange.format.minSubnormal
/-- `floatmin(F)^(1/4)` -/
noncomputable abbrev mm : ℝ := fourthRoot fmt.interchange.format.minNormal
/-- a power of two at least `floatmax(F)^(1/4)/4` -/
noncomputable abbrev cc : ℝ := fmt.coordinateCeiling
noncomputable abbrev th : ℝ := fmt.interchange.format.overflowThreshold

lemma uu_eq : uu fmt = fmt.rho := by
  cases fmt; exacts [fp32_parameters.1, fp64_parameters.1]
lemma mm_eq : mm fmt = fourthRoot fmt.leastNormal := by
  cases fmt; exacts [congrArg _ fp32_parameters.2.1, congrArg _ fp64_parameters.2.1]
lemma et_eq : et fmt = fmt.leastSubnormal := by
  cases fmt; exacts [fp32_parameters.2.2, fp64_parameters.2.2]

lemma uu_pos : 0 < uu fmt := FP.IEEE.Format.unitRoundoff_pos _
lemma uu_le : uu fmt ≤ 1 / 2 ^ 24 := uu_eq fmt ▸ fmt.rho_le
lemma et_pos : 0 < et fmt := eta_pos
lemma mm_le_one : mm fmt ≤ 1 := mm_eq fmt ▸ fmt.normalRoot_le_one
lemma rootLower_le_mm : fmt.rootLower ≤ mm fmt := mm_eq fmt ▸ fmt.rootLower_le
lemma mm_pos : 0 < mm fmt := lt_of_lt_of_le
  (by cases fmt <;> norm_num [Format.rootLower]) (rootLower_le_mm fmt)
lemma cc_ge : 2 ^ 30 ≤ cc fmt := by
  cases fmt <;> norm_num [cc, Format.coordinateCeiling]
lemma cc_pos : 0 < cc fmt := lt_of_lt_of_le (by norm_num) (cc_ge fmt)
lemma maxint_le : ((maxint fmt : ℤ) : ℝ) ≤ cc fmt := by
  cases fmt <;> norm_num [maxint, cc, Format.coordinateCeiling]
lemma maxint_le62 : maxint fmt ≤ 2 ^ 53 := by cases fmt <;> norm_num [maxint]
lemma maxint_eq : maxint fmt = 2 ^ fmt.interchange.format.precision := by
  cases fmt <;> rfl
lemma th_ge : 2 ^ 20 * cc fmt ^ 3 ≤ th fmt := by
  cases fmt <;> norm_num [cc, Format.coordinateCeiling, Format.interchange, fp32, fp64,
    FP.IEEE.binary32, FP.IEEE.binary64, FP.IEEE.Format.overflowThreshold]
lemma emax_ge : 2 ^ 20 * cc fmt ^ 3 ≤ 2 ^ fmt.interchange.format.emax := by
  cases fmt <;> norm_num [cc, Format.coordinateCeiling, Format.interchange, fp32, fp64,
    FP.IEEE.binary32, FP.IEEE.binary64]

/-- An upper bound for the root of the least subnormal. -/
noncomputable abbrev rt : ℝ := Real.sqrt (et fmt)
lemma rt_sq : rt fmt ^ 2 = et fmt := Real.sq_sqrt (et_pos fmt).le
lemma rt_pos : 0 < rt fmt := Real.sqrt_pos.mpr (et_pos fmt)

noncomputable def rtUpper : Format → ℝ
  | .binary32 => 1 / 2 ^ 74
  | .binary64 => 1 / 2 ^ 537

lemma rt_le : rt fmt ≤ rtUpper fmt := by
  rw [rt, et_eq]
  apply Real.sqrt_le_iff.mpr
  cases fmt <;> norm_num [rtUpper, Format.leastSubnormal]

lemma k1 : 10 ^ 6 * cc fmt * et fmt ≤ uu fmt ^ 2 * (mm fmt / 64) := by
  have h : 10 ^ 6 * cc fmt * et fmt ≤ uu fmt ^ 2 * (fmt.rootLower / 64) := by
    rw [et_eq, uu_eq]
    cases fmt <;> norm_num [cc, Format.coordinateCeiling, Format.leastSubnormal, Format.rho,
      Format.rootLower]
  have := rootLower_le_mm fmt
  have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 64))
    (sq_nonneg (uu fmt))
  linarith

lemma k2 : 1000 * rt fmt ≤ uu fmt * (mm fmt / 64) := by
  have h : 1000 * rtUpper fmt ≤ uu fmt * (fmt.rootLower / 64) := by
    rw [uu_eq]
    cases fmt <;> norm_num [rtUpper, Format.rho, Format.rootLower]
  have := rootLower_le_mm fmt
  have := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by norm_num : (0:ℝ) ≤ 64))
    (uu_pos fmt).le
  linarith [rt_le fmt]

lemma k3 : 1000 * rt fmt * cc fmt ≤ mm fmt := by
  have h : 1000 * rtUpper fmt * cc fmt ≤ fmt.rootLower := by
    cases fmt <;> norm_num [rtUpper, cc, Format.coordinateCeiling, Format.rootLower]
  have h2 := mul_le_mul_of_nonneg_right (rt_le fmt) (cc_pos fmt).le
  linarith [rootLower_le_mm fmt]

lemma one_val : Val fmt.interchange (one fmt.interchange) ((1 : ℝ) : EReal) := by
  have : value? fmt.interchange (one fmt.interchange) = some 1 := by
    cases fmt; exacts [one_fp32, one_fp64]
  simpa using val_of_value this

lemma int_rep {n : ℤ} (h : |n| ≤ maxint fmt) :
    fmt.interchange.format.Representable (n : ℝ) := by
  apply rep_int (maxint_eq fmt ▸ h) <;>
  cases fmt <;> norm_num [Format.interchange, fp32, fp64, FP.IEEE.binary32, FP.IEEE.binary64]

lemma int_val {n : ℤ} (h : |n| ≤ maxint fmt) :
    Val fmt.interchange (ofInt fmt.interchange n) ((n : ℝ) : EReal) := by
  have := ofInt_val (I := fmt.interchange) n
  rwa [rnd_rep (int_rep fmt h)] at this

lemma prevfloat_val {n : ℤ} (h1 : 1 ≤ n) (h : n ≤ maxint fmt) :
    ∃ y : ℝ, Val fmt.interchange (prevfloat fmt.interchange (ofInt fmt.interchange n)) (y : EReal) ∧
      y < n ∧ (n : ℝ) - 1 ≤ y ∧
      ∀ z : ℝ, fmt.interchange.format.Representable z → z < n → z ≤ y := by
  have hn := int_val fmt (n := n) (abs_le.mpr ⟨by omega, h⟩)
  obtain ⟨q, hq, hqn⟩ := value_of_val hn
  rcases Software.nextDown_finite_spec fmt.interchange _ q hq with ⟨y, hy, hr, hlt, hle⟩ | ⟨-, hz⟩
  · rw [hqn] at hlt hle
    refine ⟨y, val_iff_decode.mpr hy, hlt, ?_, hle⟩
    have := hle ((n - 1 : ℤ) : ℝ) (int_rep fmt (abs_le.mpr ⟨by omega, by omega⟩))
      (by push_cast; linarith)
    push_cast at this; exact this
  · have := hz 0 (FP.IEEE.Format.representable_zero _)
    rw [hqn] at this
    have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
    linarith
end CellLists
