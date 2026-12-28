import CellLists.Visited
import DistanceAccuracy.Geometry
import DistanceAccuracy.FormatRange

/-!
# The contract, and what is the same for the three cell lists

`ObjRules` ties calls to the entries of one insertion. `Contract` in
`Main.lean` combines these rules in the order of a query.
-/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

/-- The `map_nearby` error bound in SimplexCellLists.jl 0.3.5 (commit `3a49ac7`).
`E = 64*eps(F)*ℓ + floatmin(F)^(1/4)`, where `eps(F)` is twice the unit roundoff. -/
noncomputable def margin (fmt : DistanceAccuracy.Format) (L : ℝ) : ℝ :=
  64 * (2 * fmt.interchange.format.unitRoundoff) * L +
    fourthRoot fmt.interchange.format.minNormal

lemma margin_eq (fmt : DistanceAccuracy.Format) (L : ℝ) :
    margin fmt L = 128 * (uu fmt * L) + mm fmt := by
  unfold margin
  ring

/-- Rules 1 to 5 for one insertion and a coordinate bound `L`. -/
def RulesAt {fmt : DistanceAccuracy.Format} {E : Type}
    (pos : Vec3 fmt.interchange) (x : Simplex fmt.interchange) (cutoff : EReal)
    (calls : List (E × Vec3 fmt.interchange)) (L : ℝ) : Prop :=
  let d := distance fmt.interchange (.point pos) x
  -- 1. exactly one call if `d < cutoff - E`
  (((d + margin fmt L : ℝ) : EReal) < cutoff → calls.length = 1) ∧
  -- 2. no call if `d > cutoff + E`
  (cutoff < ((d - margin fmt L : ℝ) : EReal) → calls = []) ∧
  -- 3. at most one call
  calls.length ≤ 1 ∧
  ∀ c ∈ calls,
    (∀ k, ∃ s : ℝ, fmt.interchange.decode? (c.2 k) = some s) ∧
    -- 4. `norm(sep)` is within `E` of `d`
    |‖decodeVec fmt.interchange c.2‖ - d| ≤ margin fmt L ∧
    -- 5. `pos + sep` is within `E` of the object
    Metric.infDist (decodeVec fmt.interchange pos + decodeVec fmt.interchange c.2)
      (carrier fmt.interchange x) ≤ margin fmt L

/-- Every callback uses a complete entry from this insertion's own list `src`,
even when some coordinates exceed the limits. The five numerical rules apply
for every admissible bound, including the largest absolute input coordinate. -/
def ObjRules {fmt : DistanceAccuracy.Format} {E : Type} (src : List (Z3 × E))
    (pos : Vec3 fmt.interchange) (x : Simplex fmt.interchange) (cutoff : EReal)
    (calls : List (E × Vec3 fmt.interchange)) : Prop :=
  (∀ c ∈ calls, ∃ i, (i, c.1) ∈ src) ∧
  ∀ L, admissible fmt.interchange (.point pos) x L → RulesAt pos x cutoff calls L

/-! ### Histories -/

/-- `cell_add!` and `cell_clear!` -/
inductive Op (S T : Type) where
  | add (x : S) (id : T)
  | clear

section
variable {I : Interchange} [I.Valid] {S T E : Type}

/-- Do an operation on a list, and keep track of the objects in it. An addition
that throws doesn't change the list. -/
def step (add : Grid I E → S → T → Exec (Grid I E)) (s : Grid I E × List (S × T)) :
    Op S T → Grid I E × List (S × T)
  | .clear => (s.1.clear, [])
  | .add x id =>
    match add s.1 x id with
    | .ok g => (g, s.2 ++ [(x, id)])
    | .error _ => s

/-- Do operations in order. -/
def runOps (add : Grid I E → S → T → Exec (Grid I E)) (g : Grid I E) (ops : List (Op S T)) :
    Grid I E × List (S × T) := ops.foldl (step add) (g, [])

/-- What to prove about an `add`. It stores the entries `src`, for which `Emits`
holds, or throws an `ArgumentError` or `InexactError`. -/
def AddSpec (sz : Z3) (h2 : I.Word) (add : Grid I E → S → T → Exec (Grid I E))
    (Emits : S → T → List (Z3 × E) → Prop) : Prop :=
  ∀ (g : Grid I E) em x id, g.Holds em → g.size = sz → g.h2 = h2 →
    (∃ g' src, add g x id = .ok g' ∧ g'.size = sz ∧ g'.h2 = h2 ∧ (∀ s ∈ src, InBox sz s.1) ∧
      g'.Holds (em ++ src.map fun s => (linear sz s.1, s.2)) ∧ Emits x id src) ∨
    add g x id = .error .argument ∨ add g x id = .error .inexact

/-- The entries of all of the objects. -/
def allEntries (sz : Z3) (srcs : List (List (Z3 × E))) : List (ℤ × E) :=
  srcs.flatMap fun src => src.map fun s => (linear sz s.1, s.2)

theorem runOps_holds {sz : Z3} {h2 : I.Word} {add : Grid I E → S → T → Exec (Grid I E)}
    {Emits : S → T → List (Z3 × E) → Prop} (ha : AddSpec sz h2 add Emits) {g : Grid I E}
    (hg : g.Holds []) (h1 : g.size = sz) (h2' : g.h2 = h2) (ops : List (Op S T)) :
    ∃ srcs, (runOps add g ops).1.Holds (allEntries sz srcs) ∧ (runOps add g ops).1.size = sz ∧
      (runOps add g ops).1.h2 = h2 ∧ (∀ src ∈ srcs, ∀ s ∈ src, InBox sz s.1) ∧
      List.Forall₂ (fun o src => Emits o.1 o.2 src) (runOps add g ops).2 srcs := by
  unfold runOps
  suffices h : ∀ (ops : List (Op S T)) (s : Grid I E × List (S × T)) (srcs : List (List (Z3 × E))),
      s.1.Holds (allEntries sz srcs) → s.1.size = sz → s.1.h2 = h2 →
      (∀ src ∈ srcs, ∀ s ∈ src, InBox sz s.1) →
      List.Forall₂ (fun o src => Emits o.1 o.2 src) s.2 srcs →
      ∃ srcs, (ops.foldl (step add) s).1.Holds (allEntries sz srcs) ∧
        (ops.foldl (step add) s).1.size = sz ∧ (ops.foldl (step add) s).1.h2 = h2 ∧
        (∀ src ∈ srcs, ∀ s ∈ src, InBox sz s.1) ∧
        List.Forall₂ (fun o src => Emits o.1 o.2 src) (ops.foldl (step add) s).2 srcs from
    h ops (g, []) [] hg h1 h2' (by simp) .nil
  intro ops
  induction ops with
  | nil => intro s srcs a b c d e; exact ⟨srcs, a, b, c, d, e⟩
  | cons op ops ih =>
    intro s srcs a b c d e
    rw [List.foldl_cons]
    cases op with
    | clear => exact ih _ [] a.clear b c (by simp) .nil
    | add x id =>
      rcases ha s.1 _ x id a b c with ⟨g', src, h, hs, hh, hb, hh', he⟩ | h | h
      · have hstep : step add s (.add x id) = (g', s.2 ++ [(x, id)]) := by simp [step, h]
        rw [hstep]
        refine ih _ (srcs ++ [src]) (by simpa [allEntries] using hh') hs hh ?_ ?_
        · intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact d t ht
          · rw [List.mem_singleton] at ht; subst ht; exact hb
        · exact List.rel_append e (.cons he .nil)
      · have hstep : step add s (.add x id) = s := by simp [step, h]
        rw [hstep]; exact ih _ srcs a b c d e
      · have hstep : step add s (.add x id) = s := by simp [step, h]
        rw [hstep]; exact ih _ srcs a b c d e

/-! ### Calls for each object -/

open Classical in
/-- The calls for the entries `src` of one object, when a query visits `vis`. -/
noncomputable def objCalls (hit : Z3 → E → Option (Vec3 I)) (vis : List Z3) (src : List (Z3 × E)) :
    List (E × Vec3 I) :=
  src.flatMap fun s => if s.1 ∈ vis then (hit s.1 s.2).toList.map fun v => (s.2, v) else []

/-- A call comes from a visited cell with the very entry and separation
returned by that cell's test. No coordinate bound or ID uniqueness is needed. -/
lemma mem_objCalls {hit : Z3 → E → Option (Vec3 I)} {vis : List Z3} {src : List (Z3 × E)}
    {c : E × Vec3 I} :
    c ∈ objCalls hit vis src ↔ ∃ i, (i, c.1) ∈ src ∧ i ∈ vis ∧ hit i c.1 = some c.2 := by
  rw [objCalls, List.mem_flatMap]
  constructor
  · rintro ⟨⟨i, e⟩, h, hc⟩
    split at hc
    · next hi =>
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      exact ⟨i, h, hi, by simpa using hv⟩
    · simp at hc
  · rintro ⟨i, h, hi, he⟩
    exact ⟨(i, c.1), h, by simp [hi, he]⟩

lemma objCalls_source {hit : Z3 → E → Option (Vec3 I)} {vis : List Z3} {src : List (Z3 × E)}
    (c : E × Vec3 I) (hc : c ∈ objCalls hit vis src) : ∃ i, (i, c.1) ∈ src := by
  obtain ⟨i, h, -⟩ := mem_objCalls.mp hc
  exact ⟨i, h⟩

lemma entriesAt_append (em em' : List (ℤ × E)) (li : ℤ) :
    entriesAt (em ++ em') li = entriesAt em li ++ entriesAt em' li := by
  simp [entriesAt, List.filter_append]

lemma single_calls (hit : Z3 → E → Option (Vec3 I)) {sz : Z3} {vis : List Z3} (hn : vis.Nodup)
    (hv : ∀ i ∈ vis, InBox sz i) {i : Z3} (hi : InBox sz i) (e : E) :
    vis.flatMap (fun j => cellCalls hit (entriesAt [(linear sz i, e)] (linear sz j)) j) =
      objCalls hit vis [(i, e)] := by
  classical
  have hc : ∀ j ∈ vis, cellCalls hit (entriesAt [(linear sz i, e)] (linear sz j)) j =
      if j = i then (hit i e).toList.map fun v => (e, v) else [] := by
    intro j hj
    by_cases h : j = i
    · subst h; simp [entriesAt, cellCalls]
    · have : linear sz i ≠ linear sz j := fun h' => h (linear_inj (hv j hj) hi h'.symm)
      simp [entriesAt, cellCalls, this, h]
  rw [List.flatMap_congr hc]
  simp only [objCalls, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  generalize (hit i e).toList.map (fun v => (e, v)) = w
  clear hc hv
  induction vis with
  | nil => simp
  | cons j vis ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, ih hn.2]
    by_cases h : j = i
    · subst h; simp [hn.1]
    · simp [h, Ne.symm h]

/-- The calls of a query are the calls for each object, in some order. -/
theorem calls_perm (hit : Z3 → E → Option (Vec3 I)) {sz : Z3} {vis : List Z3} (hn : vis.Nodup)
    (hv : ∀ i ∈ vis, InBox sz i) (srcs : List (List (Z3 × E)))
    (hs : ∀ src ∈ srcs, ∀ s ∈ src, InBox sz s.1) :
    (vis.flatMap fun i => cellCalls hit (entriesAt (allEntries sz srcs) (linear sz i)) i).Perm
      (srcs.map (objCalls hit vis)).flatten := by
  have key : ∀ em em' : List (ℤ × E),
      (vis.flatMap fun i => cellCalls hit (entriesAt (em ++ em') (linear sz i)) i).Perm
        ((vis.flatMap fun i => cellCalls hit (entriesAt em (linear sz i)) i) ++
          vis.flatMap fun i => cellCalls hit (entriesAt em' (linear sz i)) i) := by
    intro em em'
    have : (fun i => cellCalls hit (entriesAt (em ++ em') (linear sz i)) i) =
        fun i => cellCalls hit (entriesAt em (linear sz i)) i ++
          cellCalls hit (entriesAt em' (linear sz i)) i := by
      funext i; rw [entriesAt_append, cellCalls, List.flatMap_append]; rfl
    rw [this]
    exact (List.flatMap_append_perm _ _ _).symm
  have hnil : (vis.flatMap fun i => cellCalls hit (entriesAt ([] : List (ℤ × E)) (linear sz i)) i) = [] := by
    simp [entriesAt, cellCalls]
  have one : ∀ src : List (Z3 × E), (∀ s ∈ src, InBox sz s.1) →
      (vis.flatMap fun i => cellCalls hit
        (entriesAt (src.map fun s => (linear sz s.1, s.2)) (linear sz i)) i).Perm (objCalls hit vis src) := by
    intro src
    induction src with
    | nil => intro _; rw [List.map_nil, hnil]; simp [objCalls]
    | cons s src ih =>
      intro h
      have h1 := key [(linear sz s.1, s.2)] (src.map fun s => (linear sz s.1, s.2))
      rw [single_calls hit hn hv (h s (by simp)) s.2] at h1
      have h2 := h1.trans (List.Perm.append_left _ (ih fun t ht => h t (by simp [ht])))
      simpa [objCalls] using h2
  induction srcs with
  | nil => rw [allEntries, List.flatMap_nil, hnil]; simp
  | cons src srcs ih =>
    have h1 := key (src.map fun s => (linear sz s.1, s.2)) (allEntries sz srcs)
    refine (by simpa [allEntries] using h1 : List.Perm _ _).trans ?_
    rw [List.map_cons, List.flatten_cons]
    exact (one src (hs src (by simp))).append (ih fun t ht => hs t (by simp [ht]))

lemma objCalls_nil (hit : Z3 → E → Option (Vec3 I)) (vis : List Z3) {src : List (Z3 × E)}
    (h : ∀ s ∈ src, hit s.1 s.2 = none) : objCalls hit vis src = [] := by
  rw [objCalls, List.flatMap_eq_nil_iff]
  intro s hs; simp [h s hs]

/-- If only one entry passes the ownership test, there is only one place for a call. -/
lemma objCalls_owner (hit : Z3 → E → Option (Vec3 I)) (vis : List Z3) {pre post : List (Z3 × E)}
    {s : Z3 × E} (h1 : ∀ s ∈ pre, hit s.1 s.2 = none) (h2 : ∀ s ∈ post, hit s.1 s.2 = none) :
    objCalls hit vis (pre ++ s :: post) = objCalls hit vis [s] := by
  have a := objCalls_nil hit vis h1; have b := objCalls_nil hit vis h2
  unfold objCalls at a b ⊢
  rw [List.flatMap_append, List.flatMap_cons, a, b]; simp
end

/-! ### The cutoff test -/

section
variable {fmt : DistanceAccuracy.Format}

lemma cut_pass {w cutoff : fmt.interchange.Word} {q : ℝ} {v : EReal}
    (hw : Val fmt.interchange w (q : EReal)) (hq : 0 ≤ q) (hv : Val fmt.interchange cutoff v)
    (h : ((Real.sqrt q + 4 * uu fmt * Real.sqrt q + 2 * rt fmt : ℝ) : EReal) ≤ v) :
    le fmt.interchange w (square fmt.interchange cutoff) = true := by
  by_cases ht : v = ⊤
  · subst ht; exact (le_val hw (mul_top (Or.inr hv) hv)).mpr le_top
  lift v to ℝ using ⟨ht, by rintro rfl; exact absurd (le_bot_iff.mp h) (EReal.coe_ne_bot _)⟩
  have h := EReal.coe_le_coe_iff.mp h
  refine (le_val hw (mul_val hv hv)).mpr (rnd_lower (mul_self_nonneg v) ?_)
  have hs := Real.sqrt_nonneg q; have hs2 := Real.mul_self_sqrt hq
  have hu := uu_pos fmt; have hu1 : uu fmt ≤ 1 / 1000 := (uu_le fmt).trans (by norm_num)
  have hr := rt_pos fmt; have hr2 := rt_sq fmt; have het := et_pos fmt
  have h1 := mul_self_le_mul_self (by positivity) h
  have huq : 0 ≤ uu fmt * q := by positivity
  have h2 : q + 8 * (uu fmt * q) + 4 * et fmt ≤ v * v := by
    have e : (Real.sqrt q + 4 * uu fmt * Real.sqrt q + 2 * rt fmt) * (Real.sqrt q + 4 * uu fmt * Real.sqrt q + 2 * rt fmt)
        = (Real.sqrt q * Real.sqrt q) * (1 + 4 * uu fmt) ^ 2 + 4 * (rt fmt * Real.sqrt q) * (1 + 4 * uu fmt)
          + 4 * rt fmt ^ 2 := by ring
    rw [e, hs2, hr2] at h1
    have : 0 ≤ 4 * (rt fmt * Real.sqrt q) * (1 + 4 * uu fmt) := by positivity
    have : 0 ≤ q * uu fmt ^ 2 := by positivity
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0:ℝ) ≤ 1 - uu fmt)
  have h4 : uu fmt * q * uu fmt ≤ uu fmt * q / 1000 := by nlinarith
  have h5 : et fmt * uu fmt ≤ et fmt / 1000 := by nlinarith
  nlinarith

lemma cut_only {w cutoff : fmt.interchange.Word} {q : ℝ} {v : EReal}
    (hw : Val fmt.interchange w (q : EReal)) (hq : 0 ≤ q) (hv : Val fmt.interchange cutoff v)
    (hv0 : 0 < v) (h : le fmt.interchange w (square fmt.interchange cutoff) = true) :
    ((Real.sqrt q - 4 * uu fmt * Real.sqrt q - 2 * rt fmt : ℝ) : EReal) ≤ v := by
  by_cases ht : v = ⊤
  · subst ht; exact le_top
  lift v to ℝ using ⟨ht, by rintro rfl; exact absurd hv0 (by simp)⟩
  have hv0 : 0 < v := by exact_mod_cast hv0
  rw [EReal.coe_le_coe_iff]
  by_contra hc
  push Not at hc
  have h := (le_val hw (mul_val hv hv)).mp h
  have hs := Real.sqrt_nonneg q; have hs2 := Real.mul_self_sqrt hq
  have hu := uu_pos fmt; have hu1 : uu fmt ≤ 1 / 1000 := (uu_le fmt).trans (by norm_num)
  have hr := rt_pos fmt; have hr2 := rt_sq fmt; have het := et_pos fmt
  set s := Real.sqrt q
  have hsu : 0 ≤ uu fmt * s := mul_nonneg hu.le hs
  have h1 : v * v ≤ (s - 4 * uu fmt * s) * (s - 4 * uu fmt * s - 2 * rt fmt) :=
    mul_le_mul (by linarith) hc.le hv0.le (by nlinarith)
  have h2 : 4 * et fmt ≤ (s - 4 * uu fmt * s) * (2 * rt fmt) := by
    have := mul_le_mul_of_nonneg_right (show 2 * rt fmt ≤ s - 4 * uu fmt * s by linarith) (by linarith : 0 ≤ 2 * rt fmt)
    nlinarith
  have huq : 0 < uu fmt * q := by
    have : 0 < s := by nlinarith
    rw [← hs2]; positivity
  have h3 : v * v ≤ q - 7 * (uu fmt * q) - 4 * et fmt := by
    have e : (s - 4 * uu fmt * s) * (s - 4 * uu fmt * s - 2 * rt fmt) =
      (s * s) * (1 - 8 * uu fmt + 16 * uu fmt ^ 2) - (s - 4 * uu fmt * s) * (2 * rt fmt) := by ring
    rw [e, hs2] at h1
    have : uu fmt * q * uu fmt ≤ uu fmt * q / 1000 := by nlinarith
    nlinarith
  have hth := rep_lt (val_rep hw)
  rw [abs_of_nonneg hq] at hth
  obtain ⟨r, hr', -, he⟩ := rnd_err (F := fmt.interchange.format) (x := v * v)
    (by rw [abs_of_nonneg (mul_self_nonneg v)]; linarith)
  rw [hr', EReal.coe_le_coe_iff] at h
  rw [abs_of_nonneg (mul_self_nonneg v)] at he
  have h4 := (abs_le.mp he).2
  have h5 := mul_le_mul_of_nonneg_left h3 hu.le
  have : 0 ≤ uu fmt * (uu fmt * q) := by positivity
  have : 0 ≤ uu fmt * et fmt := by positivity
  nlinarith

/-! ### From words to points -/

lemma decode_of_val {w : fmt.interchange.Word} {x : ℝ} (h : Val fmt.interchange w (x : EReal)) :
    fmt.interchange.decode? w = some x := (val_iff_decode).mp h

lemma decodeVec_val {w : Vec3 fmt.interchange} {x : Fin 3 → ℝ}
    (h : ∀ k, Val fmt.interchange (w k) (x k : EReal)) : decodeVec fmt.interchange w = WithLp.toLp 2 x := by
  unfold decodeVec
  congr 1
  funext k
  rw [decode_of_val (h k)]; rfl

lemma norm_sq3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

lemma norm_le_of_coords {x : E3} {a : ℝ} (ha : 0 ≤ a) (h : ∀ k, |x k| ≤ a) : ‖x‖ ≤ 7 / 4 * a := by
  apply le_of_sq_le_sq _ (by linarith)
  rw [norm_sq3]
  have hk := fun k => sq_le_sq' (abs_le.mp (h k)).1 (abs_le.mp (h k)).2
  have := hk 0; have := hk 1; have := hk 2
  have := sq_nonneg a
  nlinarith

/-- `L` for the error bounds: at least a small constant, so that underflow is negligible. -/
noncomputable def big (fmt : DistanceAccuracy.Format) (L : ℝ) : ℝ := max L (mm fmt / 64)

lemma lim_le_cc (fmt : DistanceAccuracy.Format) {L : ℝ}
    (h : L < fourthRoot fmt.interchange.format.maxFinite / 4) : L ≤ cc fmt :=
  fmt.admissible_coordinate_ceiling h
end
end CellLists
