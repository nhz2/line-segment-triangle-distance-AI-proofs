import CellLists.SegFace

/-! The traversal: exactly one entry owns each distance along the line, and the
line is in the cell of that entry. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry

variable {fmt : DistanceAccuracy.Format} {Ty : Type}

/-- The line, in units of half of the grid spacing. -/
structure LineOK (r : Ray fmt.interchange) (q s a : Fin 3 → ℝ) (T N : ℝ) : Prop where
  axis : ∀ k, AxisOK r k (q k) (s k) T N
  start : ∀ k, |q k - a k| ≤ uu fmt * N + et fmt / 2
  len : Val fmt.interchange r.len (T : EReal)

/-- The position on the line. -/
def linePos (r : Ray fmt.interchange) (s a : Fin 3 → ℝ) (t : ℝ) (k : Fin 3) : ℝ :=
  if r.back k then a k - t * s k else a k + t * s k

noncomputable def slack (fmt : DistanceAccuracy.Format) (N : ℝ) : ℝ := 12 * uu fmt * N + rt fmt

/-- The line hasn't passed the face ahead. -/
def Ahead (r : Ray fmt.interchange) (k : Fin 3) (X : ℤ) (z ε : ℝ) : Prop :=
  if r.back k then X = 0 ∨ (face (r.sz k) X : ℝ) ≤ z + ε
  else X = r.sz k - 1 ∨ z - ε ≤ (face (r.sz k) X : ℝ) + 2
/-- The line has passed the face behind. -/
def Behind (r : Ray fmt.interchange) (k : Fin 3) (X : ℤ) (z ε : ℝ) : Prop :=
  if r.back k then X = r.sz k - 1 ∨ z - ε ≤ (face (r.sz k) X : ℝ) + 2
  else X = 0 ∨ (face (r.sz k) X : ℝ) ≤ z + ε

lemma near_of {r : Ray fmt.interchange} {k : Fin 3} {X : ℤ} {z ε : ℝ} (h1 : Ahead r k X z ε)
    (h2 : Behind r k X z ε) : (X = 0 ∨ (face (r.sz k) X : ℝ) ≤ z + ε) ∧
      (X = r.sz k - 1 ∨ z - ε ≤ (face (r.sz k) X : ℝ) + 2) := by
  unfold Ahead at h1; unfold Behind at h2
  split_ifs at h1 h2
  · exact ⟨h1, h2⟩
  · exact ⟨h2, h1⟩

/-- The start is on the near side of the next face. -/
def Side (r : Ray fmt.interchange) (k : Fin 3) (X : ℤ) (q : ℝ) : Prop :=
  if r.back k then (r.next k X : ℝ) ≤ q else q ≤ (r.next k X : ℝ)

lemma next_eq (r : Ray fmt.interchange) (k : Fin 3) (X : ℤ) :
    (r.next k X : ℝ) = if r.back k then (face (r.sz k) X : ℝ) else (face (r.sz k) X : ℝ) + 2 := by
  unfold Ray.next face; split_ifs <;> push_cast <;> ring

lemma next_step (r : Ray fmt.interchange) (k : Fin 3) (X : ℤ) :
    (r.next k (X + r.step k) : ℝ) = (r.next k X : ℝ) + if r.back k then -2 else 2 := by
  unfold Ray.next Ray.step; split_ifs <;> push_cast <;> ring

section
variable {r : Ray fmt.interchange} {q s a : Fin 3 → ℝ} {T N : ℝ}

lemma ahead_of (h : LineOK r q s a T N) {k : Fin 3} {X : ℤ} (hside : Side r k X (q k)) {t : ℝ}
    (ht : t * s k ≤ |(r.next k X : ℝ) - q k| + 9 * (uu fmt * N) + rt fmt / 20) :
    Ahead r k X (linePos r s a t k) (slack fmt N) := by
  have h1 := abs_le.mp (h.start k)
  have hu : 0 ≤ uu fmt * N := mul_nonneg (uu_pos fmt).le (h.axis k).N0
  have hr := rt_pos fmt; have hη := (rt_small fmt).2
  unfold Side at hside; rw [next_eq] at hside ht
  unfold Ahead linePos slack
  split_ifs at hside ht ⊢
  · right; rw [abs_of_nonpos (by linarith only [hside])] at ht
    linarith only [ht, h1.1, h1.2, hu, hr, hη]
  · right; rw [abs_of_nonneg (by linarith only [hside])] at ht
    linarith only [ht, h1.1, h1.2, hu, hr, hη]

lemma behind_of (h : LineOK r q s a T N) {k : Fin 3} {X : ℤ} (hside : Side r k X (q k)) {t : ℝ}
    (ht : |(r.next k X : ℝ) - q k| ≤ t * s k + 9 * (uu fmt * N) + rt fmt / 20) :
    Behind r k (X + r.step k) (linePos r s a t k) (slack fmt N) := by
  have h1 := abs_le.mp (h.start k)
  have hu : 0 ≤ uu fmt * N := mul_nonneg (uu_pos fmt).le (h.axis k).N0
  have hr := rt_pos fmt; have hη := (rt_small fmt).2
  unfold Side at hside; rw [next_eq] at hside ht
  unfold Behind linePos slack Ray.step
  split_ifs at hside ht ⊢
  · right; rw [abs_of_nonpos (by linarith only [hside])] at ht
    have e : (face (r.sz k) (X + -1) : ℝ) = (face (r.sz k) X : ℝ) - 2 := by unfold face; push_cast; ring
    rw [e]; linarith only [ht, h1.1, h1.2, hu, hr, hη]
  · right; rw [abs_of_nonneg (by linarith only [hside])] at ht
    have e : (face (r.sz k) (X + 1) : ℝ) = (face (r.sz k) X : ℝ) + 2 := by unfold face; push_cast; ring
    rw [e]; linarith only [ht, h1.1, h1.2, hu, hr, hη]

lemma side_step {k : Fin 3} {X : ℤ} (h : Side r k X (q k)) :
    Side r k (X + r.step k) (q k) ∧
      |(r.next k X : ℝ) - q k| ≤ |(r.next k (X + r.step k) : ℝ) - q k| := by
  unfold Side at h ⊢
  rw [next_step]
  split_ifs at h ⊢
  · refine ⟨by linarith only [h], ?_⟩
    rw [abs_of_nonpos (by linarith only [h]), abs_of_nonpos (by linarith only [h])]; linarith only []
  · refine ⟨by linarith only [h], ?_⟩
    rw [abs_of_nonneg (by linarith only [h]), abs_of_nonneg (by linarith only [h])]; linarith only []

/-- The invariant of the loop. -/
structure Walk (r : Ray fmt.interchange) (q s a : Fin 3 → ℝ) (T N : ℝ) (X : Z3)
    (tMax : Vec3 fmt.interchange) (τ : ℝ) (m : Fin 3 → EReal) : Prop where
  box : InBox r.sz X
  wall : WallInf r X tMax
  τ0 : 0 ≤ τ
  τT : τ ≤ T
  val : ∀ k, Val fmt.interchange (tMax k) (m k)
  le : ∀ k, (τ : EReal) ≤ m k
  ahead : ∀ k, r.wall k (X k) = false → Side r k (X k) (q k) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ T → (t : EReal) ≤ m k →
      t * s k ≤ |(r.next k (X k) : ℝ) - q k| + 9 * (uu fmt * N) + rt fmt / 20) ∧
    ∀ m' : ℝ, m k = m' → Val fmt.interchange (r.cross fmt.interchange k (X k)) (m' : EReal)
  behind : ∀ k (t : ℝ), τ ≤ t → t ≤ T → Behind r k (X k) (linePos r s a t k) (slack fmt N)

lemma Walk.near (h : LineOK r q s a T N) {X : Z3} {tMax : Vec3 fmt.interchange} {τ : ℝ} {m : Fin 3 → EReal}
    (w : Walk r q s a T N X tMax τ m) {t : ℝ} (h1 : τ ≤ t) (h2 : t ≤ T) (h3 : ∀ k, (t : EReal) ≤ m k)
    (k : Fin 3) : (X k = 0 ∨ (face (r.sz k) (X k) : ℝ) ≤ linePos r s a t k + slack fmt N) ∧
      (X k = r.sz k - 1 ∨ linePos r s a t k - slack fmt N ≤ (face (r.sz k) (X k) : ℝ) + 2) := by
  apply near_of _ (w.behind k t h1 h2)
  cases hw : r.wall k (X k) with
  | true =>
    unfold Ray.wall at hw; unfold Ahead
    split_ifs at hw ⊢ <;> left <;> simpa using hw
  | false =>
    obtain ⟨a1, a2, -⟩ := w.ahead k hw
    exact ahead_of h a1 (a2 t (w.τ0.trans h1) h2 (h3 k))

/-- One step of the loop. -/
lemma Walk.step (h : LineOK r q s a T N) {X : Z3} {tMax : Vec3 fmt.interchange} {τ : ℝ} {m : Fin 3 → EReal}
    (w : Walk r q s a T N X tMax τ m)
    (hl : lt fmt.interchange (exitOf tMax r.len) r.len = true) :
    ∃ (τ' : ℝ) (m' : Fin 3 → EReal), Val fmt.interchange (exitOf tMax r.len) (τ' : EReal) ∧ τ ≤ τ' ∧ τ' < T ∧
      (∀ k, (τ' : EReal) ≤ m k) ∧ Walk r q s a T N (stepX r X tMax) (stepM r X tMax) τ' m' := by
  have hnw := w.wall.not_wall hl
  obtain ⟨m1, l, hm1, hl1, hex, hlt, hmin⟩ := exit_axis hl
  obtain rfl : m1 = m := funext fun k => (hm1 k).unique (w.val k)
  obtain rfl := hl1.unique h.len
  have hbox := stepX_box w.box hnw
  have hmon := stepX_axis r X tMax
  generalize hax : axisOf tMax = b at *
  have hne : ∀ k, k ≠ b → stepX r X tMax k = X k ∧ stepM r X tMax k = tMax k := fun k hk =>
    ⟨stepX_ne r X tMax (hax ▸ hk), stepM_ne r X tMax (hax ▸ hk)⟩
  have hMb := stepM_axis r X tMax
  rw [hax] at hMb
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ℝ, m1 b = τ' := by
    have h1 : m1 b ≠ ⊤ := fun hc => by rw [hc] at hlt; exact absurd hlt not_top_lt
    have h2 : m1 b ≠ ⊥ := fun hc => by have := w.le b; rw [hc] at this; exact absurd (le_bot_iff.mp this) (EReal.coe_ne_bot _)
    lift m1 b to ℝ using ⟨h1, h2⟩ with y hy
    exact ⟨y, rfl⟩
  have hττ : τ ≤ τ' := by have := w.le b; rw [hτ'] at this; exact_mod_cast this
  have hτT : τ' < T := by rw [hτ'] at hlt; exact_mod_cast hlt
  obtain ⟨hs1, -, hs3⟩ := w.ahead b hnw
  have hcr := hs3 τ' hτ'
  obtain ⟨hs1', hdist⟩ := side_step hs1
  -- the new value of `tMax`
  have hnew : ∃ v, Val fmt.interchange (stepM r X tMax b) v ∧ (τ' : EReal) ≤ v ∧
      (r.wall b (stepX r X tMax b) = false → Val fmt.interchange (r.cross fmt.interchange b (stepX r X tMax b)) v) := by
    rw [hMb]
    cases hw : r.wall b (stepX r X tMax b) with
    | true => exact ⟨⊤, by rw [if_pos rfl]; exact inf_val, le_top, by simp⟩
    | false =>
      rw [if_neg (by simp)]
      obtain ⟨v, hv, hv'⟩ := cross_mono (h.axis b) (w.box b) (hbox b) (by rw [hmon]; exact hdist) hcr
      exact ⟨v, hv, hv', fun _ => hv⟩
  obtain ⟨v, hv, hτv, hvc⟩ := hnew
  refine ⟨τ', Function.update m1 b v, by rw [← hτ']; exact hex, hττ, hτT, fun k => by rw [← hτ']; exact hmin k,
    ⟨hbox, w.wall.step, w.τ0.trans hττ, hτT.le, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    by_cases hk : k = b
    · subst hk; rw [Function.update_self]; exact hv
    · rw [Function.update_of_ne hk, (hne k hk).2]; exact w.val k
  · intro k
    by_cases hk : k = b
    · subst hk; rw [Function.update_self]; exact hτv
    · rw [Function.update_of_ne hk, ← hτ']; exact hmin k
  · intro k hw
    by_cases hk : k = b
    · subst hk
      rw [Function.update_self]
      refine ⟨by rw [hmon]; exact hs1', ?_, ?_⟩
      · intro t h0 h1 h2
        exact before_cross (h.axis k) (hbox k) h0 h1 (Or.inr ⟨v, hvc hw, h2⟩)
      · intro m' hm'; rw [← hm']; exact hvc hw
    · rw [Function.update_of_ne hk, (hne k hk).1]
      rw [(hne k hk).1] at hw
      exact w.ahead k hw
  · intro k t h0 h1
    by_cases hk : k = b
    · subst hk
      rw [hmon]
      exact behind_of h hs1 (after_cross (h.axis k) (w.box k) h1 hcr h0)
    · rw [(hne k hk).1]; exact w.behind k t (hττ.trans h0) h1

/-- The start of the loop. -/
lemma Walk.start (h : LineOK r q s a T N) :
    ∃ m, Walk r q s a T N (fun k => cellOf (r.sz k) (clampR fmt (r.sz k) (q k)))
      (r.tMax fmt.interchange fun k => cellOf (r.sz k) (clampR fmt (r.sz k) (q k))) 0 m := by
  set X : Z3 := fun k => cellOf (r.sz k) (clampR fmt (r.sz k) (q k)) with hX
  have hcell := fun k => near_cell (fmt := fmt) (h.axis k).size.1 (h.axis k).size.2
    (y := q k) (w := q k) (ε := 0) (by simp)
  have hbox : InBox r.sz X := fun k => (hcell k).1
  have hside : ∀ k, r.wall k (X k) = false → Side r k (X k) (q k) := by
    intro k hw
    have h1 := (hcell k).2
    unfold Side; rw [next_eq]; unfold Ray.wall at hw
    split_ifs at hw ⊢ with hb
    · rcases h1.1 with h2 | h2
      · rw [hX] at hw; simp [h2] at hw
      · simpa using h2
    · rcases h1.2 with h2 | h2
      · rw [hX] at hw; simp [h2] at hw
      · simpa using h2
  have hm : ∀ k, ∃ v, Val fmt.interchange (r.tMax fmt.interchange X k) v ∧ (0 : EReal) ≤ v ∧
      (r.wall k (X k) = false → (∀ t : ℝ, 0 ≤ t → t ≤ T → (t : EReal) ≤ v →
        t * s k ≤ |(r.next k (X k) : ℝ) - q k| + 9 * (uu fmt * N) + rt fmt / 20) ∧
        ∀ m' : ℝ, v = m' → Val fmt.interchange (r.cross fmt.interchange k (X k)) (m' : EReal)) := by
    intro k
    unfold Ray.tMax
    cases hw : r.wall k (X k) with
    | true => exact ⟨⊤, by simpa using inf_val, le_top, by simp⟩
    | false =>
      rcases nan_or_val (r.cross fmt.interchange k (X k)) with hn | ⟨v, hv⟩
      · refine ⟨⊤, by simpa [hn] using inf_val, le_top, fun _ => ⟨fun t h0 h1 _ =>
          before_cross (h.axis k) (hbox k) h0 h1 (Or.inl hn), fun m' hm' => absurd hm'.symm (EReal.coe_ne_top _)⟩⟩
      · refine ⟨v, by simpa [hv.not_nan] using hv, cross_nonneg (h.axis k) (hbox k) hv, fun _ =>
          ⟨fun t h0 h1 h2 => before_cross (h.axis k) (hbox k) h0 h1 (Or.inr ⟨v, hv, h2⟩), fun m' hm' => hm' ▸ hv⟩⟩
  choose m hm1 hm2 hm3 using hm
  refine ⟨m, hbox, wallInf_start r X, le_rfl, (h.axis 0).T0, hm1, fun k => by simpa using hm2 k,
    fun k hw => ⟨hside k hw, hm3 k hw⟩, ?_⟩
  intro k t h0 _
  have h1 := (hcell k).2
  have h2 := abs_le.mp (h.start k)
  have h3 : 0 ≤ t * s k := mul_nonneg h0 (h.axis k).s0
  have hu : 0 ≤ uu fmt * N := mul_nonneg (uu_pos fmt).le (h.axis k).N0
  have hr := rt_pos fmt; have hη := (rt_small fmt).2
  unfold Behind linePos slack
  split_ifs
  · exact h1.2.imp id fun h4 => by linarith only [h4, h2.1, h2.2, h3, hu, hr, hη]
  · exact h1.1.imp id fun h4 => by linarith only [h4, h2.1, h2.2, h3, hu, hr, hη]
end

/-! ### Ownership -/

lemma signbit_abs (I : Interchange) [I.Valid] (w : I.Word) : signbit I (abs I w) = false := by
  rw [signbit, negative_eq, abs_datum, Datum.fields_withSign]; rfl
lemma signbit_neg_abs (I : Interchange) [I.Valid] (w : I.Word) : signbit I (neg I (abs I w)) = true := by
  have h : I.negative (abs I w) = false := signbit_abs I w
  rw [signbit, negative_eq, neg_datum, Datum.fields_withSign, h]; rfl

/-- The interval of an entry. -/
structure Holds2 (e : SegEntry fmt.interchange Ty) (lo hi : ℝ) (last : Bool) : Prop where
  lov : Val fmt.interchange e.tmin (lo : EReal)
  hiv : Val fmt.interchange e.tmax (hi : EReal)
  hi0 : 0 ≤ hi
  lastv : e.isEnd = last

/-- The entry accepts the distance `min ρ hi` along the line. -/
def Accepts (e : SegEntry fmt.interchange Ty) (ρ : ℝ) (lo hi : ℝ) (last : Bool) : Prop :=
  Holds2 e lo hi last ∧ lo ≤ min ρ hi ∧ (min ρ hi < hi ∨ last = true)
def Rejects (e : SegEntry fmt.interchange Ty) (ρ : ℝ) : Prop :=
  ∃ lo hi last, Holds2 e lo hi last ∧ ¬ (lo ≤ min ρ hi ∧ (min ρ hi < hi ∨ last = true))

lemma holds2_mk (id : Ty) (last : Bool) (p0 d : Vec3 fmt.interchange) {tmin tmax : fmt.interchange.Word}
    {lo hi : ℝ} (h1 : Val fmt.interchange tmin (lo : EReal)) (h2 : Val fmt.interchange tmax (hi : EReal))
    (h0 : 0 ≤ hi) : Holds2 (SegEntry.mk' fmt.interchange id last p0 d tmin tmax) lo hi last := by
  have ha := abs_val h2
  rw [abs_of_nonneg h0] at ha
  refine ⟨h1, ?_, h0, ?_⟩
  · unfold SegEntry.tmax SegEntry.mk'
    cases last
    · have := abs_val ha; rwa [abs_of_nonneg h0] at this
    · have := abs_val (neg_val ha); rwa [abs_neg, abs_of_nonneg h0] at this
  · unfold SegEntry.isEnd SegEntry.mk'
    cases last
    · exact signbit_abs _ _
    · exact signbit_neg_abs _ _

/-- What the entry that owns `ρ` looks like. -/
def Owns (r : Ray fmt.interchange) (s a : Fin 3 → ℝ) (T N : ℝ) (id : Ty) (p0 : Vec3 fmt.interchange) (ρ : ℝ)
    (x : Z3 × SegEntry fmt.interchange Ty) : Prop :=
  x.2.id = id ∧ x.2.p0 = p0 ∧ x.2.dHat = r.dHat ∧ (∃ lo hi last, Accepts x.2 ρ lo hi last ∧ min ρ hi = min ρ T) ∧
    ∀ k, (x.1 k = 0 ∨ (face (r.sz k) (x.1 k) : ℝ) ≤ linePos r s a (min ρ T) k + slack fmt N) ∧
      (x.1 k = r.sz k - 1 ∨ linePos r s a (min ρ T) k - slack fmt N ≤ (face (r.sz k) (x.1 k) : ℝ) + 2)

theorem walk_owner {r : Ray fmt.interchange} {q s a : Fin 3 → ℝ} {T N : ℝ} (h : LineOK r q s a T N)
    (id : Ty) (p0 : Vec3 fmt.interchange) (ρ : ℝ) : ∀ (fuel : ℕ) (X : Z3) (tMax : Vec3 fmt.interchange)
    (tPrev : fmt.interchange.Word) (τ : ℝ) (m : Fin 3 → EReal), Walk r q s a T N X tMax τ m →
    Val fmt.interchange tPrev (τ : EReal) → toWall r X 0 + toWall r X 1 + toWall r X 2 < fuel →
    (ρ < τ → ∀ x ∈ ddaCells r id p0 fuel X tMax tPrev, Rejects x.2 ρ) ∧
    (τ ≤ ρ → ∃ pre x post, ddaCells r id p0 fuel X tMax tPrev = pre ++ x :: post ∧
      (∀ y ∈ pre, Rejects y.2 ρ) ∧ (∀ y ∈ post, Rejects y.2 ρ) ∧ Owns r s a T N id p0 ρ x) := by
  intro fuel
  induction fuel with
  | zero =>
    intro X tMax _ _ _ w _ hf
    have := toWall_nonneg w.box 0; have := toWall_nonneg w.box 1; have := toWall_nonneg w.box 2
    simp only [Nat.cast_zero] at hf; omega
  | succ fuel ih =>
    intro X tMax tPrev τ m w hp hf
    unfold ddaCells
    cases hl : lt fmt.interchange (exitOf tMax r.len) r.len with
    | false =>
      -- the last cell
      have hv := jmin_val (jmin_val (jmin_val (w.val 0) (w.val 1)) (w.val 2)) h.len
      have hge : ¬ (min (min (min (m 0) (m 1)) (m 2)) (T : EReal) < T) := by
        intro hc
        have := (lt_val hv h.len).mpr hc
        unfold exitOf at hl; rw [this] at hl; exact absurd hl (by simp)
      have hT : (T : EReal) ≤ min (min (m 0) (m 1)) (m 2) := by
        by_contra hc; push Not at hc
        exact hge (lt_of_le_of_lt (min_le_left _ _) hc)
      have hTk : ∀ k, (T : EReal) ≤ m k := by
        intro k; fin_cases k
        · exact hT.trans ((min_le_left _ _).trans (min_le_left _ _))
        · exact hT.trans ((min_le_left _ _).trans (min_le_right _ _))
        · exact hT.trans (min_le_right _ _)
      rw [min_eq_right hT] at hv
      have hT0 := (h.axis 0).T0
      have h2 := holds2_mk id true p0 r.dHat hp hv hT0
      simp only [Bool.not_false, if_true, List.mem_singleton]
      constructor
      · rintro hρ x rfl
        refine ⟨τ, T, true, h2, fun hc => ?_⟩
        exact absurd (hc.1.trans (min_le_left _ _)) (not_le.mpr hρ)
      · intro hρ
        refine ⟨[], _, [], rfl, by simp, by simp, rfl, rfl, rfl, ⟨τ, T, true, ⟨h2, le_min hρ w.τT, Or.inr rfl⟩, rfl⟩, ?_⟩
        exact w.near h (le_min hρ w.τT) (min_le_right _ _)
          (fun k => (EReal.coe_le_coe_iff.mpr (min_le_right _ _)).trans (hTk k))
    | true =>
      obtain ⟨τ', m', hv, hττ, hτT, hmin, w'⟩ := w.step h hl
      have hnw := w.wall.not_wall hl
      obtain ⟨ih1, ih2⟩ := ih (stepX r X tMax) (stepM r X tMax) (exitOf tMax r.len) τ' m' w' hv
        (by rw [toWall_step]; push_cast at hf; omega)
      have h2 := holds2_mk id false p0 r.dHat hp hv (w.τ0.trans hττ)
      simp only [Bool.not_true, Bool.false_eq_true, if_false]
      constructor
      · intro hρ x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨τ, τ', false, h2, fun hc => ?_⟩
          exact absurd (hc.1.trans (min_le_left _ _)) (not_le.mpr hρ)
        · exact ih1 (hρ.trans_le hττ) x hx
      · intro hρ
        rcases lt_or_ge ρ τ' with hc | hc
        · refine ⟨[], _, _, rfl, by simp, ih1 hc, rfl, rfl, rfl,
            ⟨τ, τ', false, ⟨h2, le_min hρ hττ, Or.inl (by rw [min_eq_left hc.le]; exact hc)⟩,
              by rw [min_eq_left hc.le, min_eq_left (hc.trans hτT).le]⟩, ?_⟩
          rw [min_eq_left (hc.trans hτT).le]
          exact w.near h hρ (hc.trans hτT).le (fun k => (EReal.coe_le_coe_iff.mpr hc.le).trans (hmin k))
        · obtain ⟨pre, x, post, e, h3, h4, h5⟩ := ih2 hc
          refine ⟨_ :: pre, x, post, by rw [e]; rfl, ?_, h4, h5⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · refine ⟨τ, τ', false, h2, fun hc' => ?_⟩
            rw [min_eq_right hc] at hc'
            rcases hc'.2 with h6 | h6
            · exact absurd h6 (lt_irrefl _)
            · exact absurd h6 (by simp)
          · exact h3 y hy
end CellLists
