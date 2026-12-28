import CellLists.Rules
import DistanceAccuracy.BCLower

/-! `pos + sep` is close to the triangle, for the `sep` of the distance kernel. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace CellLists
open FP.IEEE hiding Format
open FP.IEEE.Interchange DistanceAccuracy DistanceAccuracy.IEEEAlgorithm DistanceAccuracy.Geometry
open DistanceAccuracy.IEEEBridge DistanceAccuracy.OperationBounds DistanceAccuracy.CandidateLower
open DistanceAccuracy.LowerBound DistanceAccuracy.FmaSwapEvaluation

variable {I : Interchange} [I.Valid]

/-- `q` is the rounded squared norm of `r`, and `X + r` is close to a point of `S`. -/
def Lands (S : Set E3) (X : E3) (L : ℝ) (c : Candidate I) : Prop :=
  c.q = dot3 I c.r c.r ∧ ∃ s : Fin 3 → ℝ, (∀ k, Val I (c.r k) (s k : EReal)) ∧
    ∃ b ∈ S, ∀ k, |s k - (b k - X k)| ≤ 26 * I.format.unitRoundoff * L

lemma choose_lands {S : Set E3} {X : E3} {L : ℝ} {a b : Candidate I} (ha : Lands S X L a)
    (hb : Lands S X L b) : Lands S X L (choose I a b) := by
  unfold choose; split <;> assumption

theorem pointTriangle_lands {S T : Set E3} {L : ℝ} (B : Budget I L) (hT : Convex ℝ T)
    {x : Vec3 I} {y : Triangle I} (hx : Vertex I S L x) (hy : ∀ k, Vertex I T L (y k)) :
    Lands T (ratVec hx.values) L (IEEEAlgorithm.pointTriangle I x y) := by
  have hu := I.format.unitRoundoff_pos.le
  have huL : 0 ≤ I.format.unitRoundoff * L := mul_nonneg hu B.nonneg
  have mem : ∀ {A C : E3} {t : ℝ}, A ∈ T → C ∈ T → 0 ≤ t → t ≤ 1 → (1 - t) • A + t • C ∈ T :=
    fun ha hc h0 h1 => hT ha hc (by linarith) h0 (by ring)
  have hac : ∀ raw : I.Word, Lands T (ratVec hx.values) L (make I (fma3 I (clamp01nan I raw)
      (vsub I (y 2) (y 0)) (vsub I (y 0) x)) (emptyWeights I) (weights I (zero I) (clamp01nan I raw))) := by
    intro raw
    obtain ⟨U, hu', hu0, hu1⟩ := clamp01nan_bounded I B.one raw
    choose rv hrv herr using fun k => BCLower.edge_trace I ((hy 0).decode k) ((hy 2).decode k) (hx.decode k)
      hu' B.nonneg ((hy 0).bound k) ((hy 2).bound k) (hx.bound k) hu0 hu1 B.rho B.eta B.linear
    refine ⟨rfl, fun k => rv k, fun k => val_of_value (hrv k), _,
      mem (hy 0).member (hy 2).member (t := (U : ℝ)) (by exact_mod_cast hu0) (by exact_mod_cast hu1), fun k => ?_⟩
    refine (herr k).trans ?_
    linarith
  have hbc : ∀ raw : I.Word, ∀ w, Lands T (ratVec hx.values) L (make I (fma3 I (clamp01nan I raw)
      (vsub I (vsub I (y 2) (y 0)) (vsub I (y 1) (y 0))) (vadd I (vsub I (y 0) x) (vsub I (y 1) (y 0))))
      (emptyWeights I) w) := by
    intro raw w
    obtain ⟨U, hu', hu0, hu1⟩ := clamp01nan_bounded I B.one raw
    choose rv hrv herr using fun k => BCLower.bc_trace I ((hy 0).decode k) ((hy 1).decode k)
      ((hy 2).decode k) (hx.decode k) hu' B.nonneg ((hy 0).bound k) ((hy 1).bound k) ((hy 2).bound k)
      (hx.bound k) hu0 hu1 B.rho B.eta B.linear
    refine ⟨rfl, fun k => rv k, fun k => val_of_value (hrv k), _,
      mem (hy 1).member (hy 2).member (t := (U : ℝ)) (by exact_mod_cast hu0) (by exact_mod_cast hu1), fun k => ?_⟩
    refine (herr k).trans ?_
    linarith
  have hface : ∀ n : Vec3 I, Lands T (ratVec hx.values) L (IEEEAlgorithm.face I (vsub I (y 0) x)
      (vsub I (y 1) (y 0)) (vsub I (y 2) (y 0)) n) := by
    intro n
    have hlim1 : (1 : ℝ) < I.format.overflowThreshold := by
      have := B.quadratic; nlinarith [mul_self_nonneg L]
    obtain ⟨U, V, hu', hv', hu0, hu1, hv0, hv1, huv⟩ := capped_clamps_bounded I
      (fma I (neg I (clamp01nan I (div I (neg I (dot3 I n (cross3 I (vsub I (y 1) (y 0)) (vsub I (y 0) x)))) (dot3 I n n))))
        (mul I (dot3 I (vsub I (y 1) (y 0)) (vsub I (y 2) (y 0)))
          (div I (one I) (dot3 I (vsub I (y 1) (y 0)) (vsub I (y 1) (y 0)))))
        (mul I (neg I (dot3 I (vsub I (y 1) (y 0)) (vsub I (y 0) x)))
          (div I (one I) (dot3 I (vsub I (y 1) (y 0)) (vsub I (y 1) (y 0))))))
      (div I (neg I (dot3 I n (cross3 I (vsub I (y 1) (y 0)) (vsub I (y 0) x)))) (dot3 I n n))
      B.one B.representable hlim1
    choose rv hrv herr using fun k => ReconstructionIEEE.face_trace I ((hy 0).decode k) ((hy 1).decode k)
      ((hy 2).decode k) (hx.decode k) hu' hv' B.nonneg ((hy 0).bound k) ((hy 1).bound k) ((hy 2).bound k)
      (hx.bound k) hu0 hu1 hv0 hv1 B.rho B.eta B.linear
    have hu0r : (0 : ℝ) ≤ (U : ℝ) := by exact_mod_cast hu0
    have hu1r : (U : ℝ) ≤ 1 := by exact_mod_cast hu1
    have hv0r : (0 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hv0
    have htau : 0 ≤ 3 / 2 * I.format.unitRoundoff := by linarith
    have hsum : (U : ℝ) + V ≤ 1 + 3 / 2 * I.format.unitRoundoff := by linarith [B.etaRho]
    obtain ⟨hm0, hm1, hd0, hd1⟩ := repaired_weights htau hu0r hu1r hv0r hsum
    refine ⟨rfl, fun k => rv k, fun k => val_of_value (hrv k),
      bary (ratVec (hy 0).values) (ratVec (hy 1).values) (ratVec (hy 2).values) U (min (V : ℝ) (1 - U)),
      bary_mem hT (hy 0).member (hy 1).member (hy 2).member hu0r hm0 hm1, fun k => ?_⟩
    have h1 := herr k
    have h2 : |((V : ℝ) - min (V : ℝ) (1 - U)) * (((hy 2).values k : ℝ) - (hy 0).values k)| ≤
        3 / 2 * I.format.unitRoundoff * (2 * L) := by
      rw [abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul hd1 (Reconstruction.difference_abs ((hy 2).bound k) ((hy 0).bound k))
        (abs_nonneg _) htau
    have e : bary (ratVec (hy 0).values) (ratVec (hy 1).values) (ratVec (hy 2).values) (U : ℝ)
        (min (V : ℝ) (1 - U)) k = ((hy 0).values k : ℝ) + U * (((hy 1).values k : ℝ) - (hy 0).values k) +
          min (V : ℝ) (1 - U) * (((hy 2).values k : ℝ) - (hy 0).values k) := by
      simp [bary, ratVec]
    rw [e]
    show |(rv k : ℝ) - (_ - (hx.values k : ℝ))| ≤ _
    have a1 := abs_le.mp h1; have a2 := abs_le.mp h2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold IEEEAlgorithm.pointTriangle
  exact choose_lands (choose_lands (hac _) (hbc _ _)) (hface _)
end CellLists
