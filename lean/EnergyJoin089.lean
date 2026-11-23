/-
Packet 089 parent JOIN, written against the three lane statements as EXPLICIT
hypotheses while the lanes compile.  Nothing is assumed beyond those lane
conclusions and the ALREADY ACCEPTED suppliers

  * `KWFinal085.hQ085`  -- the original `Q (corePoint …) = ∫ E075 … ∂σplus`,
  * `KWFinal085.hI085`  -- `σplus`-integrability of the original `E075` density,
  * `KWFinal084.fejer_core084` -- the Fejer pair is again an actual core.

In particular NO positivity, NO domination, NO energy convergence and NO sign of
the gamma cross term is assumed anywhere in this file.
-/
import EnergyData089

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWJoin089

open MeasureTheory Measure Metric Set
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWAngularCarrier
open KWActual070 KWDeriv075 KWRot076 KWInteger084 KWEnergy085 KWFinal085
open KWValueCarrier KWAngularOperator KWSingular035 KWEnergyData089
open scoped RealInnerProductSpace ENNReal

/-! ## 0. Elementary closure properties of the frozen uniform-convergence predicate -/

theorem unif_add089 {f g : ℕ → sphere (0 : E3) 1 → ValueVec}
    {F G : sphere (0 : E3) 1 → ValueVec}
    (hf : UnifTo089 f F) (hg : UnifTo089 g G) :
    UnifTo089 (fun N w => f N w + g N w) (fun w => F w + G w) := by
  intro ε hε
  filter_upwards [hf (ε / 2) (by linarith), hg (ε / 2) (by linarith)] with N hN hN' w
  have h : (f N w + g N w) - (F w + G w) = (f N w - F w) + (g N w - G w) := by abel
  calc ‖(f N w + g N w) - (F w + G w)‖
      = ‖(f N w - F w) + (g N w - G w)‖ := by rw [h]
    _ ≤ ‖f N w - F w‖ + ‖g N w - G w‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN w) (hN' w)
    _ = ε := by ring

theorem unif_congr089 {f H : ℕ → sphere (0 : E3) 1 → ValueVec}
    {F G : sphere (0 : E3) 1 → ValueVec}
    (h : UnifTo089 f F) (hFG : ∀ w, F w = G w) (hfH : ∀ N w, f N w = H N w) :
    UnifTo089 H G := by
  intro ε hε
  filter_upwards [h ε hε] with N hN w
  rw [← hFG w, ← hfH N w]; exact hN w

theorem supBound_mono089 {g : sphere (0 : E3) 1 → ValueVec} {B B' : ℝ}
    (h : SupBound089 g B) (hBB : B ≤ B') : SupBound089 g B' :=
  fun w => le_trans (h w) hBB

theorem supBound_add089 {F G : sphere (0 : E3) 1 → ValueVec} {B C : ℝ}
    (hF : SupBound089 F B) (hG : SupBound089 G C) :
    SupBound089 (fun w => F w + G w) (B + C) :=
  fun w => le_trans (norm_add_le _ _) (add_le_add (hF w) (hG w))

/-! ## 1. The `W075` family, assembled from the tangential jet and the rest -/

/-- **Parent step 1.**  Lane A's tangential convergence AND lane B's value-driven
rest convergence give the uniform convergence of the actual `W075` family. -/
theorem W_unif089 (p : Pair084) (r : ℝ)
    (hT : UnifTo089 (fun N w => T089 (Fejer084 N p).1 r w) (T089 p.1 r))
    (hR : UnifTo089 (fun N w => Rst089 (Fejer084 N p).1 r w) (Rst089 p.1 r)) :
    UnifTo089 (fun N w => W075 (Fejer084 N p).1 r w) (W075 p.1 r) :=
  unif_congr089 (unif_add089 hT hR)
    (fun w => (W075_split089 p.1 r w).symm)
    (fun N w => (W075_split089 (Fejer084 N p).1 r w).symm)

theorem W_unif089' (p : Pair084) (r : ℝ)
    (hT : UnifTo089 (fun N w => T089 (Fejer084 N p).2 r w) (T089 p.2 r))
    (hR : UnifTo089 (fun N w => Rst089 (Fejer084 N p).2 r w) (Rst089 p.2 r)) :
    UnifTo089 (fun N w => W075 (Fejer084 N p).2 r w) (W075 p.2 r) :=
  unif_congr089 (unif_add089 hT hR)
    (fun w => (W075_split089 p.2 r w).symm)
    (fun N w => (W075_split089 (Fejer084 N p).2 r w).symm)

theorem W_bound089 (v : SliceCorrection) (r : ℝ) {B C : ℝ}
    (hT : SupBound089 (T089 v r) B) (hR : SupBound089 (Rst089 v r) C) :
    SupBound089 (W075 v r) (B + C) := by
  intro w
  rw [W075_split089 v r w]
  exact le_trans (norm_add_le _ _) (add_le_add (hT w) (hR w))

/-! ## 2. The conditional energy limit -/

/-- The exact shape of lane C's generic conclusion, as a predicate, so the join
instantiates it without re-elaborating the signed integrand. -/
def SignedLimit089 : Prop :=
  ∀ (VN WN : ℕ → sphere (0 : E3) 1 → ValueVec) (V W : sphere (0 : E3) 1 → ValueVec)
    (B : ℝ), 0 ≤ B → SupBound089 V B → SupBound089 W B →
    UnifTo089 VN V → UnifTo089 WN W →
    (∀ N : ℕ, Integrable (fun w : sphere (0 : E3) 1 =>
      ‖WN N w‖ ^ 2 + (@inner ℝ _ _ (gammaFiber (w : E3) (WN N w)) (VN N w))) σplus) →
    Integrable (fun w : sphere (0 : E3) 1 =>
      ‖W w‖ ^ 2 + (@inner ℝ _ _ (gammaFiber (w : E3) (W w)) (V w))) σplus →
    Filter.Tendsto
      (fun N : ℕ => ∫ w : sphere (0 : E3) 1,
        (‖WN N w‖ ^ 2 + (@inner ℝ _ _ (gammaFiber (w : E3) (WN N w)) (VN N w))) ∂σplus)
      Filter.atTop
      (nhds (∫ w : sphere (0 : E3) 1,
        (‖W w‖ ^ 2 + (@inner ℝ _ _ (gammaFiber (w : E3) (W w)) (V w))) ∂σplus))

/-- **Parent step 2, one component.**  Lane A + lane B + lane C give the limit of the
single-component original signed energy integral. -/
theorem component_tendsto089 (hC : SignedLimit089)
    (vN : ℕ → SliceCorrection) (v : SliceCorrection) (r : ℝ)
    (hIN : ∀ N : ℕ, Integrable (fun w : sphere (0 : E3) 1 => E075 (vN N) r w) σplus)
    (hI0 : Integrable (fun w : sphere (0 : E3) 1 => E075 v r w) σplus)
    (B : ℝ) (hB : 0 ≤ B)
    (hBV : SupBound089 (V089 v r) B) (hBW : SupBound089 (W075 v r) B)
    (hV : UnifTo089 (fun N w => V089 (vN N) r w) (V089 v r))
    (hW : UnifTo089 (fun N w => W075 (vN N) r w) (W075 v r)) :
    Filter.Tendsto (fun N : ℕ => ∫ w : sphere (0 : E3) 1, E075 (vN N) r w ∂σplus)
      Filter.atTop (nhds (∫ w : sphere (0 : E3) 1, E075 v r w ∂σplus)) := by
  have hE : ∀ (u : SliceCorrection) (w : sphere (0 : E3) 1),
      E075 u r w = ‖W075 u r w‖ ^ 2
        + (@inner ℝ _ _ (gammaFiber (w : E3) (W075 u r w)) (V089 u r w)) := by
    intro u w; rfl
  have key := hC (fun N w => V089 (vN N) r w) (fun N w => W075 (vN N) r w)
      (V089 v r) (W075 v r) B hB hBV hBW hV hW
      (by
        intro N
        refine (hIN N).congr (Filter.Eventually.of_forall (fun w => ?_))
        exact hE (vN N) w)
      (by
        refine hI0.congr (Filter.Eventually.of_forall (fun w => ?_))
        exact hE v w)
  simpa only [← hE] using key

/-- **The conditional packet-089 energy limit.**  Every premise below is exactly one
lane's frozen conclusion; `EnergyFinal089` discharges all of them. -/
theorem conditional_fejer_energy_tendsto089
    (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hC : SignedLimit089)
    (hAV : UnifTo089 (fun N w => V089 (Fejer084 N p).1 r w) (V089 p.1 r)
      ∧ UnifTo089 (fun N w => V089 (Fejer084 N p).2 r w) (V089 p.2 r))
    (hAT : UnifTo089 (fun N w => T089 (Fejer084 N p).1 r w) (T089 p.1 r)
      ∧ UnifTo089 (fun N w => T089 (Fejer084 N p).2 r w) (T089 p.2 r))
    (hAB : ∃ B : ℝ, 0 ≤ B ∧ SupBound089 (V089 p.1 r) B ∧ SupBound089 (V089 p.2 r) B
      ∧ SupBound089 (T089 p.1 r) B ∧ SupBound089 (T089 p.2 r) B)
    (hBR : UnifTo089 (fun N w => Rst089 (Fejer084 N p).1 r w) (Rst089 p.1 r)
      ∧ UnifTo089 (fun N w => Rst089 (Fejer084 N p).2 r w) (Rst089 p.2 r))
    (hBB : ∃ B : ℝ, 0 ≤ B ∧ SupBound089 (Rst089 p.1 r) B ∧ SupBound089 (Rst089 p.2 r) B) :
    Filter.Tendsto
      (fun N : ℕ => E085 (Fejer084 N p) (KWFinal084.fejer_core084 N p hp) r hr)
      Filter.atTop (nhds (E085 p hp r hr)) := by
  obtain ⟨B₁, hB₁, hV1, hV2, hT1, hT2⟩ := hAB
  obtain ⟨B₂, hB₂, hR1, hR2⟩ := hBB
  have hB : (0 : ℝ) ≤ B₁ + B₂ := by linarith
  have hB₁B : B₁ ≤ B₁ + B₂ := by linarith
  -- the two component limits
  have h1 := component_tendsto089 hC (fun N => (Fejer084 N p).1) p.1 r
      (fun N => hI085 _ (KWFinal084.fejer_core084 N p hp).1 r hr) (hI085 _ hp.1 r hr)
      (B₁ + B₂) hB (supBound_mono089 hV1 hB₁B)
      (W_bound089 p.1 r hT1 hR1)
      hAV.1 (W_unif089 p r hAT.1 hBR.1)
  have h2 := component_tendsto089 hC (fun N => (Fejer084 N p).2) p.2 r
      (fun N => hI085 _ (KWFinal084.fejer_core084 N p hp).2 r hr) (hI085 _ hp.2 r hr)
      (B₁ + B₂) hB (supBound_mono089 hV2 hB₁B)
      (W_bound089 p.2 r hT2 hR2)
      hAV.2 (W_unif089' p r hAT.2 hBR.2)
  have hsum := h1.add h2
  have hEq : ∀ (q : Pair084) (hq : PairCore084 q),
      E085 q hq r hr = (∫ w : sphere (0 : E3) 1, E075 q.1 r w ∂σplus)
        + ∫ w : sphere (0 : E3) 1, E075 q.2 r w ∂σplus := by
    intro q hq
    simp only [E085, hQ085 _ hq.1 r hr, hQ085 _ hq.2 r hr]
  simpa only [hEq _ hp, hEq _ (KWFinal084.fejer_core084 _ p hp)] using hsum

end KWJoin089
