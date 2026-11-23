import KerRealScaledPotential997
import KerRealLocalSystem974

/-!
# J10 seam (a) unit SA7c (1194): Whitney-ball gradient bound `CG / c 2` from `ScalarData`

Port of accepted Written 1172 PROOF §4 (i) at the literal gradient carrier of the 1186 contract unit
`KerRealSeamAPort1186.SA7c_stmt` (src/KerRealSeamAPortContract1186.lean:157-161). This module does NOT
import the contract; the statement match is in the separate check unit `KerRealSeamAGradientHeight1194Check`.

Route: accepted 919 `scalar_height_gradient908` (the bound for `gradSq908 (scalarOnSlice d)`), rewritten
through accepted 985 `gradient_insertTime985` and accepted 997 `u985_eq_scalarOnSlice997` (rfl); the
974 and 915 `ball908` spellings are identified definitionally. No new analytic premise.
-/

set_option autoImplicit false

namespace KerRealSeamAGradientHeight1194

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation

/-- The two `ball908` spellings (974, the contract's; 915, the one in 919's statement) agree. -/
theorem ball908_spellings1194 (c : KerRealLocalSystem974.SpatialPoint) (R : ℝ) :
    KerRealLocalSystem974.ball908 c R = KerRealP7InteriorGradient915.ball908 c R := by
  rfl

/-- Bridge anchor: the literal squared gradient of `U d` at time `0` is `gradSq908` of the slice scalar
(985 `gradient_insertTime985`, 997 `u985_eq_scalarOnSlice997`, and the body of `gradSq908`). -/
theorem gradient_sumSq_eq_gradSq1194 (d : Data) (z : SpatialPoint) :
    (∑ j : Fin 3, (KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)) ^ 2) =
      KerRealP7InteriorGradient915.gradSq908 (KerRealScalarLocalLaplacian912.scalarOnSlice d) z := by
  simp only [KerRealOriginalPotentialSystem985.gradient_insertTime985,
    KerRealScaledPotential997.u985_eq_scalarOnSlice997]
  rfl

/-- SA7c: `ScalarData d` gives `CG > 0` with `sqrt (∑ j, (gradient (U d) j (insertTime 0 z))^2) ≤ CG / c 2`
for every `c ∈ spatialH` and every `z` in the contract's Whitney ball `ball908 c (c 2 / 4)`. -/
theorem seamA_SA7c_gradientHeight1194 :
    ∀ d : Data, KWMinimumTarget.ScalarData d →
      ∃ CG : ℝ, 0 < CG ∧ ∀ c ∈ spatialH, ∀ z ∈ KerRealLocalSystem974.ball908 c (c 2 / 4),
        Real.sqrt (∑ j : Fin 3,
          (KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z)) ^ 2) ≤
            CG / c 2 := by
  intro d hs
  obtain ⟨C, hC, hb⟩ := KerRealScalarHeightGradient919.scalar_height_gradient908 d hs
  refine ⟨C, hC, fun c hc z hz => ?_⟩
  have hz' : z ∈ KerRealP7InteriorGradient915.ball908 c (c 2 / 4) := by
    rw [← ball908_spellings1194]; exact hz
  rw [gradient_sumSq_eq_gradSq1194 d z]
  exact hb c hc z hz'

end KerRealSeamAGradientHeight1194
