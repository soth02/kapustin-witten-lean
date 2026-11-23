import AnalyticShapes713
import ZeroVerticalScalar779
import Mathlib.Analysis.Calculus.ContDiff.WithLp

-- KerReal step-5 row A3.ZeroVerticalConstant (census kerreal-census-773-86f8b8, PRINTS.txt:57-66).
-- Target: the closed Prop below with NO binders; its pp.fullNames print must equal the census literal of KWSequential713.ZeroVerticalConstant.
namespace KerRealStep5RowA3ZeroVerticalConstant779

open KWA3StaticSlices KWA3SliceCore
open scoped ContDiff
set_option autoImplicit false

theorem zeroVerticalConstant : KWSequential713.ZeroVerticalConstant := by
  intro n f hf hd ht z hz
  ext k
  have hfk : ContDiffOn ℝ ∞ (fun w => f w k) spatialH :=
    (contDiffOn_piLp (p := (2 : ENNReal))).mp hf k
  exact ZeroVerticalScalar779.scalar_zero (fun w => f w k) hfk
    (fun w hw => hd w hw k) (ht k) z hz

end KerRealStep5RowA3ZeroVerticalConstant779
