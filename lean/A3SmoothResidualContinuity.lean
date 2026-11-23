import A3LocalSmoothTests
import AlignedAugmentedSource
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Smooth fields have smooth actual eight-row residuals. Consequently an
almost-everywhere vanishing actual residual vanishes at every interior point.
This proves no existence or regularity of a smooth representative. -/
set_option maxHeartbeats 2000000
noncomputable section
namespace KWA3SmoothResidualContinuity
open KWTargetPerturbation KWTargetEnergy KWTargetSource KWAlignedAugmentedSource
open KWA3LocalSmoothTests KWA3JetWeakTesting MeasureTheory Set
open scoped ContDiff

theorem source_smooth (u : Correction) (hu : SmoothCorrection u) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (source u) halfSpace := by
  have hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) u.1 halfSpace := hu.fst
  have hP : ContDiffOn ℝ (∞ : WithTop ℕ∞) u.2 halfSpace := hu.snd
  have hAk (i : Fin 4) (k : Fin 3) := ((contDiffOn_pi.mp hA) i |> contDiffOn_pi.mp) k
  have hPk (i : Fin 4) (k : Fin 3) := ((contDiffOn_pi.mp hP) i |> contDiffOn_pi.mp) k
  have hda (axis i : Fin 4) (k : Fin 3) := D_contDiffOn _ (hAk i k) axis
  have hdp (axis i : Fin 4) (k : Fin 3) := D_contDiffOn _ (hPk i k) axis
  apply contDiffOn_pi.mpr
  intro row
  apply contDiffOn_pi.mpr
  intro k
  fin_cases row <;> fin_cases k
  all_goals
    simp [source,KWStaticKWAlgebra.kwRow,KWStaticKWAlgebra.curvature,
      KWStaticKWAlgebra.exterior,KWStaticKWAlgebra.hodge,KWStaticKWAlgebra.codivergence,
      KWStaticKWAlgebra.bracket,KWStaticKWReconstruction.derivatives,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.cons_val_succ,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    simp only [Matrix.vecHead,Matrix.vecTail,KWStaticKWReconstruction.derivatives]
    repeat' first | apply ContDiffOn.add | apply ContDiffOn.sub | apply ContDiffOn.mul | apply ContDiffOn.neg | exact hAk _ _ | exact hPk _ _ | exact hda _ _ _ | exact hdp _ _ _

theorem gauge_smooth (B v : Correction) (hB : SmoothCorrection B)
    (hv : SmoothCorrection v) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (gaugeRow B v) halfSpace := by
  have hBA (i : Fin 4) (k : Fin 3) := ((contDiffOn_pi.mp hB.fst) i |> contDiffOn_pi.mp) k
  have hBP (i : Fin 4) (k : Fin 3) := ((contDiffOn_pi.mp hB.snd) i |> contDiffOn_pi.mp) k
  have hvA (i : Fin 4) (k : Fin 3) := ((contDiffOn_pi.mp hv.fst) i |> contDiffOn_pi.mp) k
  have hvP (i : Fin 4) (k : Fin 3) := ((contDiffOn_pi.mp hv.snd) i |> contDiffOn_pi.mp) k
  have hd (axis i : Fin 4) (k : Fin 3) := D_contDiffOn _ (hvA i k) axis
  apply contDiffOn_pi.mpr
  intro k
  fin_cases k
  all_goals
    simp [gaugeRow,KWOperatorConjugation.gaugeS,KWOperatorConjugation.cov,
      KWStaticKWAlgebra.bracket,KWStaticKWReconstruction.derivatives,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_succ,
      Pi.add_apply,Pi.sub_apply,Pi.neg_apply]
    repeat' first | apply ContDiffOn.add | apply ContDiffOn.sub | apply ContDiffOn.mul | apply ContDiffOn.neg | exact hBA _ _ | exact hBP _ _ | exact hvA _ _ | exact hvP _ _ | exact hd _ _ _

theorem augmented_source_smooth (B v : Correction) (hB : SmoothCorrection B)
    (hv : SmoothCorrection v) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (augmentedSource B v) halfSpace := by
  have hs := source_smooth (addCorrection B v) (hB.add hv)
  have hg := gauge_smooth B v hB hv
  apply contDiffOn_pi.mpr
  intro r
  fin_cases r
  · exact (contDiffOn_pi.mp hs) 0
  · exact (contDiffOn_pi.mp hs) 1
  · exact (contDiffOn_pi.mp hs) 2
  · exact (contDiffOn_pi.mp hs) 3
  · exact (contDiffOn_pi.mp hs) 4
  · exact (contDiffOn_pi.mp hs) 5
  · exact (contDiffOn_pi.mp hs) 6
  · exact hg

theorem augmented_source_continuous (B v : Correction) (hB : SmoothCorrection B)
    (hv : SmoothCorrection v) : ContinuousOn (augmentedSource B v) halfSpace :=
  (augmented_source_smooth B v hB hv).continuousOn

theorem augmented_source_eqOn_zero (B v : Correction) (hB : SmoothCorrection B)
    (hv : SmoothCorrection v)
    (he : augmentedSource B v =ᵐ[halfSpaceMeasure] (fun _ => 0)) :
    EqOn (augmentedSource B v) (fun _ => 0) halfSpace :=
  Measure.eqOn_of_ae_eq he (augmented_source_continuous B v hB hv) continuousOn_const
    (by rw [KWA3SmoothCoreTools.halfSpace_open.interior_eq]; exact subset_closure)

end KWA3SmoothResidualContinuity
