import BentSmoothness
import Mathlib.Analysis.Matrix

/-! Smoothness of the actual ordered Gram--Schmidt frame on the whole
ambient boundary space. The three nonvanishing denominators are explicit;
frame smoothness is derived from the literal map and normalization formulas.
No root is excluded and no phase lift or holonomy assertion is made. -/
noncomputable section
namespace KWTargetFrameSmoothness
open KWTargetApproximation KWTargetBentSmoothness
open scoped ContDiff

local instance : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedSpace

private theorem dot_smooth {v w : BoundaryPoint → BoundaryPoint}
    (hv : ContDiff ℝ (∞ : WithTop ℕ∞) v)
    (hw : ContDiff ℝ (∞ : WithTop ℕ∞) w) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => dot (v q) (w q)) := by
  unfold dot
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).comp hv).mul ((contDiff_apply ℝ ℝ i).comp hw)

private theorem normalize_smooth {v : BoundaryPoint → BoundaryPoint}
    (hv : ContDiff ℝ (∞ : WithTop ℕ∞) v)
    (hn : ∀ q, 0 < euclideanNorm (v q)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => normalize (v q)) := by
  have hd : ∀ q, dot (v q) (v q) ≠ 0 := by
    intro q hz
    have hp := hn q
    simp [euclideanNorm, hz] at hp
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => euclideanNorm (v q)) :=
    (dot_smooth hv hv).sqrt hd
  exact (hs.inv (fun q => ne_of_gt (hn q))).smul hv

/-- The frame is genuinely smooth on all of `BoundaryPoint`, including the
root loci. Positivity of its three actual Gram--Schmidt denominators is the
only geometric premise beyond the original valid smooth profile data. -/
theorem frame_smooth (d : Data) (hd : ValidData d) (s : Amplitude)
    (hnorms : ∀ q, 0 < euclideanNorm (column d s q 0) ∧
      0 < euclideanNorm (secondRemainder d s q) ∧
      0 < euclideanNorm (thirdRemainder d s q)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s) := by
  have hp : ContDiff ℝ (∞ : WithTop ℕ∞) (psi d s) :=
    (joint_psi_smooth d hd).comp (contDiff_const.prodMk contDiff_id)
  have hc (i : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => column d s q i) := by
    unfold column
    exact (hp.fderiv_right (by simp)).clm_apply contDiff_const
  have hfirst : ContDiff ℝ (∞ : WithTop ℕ∞) (firstFrame d s) :=
    normalize_smooth (hc 0) (fun q => (hnorms q).1)
  have hr2 : ContDiff ℝ (∞ : WithTop ℕ∞) (secondRemainder d s) := by
    unfold secondRemainder
    exact (hc 1).sub ((dot_smooth hfirst (hc 1)).smul hfirst)
  have hsecond : ContDiff ℝ (∞ : WithTop ℕ∞) (secondFrame d s) :=
    normalize_smooth hr2 (fun q => (hnorms q).2.1)
  have hr3 : ContDiff ℝ (∞ : WithTop ℕ∞) (thirdRemainder d s) := by
    unfold thirdRemainder
    exact ((hc 2).sub ((dot_smooth hfirst (hc 2)).smul hfirst)).sub
      ((dot_smooth hsecond (hc 2)).smul hsecond)
  have hthird : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun q => normalize (thirdRemainder d s q)) :=
    normalize_smooth hr3 (fun q => (hnorms q).2.2)
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases j
  · exact (contDiff_apply ℝ ℝ i).comp hfirst
  · exact (contDiff_apply ℝ ℝ i).comp hsecond
  · exact (contDiff_apply ℝ ℝ i).comp hthird

end KWTargetFrameSmoothness
