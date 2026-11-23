import KerRealLiteralReconstruction1106
import KerRealOddFourRawSystem907
import KerRealMagneticSubharmonicJetAlgebra1151
import CoordinateLaplacian
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealSubharmonicCalculus1153
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation KerRealOddFourCurrent902 KerRealDefectVerticalConstancy1014
open scoped ContDiff ENNReal Topology

abbrev Smooth (F : SpatialPoint → ℝ) := ContDiffOn ℝ (∞ : WithTop ℕ∞) F spatialH
noncomputable def D (i : Fin 3) (F : SpatialPoint → ℝ) (z : SpatialPoint) : ℝ :=
  fderiv ℝ F z (Pi.single i 1)

theorem D_eq (F : SpatialPoint → ℝ) (hF : Smooth F) (z : SpatialPoint)
    (hz : z ∈ spatialH) (i : Fin 3) :
    D i F z = spatialCoordDeriv F z i := (scd_eq_fderiv1014 F hF z hz i).symm

theorem D_smooth (F : SpatialPoint → ℝ) (hF : Smooth F) (i : Fin 3) : Smooth (D i F) := by
  exact (hF.fderiv_of_isOpen spatialH_open (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem smooth_diff (F : SpatialPoint → ℝ) (hF : Smooth F) (z : SpatialPoint)
    (hz : z ∈ spatialH) : DifferentiableAt ℝ F z :=
  (hF.contDiffAt (spatialH_open.mem_nhds hz)).differentiableAt (by simp)

theorem D_add (F G : SpatialPoint → ℝ) (hF : Smooth F) (hG : Smooth G)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (fun p => F p + G p) z = D i F z + D i G z := by
  simp only [D, fderiv_add (smooth_diff F hF z hz) (smooth_diff G hG z hz),
    ContinuousLinearMap.add_apply]

theorem D_sub (F G : SpatialPoint → ℝ) (hF : Smooth F) (hG : Smooth G)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (fun p => F p - G p) z = D i F z - D i G z := by
  simp only [D, fderiv_sub (smooth_diff F hF z hz) (smooth_diff G hG z hz),
    ContinuousLinearMap.sub_apply]

theorem D_mul (F G : SpatialPoint → ℝ) (hF : Smooth F) (hG : Smooth G)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (fun p => F p * G p) z = D i F z * G z + F z * D i G z := by
  simp only [D, fderiv_mul (smooth_diff F hF z hz) (smooth_diff G hG z hz),
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem D_neg (F : SpatialPoint → ℝ) (i : Fin 3) (z : SpatialPoint) :
    D i (fun p => -F p) z = -D i F z := by simp only [D, fderiv_neg, ContinuousLinearMap.neg_apply]

theorem D_congr (F G : SpatialPoint → ℝ) (h : ∀ z ∈ spatialH, F z = G z)
    (i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) : D i F z = D i G z := by
  have he : F =ᶠ[𝓝 z] G := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨spatialH, spatialH_open.mem_nhds hz, h⟩
  exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (Pi.single i 1)) he.fderiv_eq

theorem D_comm (F : SpatialPoint → ℝ) (hF : Smooth F)
    (i j : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) : D i (D j F) z = D j (D i F) z := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ F) z :=
    ((hF.fderiv_of_isOpen spatialH_open (m := ∞) (by simp)).contDiffAt
      (spatialH_open.mem_nhds hz)).differentiableAt (by simp)
  have hs := (hF.contDiffAt (spatialH_open.mem_nhds hz)).isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)
  unfold D
  rw [fderiv_clm_apply hfd (differentiableAt_const (Pi.single j 1)),
    fderiv_clm_apply hfd (differentiableAt_const (Pi.single i 1))]
  simpa only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] using hs (Pi.single i 1) (Pi.single j 1)

theorem conjugated_smooth1153
    (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hpsi : PairSmooth (psi d f)) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => (weight d z)⁻¹ • psi d f z) spatialH := by
  exact ((weight_contDiffOn1014 d hs).inv (fun z _ => ne_of_gt (weight_pos d z))).smul hpsi

theorem norm_sq_C2_nonneg1153
    (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hpsi : PairSmooth (psi d f)) :
    ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) (fun z => ‖(weight d z)⁻¹ • psi d f z‖^2) spatialH ∧
    (∀ z ∈ spatialH, 0 ≤ ‖(weight d z)⁻¹ • psi d f z‖^2) := by
  exact ⟨((conjugated_smooth1153 d hs f hpsi).norm_sq ℝ).of_le (by decide),
    fun _ _ => sq_nonneg _⟩

end KerRealSubharmonicCalculus1153
