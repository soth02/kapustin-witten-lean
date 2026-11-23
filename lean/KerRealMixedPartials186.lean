import KerRealDefectCalculus1227
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealMixedPartials186
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

-- Local identification of the literal iterated line derivative with the Hessian.
theorem scd_second_eq (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (i j : Fin 3) :
    spatialCoordDeriv (fun q => spatialCoordDeriv G q i) z j =
      fderiv ℝ (fderiv ℝ G) z (Pi.single j 1) (Pi.single i 1) := by
  have hGa := hG.contDiffAt (KerRealDefectCalculus1227.spatialH_open.mem_nhds hz)
  have hD : DifferentiableAt ℝ (fderiv ℝ G) z :=
    (hGa.fderiv_right (m := 1) (by
      change ((1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)).differentiableAt le_rfl
  have heq : (fun q => spatialCoordDeriv G q i) =ᶠ[𝓝 z]
      (fun q => fderiv ℝ G q (Pi.single i 1)) := by
    filter_upwards [KerRealDefectCalculus1227.spatialH_open.mem_nhds hz] with q hq
    exact KerRealDefectCalculus1227.scd_eq_fderiv
      ((hG.contDiffAt (KerRealDefectCalculus1227.spatialH_open.mem_nhds hq)).differentiableAt
        (by simp)) i
  rw [KerRealDefectCalculus1227.scd_eq_fderiv
    (((KerRealDefectCalculus1227.scd_smooth hG i).contDiffAt
      (KerRealDefectCalculus1227.spatialH_open.mem_nhds hz)).differentiableAt (by simp)) j]
  rw [heq.fderiv_eq]
  have hEval := hD.hasFDerivAt.clm_apply
    (hasFDerivAt_const (𝕜 := ℝ) (Pi.single i (1 : ℝ)) z)
  rw [hEval.fderiv]
  simp

theorem scd_comm186 (G : SpatialPoint → ℝ)
    (hG : ContDiffOn ℝ (∞ : WithTop ℕ∞) G spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) (i j : Fin 3) :
    spatialCoordDeriv (fun q => spatialCoordDeriv G q i) z j =
      spatialCoordDeriv (fun q => spatialCoordDeriv G q j) z i := by
  rw [scd_second_eq G hG z hz i j, scd_second_eq G hG z hz j i]
  exact (hG.contDiffAt (KerRealDefectCalculus1227.spatialH_open.mem_nhds hz)).isSymmSndFDerivAt
    (by
      rw [minSmoothness_of_isRCLikeNormedField]
      change ((2 : ℕ∞) : WithTop ℕ∞) ≤ (⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top) (Pi.single j 1) (Pi.single i 1)

end KerRealMixedPartials186
