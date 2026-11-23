import Input1StepANablaXi066
import Input1Localization043
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped ContDiff
namespace Input1SphereProduct

theorem nabla_diff (G : Space → V) (p : Space) (hp : 0 < p 2)
    (hG : ContDiffAt ℝ ∞ G p) (j : Fin 3) :
    DifferentiableAt ℝ (fun x => nablaCartesian G x j) p := by
  have hder : ContDiffAt ℝ ∞ (fun x => fderiv ℝ G x (sigma j)) p :=
    (hG.fderiv_right (by simp)).clm_apply contDiffAt_const
  exact (hder.add (KWKerRealRadialClose719.diagonalAd_smooth_at
    (KWKerRealRadialClose719.connection_smooth_at hp j) hG)).differentiableAt (by simp)

theorem W_diff (lambda : ℝ) (G : Space → V) (p : Space) (hp : 0 < p 2)
    (hG : ContDiffAt ℝ ∞ G p) (j : Fin 3) :
    DifferentiableAt ℝ (fun x => nablaCartesian G x j + (lambda * x j) • G x) p :=
  (nabla_diff G p hp hG j).add
    (((EuclideanSpace.proj j : Space →L[ℝ] ℝ).differentiableAt.const_mul lambda).smul
      (hG.differentiableAt (by simp)))

theorem nabla_coordinate (lambda : ℝ) (G : Space → V) (p : Space)
    (hG : DifferentiableAt ℝ G p) (j : Fin 3) :
    nablaCartesian (fun x : Space => (lambda * x j) • G x) p j =
      (lambda * p j) • nablaCartesian G p j + lambda • G p := by
  have hc : HasFDerivAt (fun x : Space => x j) (EuclideanSpace.proj j : Space →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj j : Space →L[ℝ] ℝ).hasFDerivAt
  have hd := ((hc.const_mul lambda).smul hG.hasFDerivAt).fderiv
  unfold nablaCartesian
  rw [hd, Input1Localization043.ad_smul]
  simp [sigma, EuclideanSpace.single_apply, smul_add, add_comm, add_left_comm]

end Input1SphereProduct
