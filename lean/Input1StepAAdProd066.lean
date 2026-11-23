import RadialDefinitions718
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimension
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWKerRealSourceBindCore717
namespace Input1StepAAdProd066

noncomputable def adLinear : Space →ₗ[ℝ] V →ₗ[ℝ] V :=
  LinearMap.mk₂ ℝ diagonalAd
    (by intro a b v; ext k; rcases k with ⟨i,j⟩; fin_cases j <;>
        simp [diagonalAd, taubesBracket] <;> ring)
    (by intro r a v; ext k; rcases k with ⟨i,j⟩; fin_cases j <;>
        simp [diagonalAd, taubesBracket] <;> ring)
    (by intro a v w; ext k; rcases k with ⟨i,j⟩; fin_cases j <;>
        simp [diagonalAd, taubesBracket] <;> ring)
    (by intro r a v; ext k; rcases k with ⟨i,j⟩; fin_cases j <;>
        simp [diagonalAd, taubesBracket] <;> ring)

noncomputable def adBilinear : Space →L[ℝ] V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] V) ≃ₗ[ℝ] (V →L[ℝ] V)).toLinearMap.comp adLinear)

theorem adBilinear_apply (a : Space) (v : V) : adBilinear a v = diagonalAd a v := rfl

theorem diagonalAd_fderiv (a : Space → Space) (v : Space → V) (q y : Space)
    (ha : DifferentiableAt ℝ a q) (hv : DifferentiableAt ℝ v q) :
    DifferentiableAt ℝ (fun x => diagonalAd (a x) (v x)) q ∧
      fderiv ℝ (fun x => diagonalAd (a x) (v x)) q y =
        diagonalAd (fderiv ℝ a q y) (v q) + diagonalAd (a q) (fderiv ℝ v q y) := by
  have h := adBilinear.hasFDerivAt_of_bilinear ha.hasFDerivAt hv.hasFDerivAt
  refine ⟨h.differentiableAt, ?_⟩
  change fderiv ℝ (fun x => adBilinear (a x) (v x)) q y = _
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.precompR_apply,
    ContinuousLinearMap.precompL_apply, adBilinear_apply]
  exact add_comm _ _

end Input1StepAAdProd066
