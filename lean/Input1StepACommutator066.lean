import Input1StepAAdAlg066
import Input1StepAAdProd066
import AngularClosure719
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Input1StepAAdAlg066 Input1StepAAdProd066
namespace Input1StepACommutator066

theorem nabla_comm (psi : Space → V) (q : Space) (hq : 0 < q 2) (hpsi : ContDiffAt ℝ 2 psi q)
    (w u : Fin 3) :
    nablaCartesian (fun x => nablaCartesian psi x u) q w -
      nablaCartesian (fun x => nablaCartesian psi x w) q u =
    diagonalAd (modelCurvature q w u) (psi q) := by
  have hp : DifferentiableAt ℝ psi q := hpsi.differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ psi) q :=
    (hpsi.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl
  have ha (i : Fin 3) : DifferentiableAt ℝ (fun x => modelConnection x i) q :=
    (KWKerRealRadialClose719.connection_smooth_at hq i).differentiableAt (by simp)
  have hpartial (i : Fin 3) :
      DifferentiableAt ℝ (fun x => fderiv ℝ psi x (sigma i)) q :=
    hd.clm_apply (differentiableAt_const (sigma i))
  have hsecond (i j : Fin 3) :
      fderiv ℝ (fun x => fderiv ℝ psi x (sigma i)) q (sigma j) =
        fderiv ℝ (fderiv ℝ psi) q (sigma j) (sigma i) := by
    rw [fderiv_clm_apply hd (differentiableAt_const (sigma i))]
    simp
  have hexpand (i j : Fin 3) :
      nablaCartesian (fun x => nablaCartesian psi x i) q j =
        fderiv ℝ (fderiv ℝ psi) q (sigma j) (sigma i) +
        (diagonalAd (modelPartial (fun x => modelConnection x i) q j) (psi q) +
          diagonalAd (modelConnection q i) (fderiv ℝ psi q (sigma j))) +
        diagonalAd (modelConnection q j)
          (fderiv ℝ psi q (sigma i) + diagonalAd (modelConnection q i) (psi q)) := by
    unfold nablaCartesian
    rw [fderiv_add (hpartial i) (diagonalAd_fderiv _ _ q (sigma j) (ha i) hp).1]
    simp only [ContinuousLinearMap.add_apply, hsecond,
      (diagonalAd_fderiv _ _ q (sigma j) (ha i) hp).2, modelPartial]
  rw [hexpand, hexpand]
  have hsym := hpsi.isSymmSndFDerivAt (by norm_num [minSmoothness])
  rw [hsym (sigma w) (sigma u)]
  simp only [modelCurvature, diagonalAd_add_left, diagonalAd_sub_left,
    diagonalAd_add_right]
  rw [diagonalAd_jacobi (modelConnection q w) (modelConnection q u)]
  abel

end Input1StepACommutator066
