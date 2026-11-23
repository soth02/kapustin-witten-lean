import Input1StepAAdAlg066
import Input1StepAAdProd066
import AngularClosure719
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open Input1StepAAdAlg066 Input1StepAAdProd066
namespace Input1StepANablaXi066

theorem nabla_add (f g : Space → V) (q : Space) (w : Fin 3)
    (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
    nablaCartesian (fun x => f x + g x) q w =
      nablaCartesian f q w + nablaCartesian g q w := by
  simp only [nablaCartesian, fderiv_add hf hg, ContinuousLinearMap.add_apply,
    diagonalAd_add_right]
  abel

theorem nabla_map (P : V →L[ℝ] V)
    (hP : ∀ a v, diagonalAd a (P v) = P (diagonalAd a v))
    (f : Space → V) (q : Space) (w : Fin 3) (hf : DifferentiableAt ℝ f q) :
    nablaCartesian (fun x => P (f x)) q w = P (nablaCartesian f q w) := by
  have hd : fderiv ℝ (fun x => P (f x)) q = P.comp (fderiv ℝ f q) :=
    (P.hasFDerivAt.comp q hf.hasFDerivAt).fderiv
  simp only [nablaCartesian, hd, ContinuousLinearMap.comp_apply, hP, map_add]

theorem nabla_ad (a : Space → Space) (f : Space → V) (q : Space) (w : Fin 3)
    (ha : DifferentiableAt ℝ a q) (hf : DifferentiableAt ℝ f q) :
    nablaCartesian (fun x => diagonalAd (a x) (f x)) q w =
      diagonalAd (fderiv ℝ a q (sigma w) + taubesBracket (modelConnection q w) (a q)) (f q) +
      diagonalAd (a q) (nablaCartesian f q w) := by
  simp only [nablaCartesian, (diagonalAd_fderiv a f q (sigma w) ha hf).2,
    diagonalAd_add_left, diagonalAd_add_right]
  rw [diagonalAd_jacobi]
  abel

theorem nabla_Xi2 (psi : Space → V) (q : Space) (hq : 0 < q 2)
    (hpsi : DifferentiableAt ℝ psi q)
    (hD : ∀ u : Fin 3, DifferentiableAt ℝ (fun x => nablaCartesian psi x u) q) (w : Fin 3) :
    nablaCartesian (Xi2 psi) q w =
      nablaCartesian (fun x => nablaCartesian psi x 2) q w +
      gamma1 (nablaCartesian (fun x => nablaCartesian psi x 0) q w) +
      gamma2 (nablaCartesian (fun x => nablaCartesian psi x 1) q w) +
      rho1 (diagonalAd (modelHiggsDeriv q w 0) (psi q) +
        diagonalAd (modelHiggs q 0) (nablaCartesian psi q w)) +
      rho2 (diagonalAd (modelHiggsDeriv q w 1) (psi q) +
        diagonalAd (modelHiggs q 1) (nablaCartesian psi q w)) +
      rho3 (diagonalAd (modelHiggsDeriv q w 2) (psi q) +
        diagonalAd (modelHiggs q 2) (nablaCartesian psi q w)) := by
  have ha (k : Fin 3) : DifferentiableAt ℝ (fun x => modelHiggs x k) q :=
    (KWKerRealRadialClose719.higgs_smooth_at hq k).differentiableAt (by simp)
  have hb (k : Fin 3) := (diagonalAd_fderiv (fun x => modelHiggs x k) psi q
    (sigma w) (ha k) hpsi).1
  have hm (P : V →L[ℝ] V) (f : Space → V) (hf : DifferentiableAt ℝ f q) :
      DifferentiableAt ℝ (fun x => P (f x)) q :=
    (P.hasFDerivAt.comp q hf.hasFDerivAt).differentiableAt
  unfold Xi2
  rw [nabla_add _ _ q w
      (((((hD 2).add (hm gamma1 _ (hD 0))).add (hm gamma2 _ (hD 1))).add
        (hm rho1 _ (hb 0))).add (hm rho2 _ (hb 1))) (hm rho3 _ (hb 2)),
    nabla_add _ _ q w
      ((((hD 2).add (hm gamma1 _ (hD 0))).add (hm gamma2 _ (hD 1))).add
        (hm rho1 _ (hb 0))) (hm rho2 _ (hb 1)),
    nabla_add _ _ q w
      (((hD 2).add (hm gamma1 _ (hD 0))).add (hm gamma2 _ (hD 1)))
      (hm rho1 _ (hb 0)),
    nabla_add _ _ q w ((hD 2).add (hm gamma1 _ (hD 0))) (hm gamma2 _ (hD 1)),
    nabla_add _ _ q w (hD 2) (hm gamma1 _ (hD 0))]
  rw [nabla_map gamma1 diagonalAd_gamma1 _ q w (hD 0),
    nabla_map gamma2 diagonalAd_gamma2 _ q w (hD 1),
    nabla_map rho1 diagonalAd_rho1 _ q w (hb 0),
    nabla_map rho2 diagonalAd_rho2 _ q w (hb 1),
    nabla_map rho3 diagonalAd_rho3 _ q w (hb 2)]
  simp only [nabla_ad _ _ q w (ha _) hpsi, modelHiggsDeriv, modelPartial]

end Input1StepANablaXi066
