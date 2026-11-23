import Input1CoreSkew021
import CoreDifferential717
import Mathlib.Analysis.InnerProductSpace.Calculus
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set KWKerRealSourceBindCore717
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CoreProduct021
theorem tangentProjection_sigma (p : Sphere) (j : Fin 3) :
    tangentProjection p (sigma j) = sigma j - p.val j • p.val := by
  simp [tangentProjection, sigma, EuclideanSpace.inner_single_right]
theorem core_pairing_product (xi eta : Core) (p : Sphere) (j : Fin 3) :
    ⟪nablaS xi p j, eta.val p⟫_ℝ + ⟪xi.val p, nablaS eta p j⟫_ℝ =
      (fderiv ℝ (fun q : Space =>
        ⟪ambientExtension xi q, ambientExtension eta q⟫_ℝ) p.val)
        (tangentProjection p (sigma j)) := by
  rw [fderiv_inner_apply ℝ
    ((ambientExtension_smooth xi).differentiable (by simp) p.val)
    ((ambientExtension_smooth eta).differentiable (by simp) p.val)]
  rw [ambientExtension_restrict, ambientExtension_restrict]
  dsimp only [nablaS]
  rw [inner_add_left, inner_add_right]
  have h := Input1CoreSkew021.diagonalAd_skew
    (connection p (tangentProjection p (sigma j))) (xi.val p) (eta.val p)
  linarith
end Input1CoreProduct021
