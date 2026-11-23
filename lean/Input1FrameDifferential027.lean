import RadialFrame718
import CoreDifferential717
import Input1FrameAlgebra027
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped InnerProductSpace RealInnerProductSpace ContDiff
namespace Input1FrameDifferential027

theorem frame_derivative (e : ℝ) {F : Space → V} (hF : ContDiff ℝ ∞ F)
    (q w : Space) :
    fderiv ℝ (fun x => frame e x (F x)) q w =
      frame e q (fderiv ℝ F q w) + frame e w (F q) := by
  have h := (hF.differentiable (by simp) q).hasFDerivAt
  have hc (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt (x := q)
  have h1 := gamma1.hasFDerivAt.comp q h
  have h2 := gamma2.hasFDerivAt.comp q h
  have hd := (((hc 2).smul h).add (((hc 0).const_mul e).smul h1)).add
    (((hc 1).const_mul e).smul h2)
  have he := congrArg (fun L : Space →L[ℝ] V => L w) hd.fderiv
  change fderiv ℝ (fun x => frame e x (F x)) q w =
    (q 2 • fderiv ℝ F q w + w 2 • F q) +
    ((e * q 0) • gamma1 (fderiv ℝ F q w) + (e * w 0) • gamma1 (F q)) +
    ((e * q 1) • gamma2 (fderiv ℝ F q w) + (e * w 1) • gamma2 (F q)) at he
  rw [he]
  unfold frame
  module

theorem UinvCore_nablaS (eta : Core) (p : Sphere) (j : Fin 3) :
    nablaS (UinvCore eta) p j =
      Uinv p (nablaS eta p j) +
        frame (-1) (tangentProjection p (sigma j)) (eta.val p) := by
  rw [nablaS_with_any_extension (UinvCore eta)
    (frame_smooth (-1) (ambientExtension_smooth eta))
    (fun p => by simp only [ambientExtension_restrict]; rfl)]
  rw [frame_derivative (-1) (ambientExtension_smooth eta), ambientExtension_restrict]
  ext ⟨r,i⟩
  fin_cases i <;>
    simp [UinvCore, frameCore, Uinv, nablaS, frame, gamma1, gamma2,
      diagonalAd, taubesBracket] <;> ring

theorem tangent_sum (p : Sphere) :
    (∑ j : Fin 3, p.val j • tangentProjection p (sigma j)) = 0 := by
  have hs := sphere_squares p
  ext i
  fin_cases i <;>
    simp [Fin.sum_univ_succ, tangentProjection, sigma, PiLp.inner_apply,
      EuclideanSpace.single_apply]
  · linear_combination -p.val 0 * hs
  · linear_combination -p.val 1 * hs
  · linear_combination -p.val 2 * hs

theorem nablaS_tangent_contraction (eta : Core) (p : Sphere) :
    (∑ j : Fin 3, p.val j • nablaS eta p j) = 0 := by
  have hd : (∑ j : Fin 3, p.val j •
      fderiv ℝ (ambientExtension eta) p.val (tangentProjection p (sigma j))) = 0 := by
    simp only [← map_smul, ← map_sum, tangent_sum, map_zero]
  have hc : (∑ j : Fin 3, p.val j •
      diagonalAd (connection p (tangentProjection p (sigma j))) (eta.val p)) = 0 := by
    ext ⟨r,i⟩
    fin_cases i <;>
      simp [Fin.sum_univ_succ, connection, tangentProjection, sigma,
        PiLp.inner_apply, diagonalAd, taubesBracket, EuclideanSpace.single_apply] <;> ring
  simpa only [nablaS, smul_add, Finset.sum_add_distrib, hd, hc, add_zero]

end Input1FrameDifferential027
