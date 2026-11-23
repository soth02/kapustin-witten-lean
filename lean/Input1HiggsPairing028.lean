import AngularOperator718
import Input1FrameAlgebra027
import Input1CoreSkew021
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1HiggsPairing028
noncomputable def H (a : Space) (i : Fin 3) (v : V) : V :=
  (![rho1, rho2, rho3] i) (diagonalAd a v)
theorem rho_commute (a : Space) (i : Fin 3) (v : V) :
    (![rho1, rho2, rho3] i) (diagonalAd a v) =
      diagonalAd a ((![rho1, rho2, rho3] i) v) := by
  fin_cases i <;> exact Input1FrameAlgebra027.signedFactors_diagonalAd _ _ a v
 theorem H_symm (a : Space) (i : Fin 3) (v w : V) :
    ⟪H a i v, w⟫_ℝ = ⟪v, H a i w⟫_ℝ := by
  unfold H
  rw [Input1FrameAlgebra027.rho_skew]
  have h := Input1CoreSkew021.diagonalAd_skew a v ((![rho1, rho2, rho3] i) w)
  rw [rho_commute]
  linarith
 theorem ad_add (a : Space) (v w : V) :
    diagonalAd a (v + w) = diagonalAd a v + diagonalAd a w := by
  ext ⟨r,j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring
 theorem ad_smul (a : Space) (c : ℝ) (v : V) :
    diagonalAd a (c • v) = c • diagonalAd a v := by
  ext ⟨r,j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring
 theorem gamma_commute (a : Space) (j : Fin 2) (v : V) :
    diagonalAd a ((![gamma1, gamma2] j) v) =
      (![gamma1, gamma2] j) (diagonalAd a v) := by
  fin_cases j <;> exact (Input1FrameAlgebra027.signedFactors_diagonalAd _ _ a v).symm
 theorem H_gamma (a : Space) (i : Fin 3) (j : Fin 2) (v : V) :
    H a i ((![gamma1, gamma2] j) v) = -((![gamma1, gamma2] j) (H a i v)) := by
  unfold H
  rw [gamma_commute, Input1FrameAlgebra027.rho_gamma_anticommute]
 theorem frame_H (p : Sphere) (a : Space) (i : Fin 3) (v : V) :
    U p (H a i v) = H a i (Uinv p v) := by
  have h1 := H_gamma a i 0 v
  have h2 := H_gamma a i 1 v
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, H] at h1 h2
  simp only [U, Uinv, frame, H, ad_add, ad_smul, map_add, map_smul]
  change _ = _
  simp only [h1, h2]
  module
 theorem higgs_pairing (xi eta : Core) (i : Fin 3) (p : Sphere) :
    ⟪(![rho1, rho2, rho3] i) (higgsAction (UinvCore xi) p i), eta.val p⟫_ℝ =
      ⟪xi.val p, (![rho1, rho2, rho3] i) (higgsAction (UinvCore eta) p i)⟫_ℝ := by
  change ⟪(![rho1, rho2, rho3] i) (diagonalAd (scaledHiggs p i)
    ((tau p)⁻¹ • Uinv p (xi.val p))), eta.val p⟫_ℝ = _
  rw [diagonalAd_balance]
  change ⟪H ((tau p)⁻¹ • scaledHiggs p i) i (Uinv p (xi.val p)), eta.val p⟫_ℝ = _
  rw [H_symm, Input1FrameAlgebra027.Uinv_adjoint, frame_H]
  simp only [H, higgsAction, diagonalAd_balance]
  rfl
 theorem higgs_pairing_integrable (xi eta : Core) (i : Fin 3) :
    Integrable (fun p : Sphere => ⟪(![rho1, rho2, rho3] i) (higgsAction (UinvCore xi) p i), eta.val p⟫_ℝ) area ∧
      Integrable (fun p : Sphere => ⟪xi.val p, (![rho1, rho2, rho3] i) (higgsAction (UinvCore eta) p i)⟫_ℝ) area := by
  have hr : Continuous (![rho1, rho2, rho3] i) := by
    fin_cases i <;> exact ContinuousLinearMap.continuous _
  constructor
  · exact ((hr.comp (higgsAction_continuous (UinvCore xi) i)).inner
      (𝕜 := ℝ) (core_continuous eta)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((core_continuous xi).inner (𝕜 := ℝ)
      (hr.comp (higgsAction_continuous (UinvCore eta) i))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
end Input1HiggsPairing028
