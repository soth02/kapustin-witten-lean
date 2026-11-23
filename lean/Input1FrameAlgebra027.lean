import RadialFrame718
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1FrameAlgebra027
theorem gamma_skew (j : Fin 2) (v w : V) :
    ⟪(![gamma1, gamma2] j) v, w⟫_ℝ =
      -⟪v, (![gamma1, gamma2] j) w⟫_ℝ := by
  fin_cases j <;> simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, gamma1, gamma2] <;> ring
theorem rho_skew (i : Fin 3) (v w : V) :
    ⟪(![rho1, rho2, rho3] i) v, w⟫_ℝ =
      -⟪v, (![rho1, rho2, rho3] i) w⟫_ℝ := by
  fin_cases i <;> simp [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_succ, rho1, rho2, rho3] <;> ring
theorem signedFactors_diagonalAd (s : Fin 8 → ℝ) (k : Fin 8 → Fin 8)
    (a : Space) (v : V) :
    signedFactors s k (diagonalAd a v) =
      diagonalAd a (signedFactors s k v) := by
  ext ⟨r,j⟩
  fin_cases j <;> simp [diagonalAd, taubesBracket] <;> ring
theorem rho_gamma_anticommute (i : Fin 3) (j : Fin 2) (v : V) :
    (![rho1, rho2, rho3] i) ((![gamma1, gamma2] j) v) =
      -((![gamma1, gamma2] j) ((![rho1, rho2, rho3] i) v)) := by
  fin_cases i <;> fin_cases j <;> ext ⟨r,k⟩ <;> fin_cases r <;> simp [rho1, rho2, rho3, gamma1, gamma2]
theorem Uinv_adjoint (p : Sphere) (v w : V) :
    ⟪Uinv p v, w⟫_ℝ = ⟪v, U p w⟫_ℝ := by
  have h1 : ⟪gamma1 v, w⟫_ℝ = -⟪v, gamma1 w⟫_ℝ := gamma_skew 0 v w
  have h2 : ⟪gamma2 v, w⟫_ℝ = -⟪v, gamma2 w⟫_ℝ := gamma_skew 1 v w
  simp [Uinv, U, frame, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2]

end Input1FrameAlgebra027
