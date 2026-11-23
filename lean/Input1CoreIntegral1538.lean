import Input1CoreAssembly1538
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CoreSymmetry1538

noncomputable def ibpResidual (xi eta : Core) (j : Fin 3) (p : Sphere) : ℝ :=
  ⟪nablaS xi p j, eta.val p⟫_ℝ + ⟪xi.val p, nablaS eta p j⟫_ℝ -
    2 * (p.val j * ⟪xi.val p, eta.val p⟫_ℝ)

theorem residual_integrable (xi eta : Core) (j : Fin 3) :
    Integrable (ibpResidual xi eta j) area := by
  exact (((nablaS_continuous xi j).inner (𝕜 := ℝ) (core_continuous eta)).add
    ((core_continuous xi).inner (𝕜 := ℝ) (nablaS_continuous eta j)) |>.sub
    (continuous_const.mul ((continuous_coordinate j).mul
      ((core_continuous xi).inner (𝕜 := ℝ) (core_continuous eta))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

theorem integral_residual (xi eta : Core) (j : Fin 3) :
    (∫ p : Sphere, ibpResidual xi eta j p ∂area) = 0 := by
  obtain ⟨ha,hb,hc,he⟩ := Input1CoreIBP021.core_pairing_ibp_upper xi eta j
  unfold ibpResidual
  have hi := integral_sub (ha.add hb) (hc.const_mul 2)
  simp only [Pi.add_apply] at hi
  rw [hi, integral_add ha hb, integral_const_mul]
  linarith

theorem gamma_transform (a : Fin 2) (eta : Core) :
    ∃ z : Core, (∀ p : Sphere, z.val p = (![gamma1,gamma2] a) (eta.val p)) ∧
      (∀ (p : Sphere) (j : Fin 3), nablaS z p j = (![gamma1,gamma2] a) (nablaS eta p j)) := by
  apply Input1CoreTransforms027.core_linear_transform
  intro b v
  fin_cases a <;> exact Input1FrameAlgebra027.signedFactors_diagonalAd _ _ b v

theorem core_symmetry : KWKerRealRadialBind718.ISymmetryCore := by
  apply ISymmetryCore_integral_iff.mpr
  intro xi eta
  obtain ⟨z0,hz0,hd0⟩ := gamma_transform 0 eta
  obtain ⟨z1,hz1,hd1⟩ := gamma_transform 1 eta
  have hi0 := residual_integrable (UinvCore xi) z0 0
  have hi1 := residual_integrable (UinvCore xi) z1 1
  have hi2 := residual_integrable (UinvCore xi) eta 2
  have he : (∫ p : Sphere, (⟪Omega xi p, eta.val p⟫_ℝ -
      ⟪xi.val p, Omega eta p⟫_ℝ) ∂area) =
      ∫ p : Sphere, (ibpResidual (UinvCore xi) eta 2 p -
        ibpResidual (UinvCore xi) z0 0 p - ibpResidual (UinvCore xi) z1 1 p) ∂area := by
    apply integral_congr_ae
    filter_upwards with p
    have hp := derivative_pairing xi eta p
    have hh0 := Input1HiggsPairing028.higgs_pairing xi eta 0 p
    have hh1 := Input1HiggsPairing028.higgs_pairing xi eta 1 p
    have hh2 := Input1HiggsPairing028.higgs_pairing xi eta 2 p
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hh0 hh1 hh2
    change ⟪rho3 (higgsAction (UinvCore xi) p 2), eta.val p⟫_ℝ =
      ⟪xi.val p, rho3 (higgsAction (UinvCore eta) p 2)⟫_ℝ at hh2
    simp only [ibpResidual, hz0 p, hz1 p, hd0 p 0, hd1 p 1,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [inner_add_left, inner_add_right] at hp
    rw [show (UinvCore xi).val p = Uinv p (xi.val p) from rfl]
    change ⟪angularOriginal (UinvCore xi) p, eta.val p⟫_ℝ -
      ⟪xi.val p, angularOriginal (UinvCore eta) p⟫_ℝ = _
    simp only [angularOriginal, inner_add_left, inner_add_right]
    linarith
  have his := integral_sub (hi2.sub hi0) hi1
  simp only [Pi.sub_apply] at his
  rw [his, integral_sub hi2 hi0,
    integral_residual, integral_residual, integral_residual] at he
  have ha := ((Omega_continuous xi).inner (𝕜 := ℝ) (core_continuous eta)).integrable_of_hasCompactSupport
    (μ := area) (HasCompactSupport.of_compactSpace _)
  have hb := ((core_continuous xi).inner (𝕜 := ℝ) (Omega_continuous eta)).integrable_of_hasCompactSupport
    (μ := area) (HasCompactSupport.of_compactSpace _)
  rw [integral_sub ha hb] at he
  linarith

end Input1CoreSymmetry1538
