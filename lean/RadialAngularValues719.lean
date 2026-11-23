import PoleValues719
import AngularClosure719
import RadialSlices719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set Filter
open scoped ContDiff Topology RealInnerProductSpace

noncomputable def radialInvExtension (q : Space) : V := frame (-1) q (radialWitness q)

theorem radialInvExtension_deriv :
    HasFDerivAt radialInvExtension (frameLinear (-1) fibreWitness) northVec := by
  apply (frameLinear (-1) fibreWitness).hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [radialWitness_eventually_constant] with q hq
  simp only [radialInvExtension, hq, frameLinear_apply]

theorem radialInv_tangent_deriv (i : Fin 3) :
    fderiv ℝ (Uinv2 radialWitness) northVec (radialTangent northVec i) =
      if i = 0 then -gamma1 fibreWitness else if i = 1 then -gamma2 fibreWitness else 0 := by
  have heq : ∀ p : Sphere, Uinv2 radialWitness p.val = radialInvExtension p.val := by
    intro p
    have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
    simp only [Uinv2, hn, inv_one, one_smul, radialInvExtension]
  have h := tangent_derivative_independent (Uinv2_closed radialWitness_isTest).1
    (frame_smooth (-1) radialWitness_smooth) heq north (sigma i)
  have hp : tangentProjection north (sigma i) = radialTangent northVec i := by
    simp [tangentProjection, radialTangent, north, northVec_norm, sigma,
      EuclideanSpace.inner_single_right]
  change fderiv ℝ (Uinv2 radialWitness) northVec (tangentProjection north (sigma i)) =
    fderiv ℝ radialInvExtension northVec (tangentProjection north (sigma i)) at h
  rw [hp, radialInvExtension_deriv.fderiv] at h
  rw [h]
  fin_cases i <;> simp [frameLinear, radialTangent, northVec_norm, northVec, sigma]

theorem Uinv2_witness_north : Uinv2 radialWitness northVec = fibreWitness := by
  simp only [Uinv2, northVec_norm, inv_one, one_smul, radialWitness_at_north]
  exact Uinv_north fibreWitness

theorem radialInv_nabla_north (i : Fin 3) :
    nablaRadialTangent (Uinv2 radialWitness) northVec i =
      if i = 0 then -gamma1 fibreWitness else if i = 1 then -gamma2 fibreWitness else 0 := by
  simp only [nablaRadialTangent, radialInv_tangent_deriv, modelConnection_north,
    diagonalAd_zero_left, add_zero]

theorem OmegaRadial_witness_north : OmegaRadial2 radialWitness northVec = (2 : ℝ) • fibreWitness := by
  simp [OmegaRadial2, angularAtRadius, northVec_norm, radialInv_nabla_north,
    Uinv2_witness_north, modelHiggs_bracket_north, gamma1_sq, gamma2_sq, two_smul]

theorem invR_witness_north : invR radialWitness northVec = fibreWitness := by
  simp [invR, northVec_norm, radialWitness_at_north]

theorem dR_witness_north : dR2 radialWitness northVec = 0 := by
  simp [dR2, radialWitness_deriv_north]

end KWKerRealRadialClose719
