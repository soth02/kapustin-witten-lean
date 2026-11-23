import PoleValues719
import AngularClosure719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set
open scoped ContDiff Topology

noncomputable def jetWitness (q : Space) : V := q 0 • radialWitness q

theorem jetWitness_isTest : IsRadialTest jetWitness :=
  scalar_closed radialWitness_isTest (fun q => q 0) (fun _ _ => (coordinate_smooth 0).contDiffAt)

noncomputable def jetTestWitness : RadialTest := ⟨jetWitness, jetWitness_isTest⟩

theorem jetWitness_north : jetWitness northVec = 0 := by
  simp [jetWitness, northVec]

theorem jetWitness_deriv : HasFDerivAt jetWitness
    ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).smulRight fibreWitness) northVec := by
  have hF : HasFDerivAt radialWitness (0 : Space →L[ℝ] V) northVec :=
    (hasFDerivAt_const fibreWitness northVec).congr_of_eventuallyEq radialWitness_eventually_constant
  simpa only [radialWitness_at_north, show northVec 0 = 0 by simp [northVec],
    zero_smul, smul_zero, zero_add] using
    (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt.smul hF

theorem diagonalAd_zero_right (a : Space) : diagonalAd a 0 = 0 := by
  ext ⟨r,j⟩; fin_cases j <;> simp [diagonalAd, taubesBracket]

theorem jetWitness_nabla (i : Fin 3) :
    nablaCartesian jetWitness northVec i = if i = 0 then fibreWitness else 0 := by
  simp only [nablaCartesian, jetWitness_deriv.fderiv, jetWitness_north,
    diagonalAd_zero_right, add_zero, ContinuousLinearMap.smulRight_apply]
  fin_cases i <;> simp [sigma]

theorem Xi2_jetWitness_north : Xi2 jetWitness northVec = gamma1 fibreWitness := by
  simp [Xi2, jetWitness_nabla, jetWitness_north, diagonalAd_zero_right]

theorem Xi2_jetWitness_nonzero : Xi2 jetWitness northVec ≠ 0 := by
  rw [Xi2_jetWitness_north]
  intro h
  have hh := gamma1_sq fibreWitness
  rw [h, map_zero] at hh
  exact fibreWitness_ne (neg_eq_zero.mp hh.symm)

end KWKerRealRadialClose719
