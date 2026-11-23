import AngularWitness718
import RadialDefinitions718

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set Filter
open scoped ContDiff Topology RealInnerProductSpace

theorem pole_bracket_coefficient (c : ℝ) (r : Fin 8) (j : Fin 3) :
    diagonalAd (c • sigma 2) fibreWitness (r,j) = 0 := by
  fin_cases j <;> simp [diagonalAd, taubesBracket, sigma, fibreWitness]

theorem pole_bracket (c : ℝ) : diagonalAd (c • sigma 2) fibreWitness = 0 := by
  ext ⟨r,j⟩
  exact pole_bracket_coefficient c r j

theorem pole_higgs (i : Fin 3) :
    higgsAction (UinvCore coreWitness) north i = 0 := by
  rw [higgsAction, tau_north, inv_one, one_smul, witnessInv_value_north,
    scaledHiggs_north]
  split_ifs
  · simpa only [neg_smul] using pole_bracket (-(3/2 : ℝ))
  · exact diagonalAd_zero_left _

theorem Omega_witness_north : Omega coreWitness north = (2 : ℝ) • fibreWitness := by
  simp [Omega, angularOriginal, witnessInv_nabla_north, pole_higgs,
    gamma1_sq, gamma2_sq, two_smul]

theorem radialWitness_eventually_constant :
    radialWitness =ᶠ[𝓝 northVec] (fun _ => fibreWitness) := by
  have hb := radialBump.eventuallyEq_one
  filter_upwards [hb] with q hq
  change radialBump q = (1 : ℝ) at hq
  simp only [radialWitness, hq, one_smul]

theorem radialWitness_deriv_north : fderiv ℝ radialWitness northVec = 0 := by
  exact (hasFDerivAt_const fibreWitness northVec).congr_of_eventuallyEq
    radialWitness_eventually_constant |>.fderiv

theorem modelConnection_north (i : Fin 3) : modelConnection northVec i = 0 := by
  fin_cases i <;> simp [modelConnection, northVec]

theorem modelHiggs_bracket_north (i : Fin 3) :
    diagonalAd (modelHiggs northVec i) fibreWitness = 0 := by
  fin_cases i
  · change diagonalAd (modelHiggs northVec 0) fibreWitness = 0
    rw [modelHiggs_north_1]; exact diagonalAd_zero_left _
  · change diagonalAd (modelHiggs northVec 1) fibreWitness = 0
    rw [modelHiggs_north_2]; exact diagonalAd_zero_left _
  · change diagonalAd (modelHiggs northVec 2) fibreWitness = 0
    rw [modelHiggs_north_3]
    simpa only [neg_smul] using pole_bracket (-(3/2 : ℝ))

theorem Xi2_witness_north : Xi2 radialWitness northVec = 0 := by
  simp [Xi2, nablaCartesian, radialWitness_deriv_north, modelConnection_north,
    radialWitness_at_north, modelHiggs_bracket_north]

theorem Omega_witness_north_ne : Omega coreWitness north ≠ 0 := by
  rw [Omega_witness_north]
  exact smul_ne_zero (by norm_num) fibreWitness_ne

end KWKerRealRadialClose719
