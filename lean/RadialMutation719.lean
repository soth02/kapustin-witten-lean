import RadialAngularValues719
import RadialFactor719

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set
open scoped ContDiff Topology

theorem U2_at_north (f : Field) : U2 f northVec = f northVec := by
  simp only [U2, northVec_norm, inv_one, one_smul]
  exact U_north _

/-- Deliberately wrong order: U on the left of the differential expression. -/
noncomputable def wrongLeft (f : Field) : Field :=
  U2 (dR2 f + invR (OmegaRadial2 f))

theorem wrongLeft_witness_north : wrongLeft radialWitness northVec = (2 : ℝ) • fibreWitness := by
  simp only [wrongLeft, U2_at_north, Pi.add_apply, dR_witness_north,
    invR, northVec_norm, inv_one, one_smul, OmegaRadial_witness_north, zero_add]

theorem U_left_factorization_false :
    ¬ ∀ f : RadialTest, Xi2 f.val = wrongLeft f.val := by
  intro h
  have hh := congrFun (h radialTestWitness) northVec
  change Xi2 radialWitness northVec = wrongLeft radialWitness northVec at hh
  rw [Xi2_witness_north, wrongLeft_witness_north] at hh
  exact (smul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) fibreWitness_ne) hh.symm

/-- Add the nonzero dy connection coefficient sigma_1, keeping all other rows. -/
noncomputable def changedConnection (q : Space) (i : Fin 3) : Space :=
  modelConnection q i + if i = 2 then sigma 0 else 0

noncomputable def changedRadialConnection (q : Space) : Space :=
  ‖q‖⁻¹ • ∑ i : Fin 3, q i • changedConnection q i

noncomputable def changedNablaR (f : Field) : Field :=
  fun q => dR2 f q + diagonalAd (changedRadialConnection q) (f q)

theorem changedRadialConnection_north : changedRadialConnection northVec = sigma 0 := by
  simp [changedRadialConnection, changedConnection, modelConnection_north,
    modelConnection_y_zero, northVec_norm, Fin.sum_univ_succ, northVec]

theorem changedRadialConnection_north_ne : changedRadialConnection northVec ≠ 0 := by
  rw [changedRadialConnection_north]
  intro h
  have hh := congrArg (fun q : Space => q 0) h
  norm_num [sigma] at hh

theorem changedNablaR_witness_entry : changedNablaR radialWitness northVec (0,1) = 2 := by
  simp only [changedNablaR, dR_witness_north, zero_add, changedRadialConnection_north,
    radialWitness_at_north]
  change (-2 : ℝ) * (0 * 0 - 1 * 1) = 2
  norm_num

theorem changed_connection_dR_false :
    ¬ ∀ f : RadialTest, changedNablaR f.val = dR2 f.val := by
  intro h
  have hh := congrArg (fun g : Field => g northVec (0,1)) (h radialTestWitness)
  change changedNablaR radialWitness northVec (0,1) = dR2 radialWitness northVec (0,1) at hh
  rw [changedNablaR_witness_entry, dR_witness_north] at hh
  norm_num at hh

end KWKerRealRadialClose719
