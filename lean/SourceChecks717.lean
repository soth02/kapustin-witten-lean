import ModelPotential717

set_option autoImplicit false
noncomputable section
namespace KWKerRealSourceBindCore717
open Matrix Set Metric
open scoped InnerProductSpace RealInnerProductSpace ContDiff

theorem modelQ_on_sphere (p : Sphere) : modelQ p.val = Q2 p := by
  have hn : ‖p.val‖ = 1 := mem_sphere_zero_iff_norm.mp p.property
  have hi : ⟪p.val, p.val⟫_ℝ = ∑ i : Fin 3, p.val i * p.val i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [real_inner_self_eq_norm_sq, hn] at hi
  norm_num [Fin.sum_univ_succ] at hi
  change 1 = p.val 0 * p.val 0 + (p.val 1 * p.val 1 + p.val 2 * p.val 2) at hi
  unfold modelQ Q2 tau
  nlinarith

theorem connection_source_restrict (p : Sphere) (i : Fin 3) :
    modelConnection p.val i = connection p (sigma i) := by
  rw [show modelConnection p.val i =
      ![-p.val 1 / Q2 p, p.val 0 / Q2 p, 0] i • sigma 2 by
    unfold modelConnection; rw [modelQ_on_sphere]]
  fin_cases i <;> simp [connection, sigma, Fin.ext_iff]

/-- Exact finite-coordinate check that X entries act by source commutation. -/
theorem adMatrix_represents_bracket (a v : Space) (i : Fin 3) :
    (adMatrix a).mulVec (fun j => v j) i = taubesBracket a v i := by
  fin_cases i <;> simp [adMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    taubesBracket, Fin.ext_iff] <;> ring

/-- This semantic mutant is FALSE at the actual nonzero core witness and
the actual positive round mass; it is not merely a failing old proof script. -/
theorem angular_zero_energy_false :
    ¬ KWKerRealImports715.CoreAngularBounds (fun _ : Core => 0) mass2 hardy2 := by
  intro h
  have hm := (h coreWitness).1
  change 2 * mass2 coreWitness ≤ 0 at hm
  have hp := coreWitness_mass_pos
  linarith

/-- The negative bracket sign is observable at nonzero source vectors. -/
theorem positive_bracket_sign_false :
    taubesBracket (sigma 0) (sigma 1) ≠ 2 • sigma 2 := by
  rw [bracket_sigma1_sigma2]
  intro h
  have he := congrArg (fun v : Space => v 2) h
  norm_num [sigma] at he

/-- Named legal angular point and explicit rejected boundary point. -/
noncomputable def sourceNorth : Splus := ⟨north, north_mem⟩
theorem no_equator_source_point : ¬ ∃ p : Splus, p.val = equator := by
  rintro ⟨p, hp⟩
  exact equator_not_mem (hp ▸ p.property)

theorem Xcoeff_diag_zero (q : Space) (r : Fin 8) : Xcoeff q r r = 0 := by
  fin_cases r <;> rfl
theorem Xmatrix_diag_zero (q : Space) (r : Fin 8 × Fin 3) : Xmatrix q r r = 0 := by
  unfold Xmatrix
  rw [Xcoeff_diag_zero]
  rcases r with ⟨r,i⟩
  fin_cases i <;> norm_num [adMatrix]
theorem Wmatrix_north_00 : Wmatrix northVec (0,0) (0,0) = 9 := by
  simp only [Wmatrix, ite_true, Xmatrix_diag_zero, add_zero]
  norm_num [adjointPotentialMatrix, Fin.sum_univ_succ, Matrix.mul_apply,
    modelHiggs_north_1, modelHiggs_north_2, modelHiggs_north_3, adMatrix, sigma, Fin.ext_iff]

theorem Wmatrix_wrong_sign_false : Wmatrix northVec (0,0) (0,0) ≠ -9 := by
  rw [Wmatrix_north_00]
  norm_num

/-- The source's real pairing restricted to the compact core, represented on
the full sphere with the open-upper round measure. Taubes II.2.8--10, pp15--16. -/
noncomputable def corePairing (xi eta : Core) : ℝ :=
  ∫ p : Sphere, ⟪xi.val p, eta.val p⟫_ℝ ∂area
theorem corePairing_integrable (xi eta : Core) :
    MeasureTheory.Integrable (fun p : Sphere => ⟪xi.val p, eta.val p⟫_ℝ) area := by
  exact ((core_continuous xi).inner (𝕜 := ℝ) (core_continuous eta)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
theorem corePairing_self (xi : Core) : corePairing xi xi = mass2 xi := by
  simp only [corePairing, mass2, real_inner_self_eq_norm_sq]
theorem corePairing_witness_pos : 0 < corePairing coreWitness coreWitness := by
  rw [corePairing_self]
  exact coreWitness_mass_pos

end KWKerRealSourceBindCore717
