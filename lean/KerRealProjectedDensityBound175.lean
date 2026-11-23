import KerRealTypeIINormSplit804

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealProjectedDensityBound175
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KerRealProjectionAlgebra800

theorem value_norm_sq (x : FieldValue) :
    ‖x‖ ^ 2 = ∑ t : Fin 2, ∑ i : Fin 4, ∑ k : Fin 3, (x (t,i,k))^2 := by
  simpa [Fintype.sum_prod_type, Real.norm_eq_abs, sq_abs] using
    (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 × Fin 4 × Fin 3 => ℝ) x)

theorem density_jet (w : Field) (z : SpatialPoint) (hw : DifferentiableAt ℝ w z) :
    KWA3SliceEnergy.spatialDensity (decode w) z =
      (∑ j : Fin 3, ‖firstJet w z j‖^2) + ‖(z 2)⁻¹ • w z‖^2 := by
  simp only [value_norm_sq, PiLp.smul_apply, smul_eq_mul,
    KWA3SliceEnergy.spatialDensity, KWA3SliceEnergy.fieldSpatialDensity, decode,
    firstJet_component w z _ hw, Fin.sum_univ_two, Finset.sum_add_distrib,
    mul_pow, div_pow, div_eq_mul_inv]
  simp [Fin.sum_univ_succ] <;> ring

theorem clm_sq (L : FieldValue →L[ℝ] FieldValue) (x : FieldValue) :
    ‖L x‖^2 ≤ ‖L‖^2 * ‖x‖^2 := by
  have h := L.le_opNorm x
  have h' := mul_self_le_mul_self (norm_nonneg (L x)) h
  nlinarith [h']

theorem proj_density_le175 (s : Fin 5) (w : Field) (z : SpatialPoint)
    (hz : z ∈ spatialH) (hw : DifferentiableAt ℝ w z) :
    KWA3SliceEnergy.spatialDensity (decode (proj s w)) z ≤
      ‖KerRealProjectionAlgebra800.projCLM s‖ ^ 2 *
        KWA3SliceEnergy.spatialDensity (decode w) z := by
  have hp : DifferentiableAt ℝ (proj s w) z :=
    (projCLM s).differentiableAt.comp z hw
  rw [density_jet _ _ hp, density_jet _ _ hw]
  have hd : (∑ j : Fin 3, ‖firstJet (proj s w) z j‖^2) ≤
      ‖projCLM s‖^2 * ∑ j : Fin 3, ‖firstJet w z j‖^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [firstJet_proj s w z j hw]
    exact clm_sq (projCLM s) _
  have hv : ‖(z 2)⁻¹ • proj s w z‖^2 ≤
      ‖projCLM s‖^2 * ‖(z 2)⁻¹ • w z‖^2 := by
    simpa only [map_smul, projCLM_apply, proj] using
      clm_sq (projCLM s) ((z 2)⁻¹ • w z)
  nlinarith [hd, hv]

end KerRealProjectedDensityBound175
