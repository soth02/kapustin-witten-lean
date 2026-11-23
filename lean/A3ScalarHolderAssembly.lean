import A3ActualScalarSchauder
import A3ScalarHessianTransport
import A3HeightHolder
import A3InitialHolderData

noncomputable section
namespace KWA3ScalarHolderAssembly
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarResidualInput KWA3ScalarRescaleDefs KWA3ScalarRescaledJets
open KWA3ScalarSchauder KWA3ActualScalarSchauder KWA3ScalarHessianTransport
open KWA3HolderSpace KWA3HeightHolder KWA3InitialHolderData Set Metric
open KWA3ScalarForcingHolder (scalarBall)

theorem transverse_zero (p : Point) : transversePoint p (p 3) 0 = p := by
  ext i
  fin_cases i <;> simp [transversePoint]

theorem height_square_power (h beta : ℝ) (hh : 0 < h) :
    h^beta = h^2*h^(beta-2) := by
  rw [←Real.rpow_two,←Real.rpow_add hh]
  congr 1
  ring

/-- The physical canonical Hessian has a uniform height-scale modulus on
every compact ordinary window. Time dependence is handled by exact slice
identities; no three-dimensional estimate is misread as a four-dimensional one. -/
theorem compact_hessian_holder (d : Data) (beta : ℝ) (hb : 0 ≤ beta)
    (hI : KWPackagedScalarImport.I0 d beta) (hSch : ClassicalScalarSchauder)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    ∃ eta : ℝ, 0 < eta ∧ eta ≤ 1 ∧
      WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (hessianError d) := by
  obtain ⟨C,hC,eta,heta,heta1,hest⟩ := compact_rescaled_hessian d beta hb hI hSch K hK ho
  have hzero : (0 : Spatial) ∈ innerScalarBall := by simp [innerScalarBall]
  have hout : innerScalarBall ⊆ scalarBall := ball_subset_ball (by norm_num)
  have hvalue : ∀p∈heightWindow K eta, ‖hessianError d p‖ ≤ C*(p 3)^(beta-2) := by
    intro p hp
    obtain ⟨hreg,hval,_hdiff⟩ := hest p hp.1 hp.2.1 hp.2.2
    have hv := hval 0 hzero
    rw [rescaled_hessian_field d hI.base.smooth p 0 (hreg 0 (hout hzero)),
      transverse_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hv
    apply (mul_le_mul_left (sq_pos_of_pos hp.2.1)).mp
    simpa only [height_square_power _ beta hp.2.1,mul_left_comm,mul_assoc] using hv
  have hraw : ∀p∈heightWindow K eta, ∀q∈heightWindow K eta,
      dist p q < p 3/16 →
      ‖hessianError d p-hessianError d q‖ ≤
        C*(p 3)^(beta-2)*(dist p q/p 3)^(1/3:ℝ) := by
    intro p hp q _hq hpq
    obtain ⟨hreg,_hval,hdiff⟩ := hest p hp.1 hp.2.1 hp.2.2
    let z := normalizedDisplacement p q
    have hzbound : ‖z‖ ≤ dist p q/p 3 := displacement_norm p q hp.2.1
    have hz : z ∈ innerScalarBall := by
      apply (mem_ball_zero_iff).mpr
      exact hzbound.trans_lt ((div_lt_iff₀ hp.2.1).mpr (by linarith [hp.2.1]))
    have hsz := hessianError_spatial_eq d (transversePoint p (p 3) z) q
      (transverse_displacement p q hp.2.1.ne')
    have hv := hdiff 0 hzero z hz
    rw [rescaled_hessian_field d hI.base.smooth p 0 (hreg 0 (hout hzero)),
      rescaled_hessian_field d hI.base.smooth p z (hreg z (hout hz)),
      transverse_zero,hsz,←smul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _),dist_zero_left] at hv
    have hpw : ‖z‖^(1/3:ℝ) ≤ (dist p q/p 3)^(1/3:ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hzbound (by norm_num)
    have hv' := hv.trans (mul_le_mul_of_nonneg_left hpw
      (mul_nonneg hC (Real.rpow_nonneg hp.2.1.le beta)))
    apply (mul_le_mul_left (sq_pos_of_pos hp.2.1)).mp
    simpa only [height_square_power _ beta hp.2.1,mul_left_comm,mul_assoc] using hv'
  refine ⟨eta,heta,heta1,?_⟩
  exact weightedHolder_of_raw (heightWindow_height K eta heta1)
    (beta-2) (1/3) C C (by norm_num) (by norm_num) hC hC
    (hessianError d) hvalue hraw

end KWA3ScalarHolderAssembly
