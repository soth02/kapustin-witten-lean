import KerRealInwardFluxLimit966
import KerRealCubicalBulkLimit963
import KerRealCubicalGreenAssembly958
import KerRealFixedCutoffs934
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
noncomputable section
namespace KerRealCubicalEvaluation951

/-- A compactly supported test function has its topological support strictly inside one open
coordinate cube `(-R, R)^3` with `0 < R`; `R` depends only on `phi`. -/
theorem exists_outer_radius (phi : KerRealE1SymbolBridge924.Z → ℝ) (hc : HasCompactSupport phi) :
    ∃ R : ℝ, 0 < R ∧ ∀ q ∈ tsupport phi, ∀ j : Fin 3, -R < q j ∧ q j < R := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hc.isCompact.isBounded
  refine ⟨|C| + 1, by positivity, fun q hq j => ?_⟩
  have hcoord : |q j| ≤ C := by
    have hpi : ‖q j‖ ≤ ‖q‖ := norm_le_pi_norm q j
    rw [Real.norm_eq_abs] at hpi
    exact hpi.trans (hC q hq)
  have hstrict : |q j| < |C| + 1 := by
    have habs : C ≤ |C| := le_abs_self C
    linarith
  exact abs_lt.mp hstrict

/-- Accepted958's upper-minus-lower face flux is the sum over all faces of accepted964's
signed face flux (`true` = upper face with sign `+1`, `false` = lower face with sign `-1`). -/
theorem faceFlux_eq_sum_signed (phi : KerRealE1SymbolBridge924.Z → ℝ) (eps : ℝ) :
    KerRealCubicalGreenAssembly958.faceFlux phi eps =
      ∑ j : Fin 3, ∑ positive : Bool,
        KerRealIntegratedFaceGreen964.faceFlux phi eps j positive := by
  unfold KerRealCubicalGreenAssembly958.faceFlux KerRealIntegratedFaceGreen964.faceFlux
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [KerRealFaceGreenExpansion962.sign, KerRealCubicalFaceScaling958.faceCube,
    ↓reduceIte, Bool.false_eq_true, one_mul, neg_one_mul]
  ring

theorem newtonian_test_evaluation
    (phi : KerRealE1SymbolBridge924.Z → ℝ)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) :
    -(∫ q : KerRealE1SymbolBridge924.Z,
      KerRealPuncturedKernel933.newtonian q *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q
      ∂(volume : Measure KerRealE1SymbolBridge924.Z)) = phi 0 := by
  obtain ⟨R, hR, hsupp⟩ := exists_outer_radius phi hc
  have hbulk := (KerRealCubicalBulkLimit963.punctured_cube_bulk_limit phi hphi hc R hR
    (fun q hq => hsupp q hq)).2.2
  have hface := KerRealInwardFluxLimit966.inward_six_face_limit phi hphi hc
  have hshell : Filter.Tendsto (fun eps : ℝ =>
      ∫ q in KerRealCubicalShellPartition955.shell R eps,
        KerRealPuncturedKernel933.newtonian q *
          KerRealNewtonianTestIntegrability944.scalarLaplacian phi q
          ∂(volume : Measure KerRealE1SymbolBridge924.Z))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-phi (0 : KerRealE1SymbolBridge924.Z))) := by
    refine hface.congr' ?_
    have hlt : Set.Iio R ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      nhdsWithin_le_nhds (Iio_mem_nhds hR)
    filter_upwards [self_mem_nhdsWithin, hlt] with eps heps hepsR
    rw [(KerRealCubicalGreenAssembly958.punctured_cube_green phi hphi hc R eps heps hepsR
      hsupp).2, faceFlux_eq_sum_signed]
  have hvalue := tendsto_nhds_unique hbulk hshell
  rw [hvalue, neg_neg]

end KerRealCubicalEvaluation951
