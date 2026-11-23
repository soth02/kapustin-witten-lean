import KerRealCubicalShellPartition955
import KerRealNewtonianTestIntegrability944
import Mathlib.MeasureTheory.Integral.DominatedConvergence
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section
namespace KerRealCubicalBulkLimit963
abbrev Z := KerRealE1SymbolBridge924.Z

/-- Literal cubes `Icc (fun _ => -s) (fun _ => s)` are measurable for every real `s`. -/
theorem measurableSet_cube (s : ℝ) :
    MeasurableSet (KerRealCubicalShellPartition955.cube s) := by
  unfold KerRealCubicalShellPartition955.cube
  exact measurableSet_Icc

/-- Shells `cube R \ cube eps` are measurable for every real `R, eps`. -/
theorem measurableSet_shell (R eps : ℝ) :
    MeasurableSet (KerRealCubicalShellPartition955.shell R eps) :=
  (measurableSet_cube R).diff (measurableSet_cube eps)

/-- Totalized kernel at the origin: `(4 * π * 0)⁻¹ = 0`. -/
theorem newtonian_zero : KerRealPuncturedKernel933.newtonian (0 : Z) = 0 := by
  simp [KerRealPuncturedKernel933.newtonian, KerRealPuncturedKernel933.radius,
    KerRealPuncturedKernel933.radiusSq]

/-- Pointwise convergence of the shell indicators along the full positive filter, for any
`g` vanishing at the origin and outside `cube R`. A point `q ≠ 0` of `cube R` has a coordinate
with `0 < |q j|`, and lies in every shell with `eps < |q j|`. -/
theorem indicator_shell_tendsto (g : Z → ℝ) (R : ℝ) (h0 : g 0 = 0)
    (hout : ∀ q : Z, q ∉ KerRealCubicalShellPartition955.cube R → g q = 0) (q : Z) :
    Tendsto (fun eps : ℝ => (KerRealCubicalShellPartition955.shell R eps).indicator g q)
      (nhdsWithin 0 (Ioi 0)) (nhds (g q)) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun eps => ?_)
    show g 0 = (KerRealCubicalShellPartition955.shell R eps).indicator g 0
    by_cases hm : (0 : Z) ∈ KerRealCubicalShellPartition955.shell R eps
    · rw [indicator_of_mem hm]
    · rw [indicator_of_not_mem hm, h0]
  by_cases hqR : q ∈ KerRealCubicalShellPartition955.cube R
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hq0
    have hpos : 0 < |q j| := abs_pos.mpr hj
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with eps heps
    have hnot : q ∉ KerRealCubicalShellPartition955.cube eps := by
      intro hc
      have h1 : |q j| ≤ eps :=
        abs_le.mpr ((KerRealCubicalShellPartition955.mem_cube_iff eps q).mp hc j)
      exact absurd heps.2 (not_lt.mpr h1)
    have hmem : q ∈ KerRealCubicalShellPartition955.shell R eps := ⟨hqR, hnot⟩
    show g q = (KerRealCubicalShellPartition955.shell R eps).indicator g q
    rw [indicator_of_mem hmem]
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun eps => ?_)
    have hnm : q ∉ KerRealCubicalShellPartition955.shell R eps := fun h => hqR h.1
    show g q = (KerRealCubicalShellPartition955.shell R eps).indicator g q
    rw [indicator_of_not_mem hnm, hout q hqR]

/-- The cube-excision dominated convergence mechanism: one integrable majorant `‖g‖`,
chosen before `eps`, along the full positive filter `𝓝[>] 0`. -/
theorem shell_integral_tendsto (g : Z → ℝ) (R : ℝ) (hg : Integrable g (volume : Measure Z))
    (h0 : g 0 = 0)
    (hout : ∀ q : Z, q ∉ KerRealCubicalShellPartition955.cube R → g q = 0) :
    Tendsto (fun eps : ℝ => ∫ q in KerRealCubicalShellPartition955.shell R eps, g q
      ∂(volume : Measure Z)) (nhdsWithin 0 (Ioi 0)) (nhds (∫ q : Z, g q ∂(volume : Measure Z))) := by
  have key : Tendsto (fun eps : ℝ => ∫ q : Z,
      (KerRealCubicalShellPartition955.shell R eps).indicator g q ∂(volume : Measure Z))
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ q : Z, g q ∂(volume : Measure Z))) :=
    tendsto_integral_filter_of_dominated_convergence (fun q => ‖g q‖)
      (Eventually.of_forall fun eps => hg.aestronglyMeasurable.indicator (measurableSet_shell R eps))
      (Eventually.of_forall fun eps => Eventually.of_forall fun q => norm_indicator_le_norm_self g q)
      hg.norm
      (Eventually.of_forall fun q => indicator_shell_tendsto g R h0 hout q)
  exact key.congr fun eps => integral_indicator (measurableSet_shell R eps)

theorem punctured_cube_bulk_limit
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (R : ℝ) (hR : 0 < R)
    (hSupport : tsupport phi ⊆ {q : Z | ∀ j : Fin 3, -R < q j ∧ q j < R}) :
    Integrable (fun q : Z => KerRealPuncturedKernel933.newtonian q *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q) (volume : Measure Z) ∧
    (∀ eps : ℝ, 0 < eps → IntegrableOn
      (fun q : Z => KerRealPuncturedKernel933.newtonian q *
        KerRealNewtonianTestIntegrability944.scalarLaplacian phi q)
      (KerRealCubicalShellPartition955.shell R eps) (volume : Measure Z)) ∧
    Tendsto (fun eps : ℝ => ∫ q in KerRealCubicalShellPartition955.shell R eps,
      KerRealPuncturedKernel933.newtonian q *
        KerRealNewtonianTestIntegrability944.scalarLaplacian phi q ∂(volume : Measure Z))
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ q : Z, KerRealPuncturedKernel933.newtonian q *
        KerRealNewtonianTestIntegrability944.scalarLaplacian phi q ∂(volume : Measure Z))) := by
  have hI := KerRealNewtonianTestIntegrability944.newtonian_laplacian_test_integrable phi hphi hc
  refine ⟨hI, fun eps _ => hI.integrableOn, ?_⟩
  refine shell_integral_tendsto _ R hI (by simp only [newtonian_zero, zero_mul]) ?_
  intro q hqR
  have hnt : q ∉ tsupport phi := by
    intro ht
    apply hqR
    rw [KerRealCubicalShellPartition955.mem_cube_iff]
    intro j
    exact ⟨(hSupport ht j).1.le, (hSupport ht j).2.le⟩
  show KerRealPuncturedKernel933.newtonian q *
    KerRealNewtonianTestIntegrability944.scalarLaplacian phi q = 0
  rw [KerRealNewtonianTestIntegrability944.scalarLaplacian_zero_off_tsupport hphi hnt, mul_zero]

end KerRealCubicalBulkLimit963
