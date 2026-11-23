import Input1UpperGraphGeometry1547
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
namespace Input1UpperAreaL11549
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

noncomputable def planar (q : Space) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0, q 1]
noncomputable def coneDomain : Set Space :=
  {q | planar q ∈ B ∧ 0 < q 2 ∧ q 2 < 1}
noncomputable def coneMap (q : Space) : Space := q 2 • graphVec (planar q)

theorem graphVec_norm (z : E) (hz : z ∈ B) : ‖graphVec z‖ = 1 := by
  exact mem_sphere_zero_iff_norm.mp (graphVec_mem_sphere z hz)

theorem coneMap_norm (q : Space) (hq : q ∈ coneDomain) : ‖coneMap q‖ = q 2 := by
  rw [coneMap, norm_smul, graphVec_norm (planar q) hq.1,
    Real.norm_eq_abs, abs_of_pos hq.2.1, mul_one]

theorem cone_injective : Set.InjOn coneMap coneDomain := by
  intro q hq r hr h
  have hrad : q 2 = r 2 := by
    rw [← coneMap_norm q hq, ← coneMap_norm r hr, h]
  have hg : graphVec (planar q) = graphVec (planar r) := by
    have hs : q 2 • graphVec (planar q) = q 2 • graphVec (planar r) := by
      simpa only [coneMap, ← hrad] using h
    exact (smul_right_injective Space (ne_of_gt hq.2.1)) hs
  ext i
  fin_cases i
  · simpa [graphVec, planar, coordVec] using congrArg (fun v : Space => v 0) hg
  · simpa [graphVec, planar, coordVec] using congrArg (fun v : Space => v 1) hg
  · exact hrad
end Input1UpperAreaL11549
