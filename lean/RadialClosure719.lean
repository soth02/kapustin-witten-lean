import RadialDefinitions718
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
noncomputable section
namespace KWKerRealRadialClose719
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Set Filter
open scoped ContDiff Topology

/-- A local differential expression inherits the input's compact source support.
The only smoothness obligation is on that support, hence away from y=0 and R=0. -/
theorem test_of_local {f g : Field} (hf : IsRadialTest f)
    (hz : ∀ q, q ∉ tsupport f → g q = 0)
    (hs : ∀ q ∈ tsupport f, ContDiffAt ℝ ∞ g q) : IsRadialTest g := by
  have hsub : tsupport g ⊆ tsupport f := by
    apply closure_minimal _ (isClosed_tsupport f)
    intro q hq
    by_contra h
    exact hq (hz q h)
  refine ⟨contDiff_iff_contDiffAt.mpr ?_, hf.2.1.mono' ?_, hsub.trans hf.2.2⟩
  · intro q
    by_cases hq : q ∈ tsupport f
    · exact hs q hq
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      exact not_mem_tsupport_iff_eventuallyEq.mp (fun h => hq (hsub h))
  · exact subset_trans subset_closure hsub

theorem support_point_ne_zero {f : Field} (hf : IsRadialTest f)
    {q : Space} (hq : q ∈ tsupport f) : q ≠ 0 := by
  intro hz
  have hp := hf.2.2 hq
  rw [hz] at hp
  exact source_no_origin hp

theorem invR_closed {f : Field} (hf : IsRadialTest f) : IsRadialTest (invR f) := by
  apply test_of_local hf
  · intro q hq
    have hfq : f q = 0 := by
      by_contra hn
      exact hq (subset_closure hn)
    simp only [invR, hfq, smul_zero]
  · intro q hq
    exact ((contDiffAt_norm ℝ (support_point_ne_zero hf hq)).inv
      (norm_ne_zero_iff.mpr (support_point_ne_zero hf hq))).smul hf.1.contDiffAt

theorem dR2_closed {f : Field} (hf : IsRadialTest f) : IsRadialTest (dR2 f) := by
  apply test_of_local hf
  · intro q hq
    simp only [dR2, fderiv_of_not_mem_tsupport ℝ hq, ContinuousLinearMap.zero_apply]
  · intro q hq
    have hi : ContDiffAt ℝ ∞ (fun x : Space => ‖x‖⁻¹) q :=
      (contDiffAt_norm ℝ (support_point_ne_zero hf hq)).inv
        (norm_ne_zero_iff.mpr (support_point_ne_zero hf hq))
    exact (hf.1.fderiv_right (by simp)).contDiffAt.clm_apply (hi.smul contDiffAt_id)

noncomputable def invRTest (f : RadialTest) : RadialTest := ⟨invR f.val, invR_closed f.property⟩
noncomputable def dRTest (f : RadialTest) : RadialTest := ⟨dR2 f.val, dR2_closed f.property⟩

theorem invRTest_witness : IsRadialTest (invR radialTestWitness.val) :=
  invR_closed radialTestWitness.property
theorem dRTest_witness : IsRadialTest (dR2 radialTestWitness.val) :=
  dR2_closed radialTestWitness.property

end KWKerRealRadialClose719
