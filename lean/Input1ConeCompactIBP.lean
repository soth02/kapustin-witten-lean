import Input1ConeWeakLift
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 Filter Set MeasureTheory
open scoped Topology ContDiff
namespace Input1ConeWeakLift

/-- The local solution may be singular outside the support of the test. -/
theorem compact_ibp (φ : Space → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (u : Space → V) (hu : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ u x) (v : Space) :
    (∫ x in tsupport φ, (fderiv ℝ φ x v) • u x) =
      -(∫ x in tsupport φ, φ x • fderiv ℝ u x v) := by
  let G : Space → V := fun x => φ x • u x
  have hGc : HasCompactSupport G := hc.smul_right
  have hGS : tsupport G ⊆ tsupport φ := tsupport_smul_subset_left _ _
  have hG : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact hφ.contDiffAt.smul (hu x hx)
    · apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
      exact not_mem_tsupport_iff_eventuallyEq.mp (fun h => hx (hGS h))
  have hdG : Continuous (fun x => fderiv ℝ G x v) :=
    (hG.continuous_fderiv (by simp)).clm_apply continuous_const
  have hder : Integrable (fun x => fderiv ℝ G x v) volume :=
    hdG.integrable_of_hasCompactSupport (hGc.fderiv_apply ℝ v)
  have hz : (∫ x : Space, fderiv ℝ G x v) = 0 := by
    have hz' := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
      (f := fun _ : Space => (1 : ℝ)) (g := G) (v := v) (by simp)
      (by simpa using hder) (by simpa using hG.continuous.integrable_of_hasCompactSupport hGc)
      (differentiable_const _) (hG.differentiable (by simp))
    simpa using hz'
  have hsint : (∫ x in tsupport φ, fderiv ℝ G x v) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact hz
    · intro x hx
      rw [fderiv_of_not_mem_tsupport ℝ (fun h => hx (hGS h))]
      rfl
  have ucont : ContinuousOn u (tsupport φ) :=
    fun x hx => (hu x hx).continuousAt.continuousWithinAt
  have ducont : ContinuousOn (fun x => fderiv ℝ u x v) (tsupport φ) := by
    intro x hx
    exact (((hu x hx).fderiv_right (m := 0) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have h1 : IntegrableOn (fun x => (fderiv ℝ φ x v) • u x) (tsupport φ) volume :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.smul
    ucont).integrableOn_compact hc
  have h2 : IntegrableOn (fun x => φ x • fderiv ℝ u x v) (tsupport φ) volume :=
    (hφ.continuous.continuousOn.smul ducont).integrableOn_compact hc
  have he : (∫ x in tsupport φ, fderiv ℝ G x v) =
      (∫ x in tsupport φ, (fderiv ℝ φ x v) • u x) +
      (∫ x in tsupport φ, φ x • fderiv ℝ u x v) := by
    rw [← integral_add h1 h2]
    apply setIntegral_congr_fun (isClosed_tsupport φ).measurableSet
    intro x hx
    change fderiv ℝ G x v = _
    rw [show fderiv ℝ G x = _ from ((hφ.differentiable (by simp) x).hasFDerivAt.smul
      ((hu x hx).differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [add_comm]
  exact eq_neg_of_add_eq_zero_left (he.symm.trans hsint)

end Input1ConeWeakLift
#print axioms Input1ConeWeakLift.compact_ibp
