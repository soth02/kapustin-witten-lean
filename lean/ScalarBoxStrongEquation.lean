import ScalarBoxWeakLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory KWCoordinateLaplacian KWRLap453 KWEJoin467 KWMinimumTarget KWDataExist212
open scoped Topology ContDiff
namespace KWScalarBox

private theorem compact_integrable {g φ : Point → ℝ} (hc : HasCompactSupport φ)
    (hg : ContinuousOn g (tsupport φ)) (hoff : ∀ p ∉ tsupport φ, g p = 0) : Integrable g := by
  apply (integrableOn_iff_integrable_of_support_subset _).mp (hg.integrableOn_compact hc)
  intro x hx
  by_contra hn
  exact hx (hoff x hn)

theorem classical_of_weak {u : Point → ℝ} (hu : ContDiffOn ℝ 2 u scalarHalfSpace)
    (hweak : WeakEquation u) : ∀ p ∈ scalarHalfSpace, KWEJoin467.residual u p = 0 := by
  have ho := isOpen_scalarHalfSpace
  have hL : ContinuousOn (classicalLap u) scalarHalfSpace := by
    intro x hx
    have hux := hu.contDiffAt (ho.mem_nhds hx)
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hux.fderiv_right (by norm_num)
    have h0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u)) x := h1.fderiv_right (by norm_num)
    have hsec (v : Point) : ContinuousAt (second v u) x :=
      ((h0.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := v))).continuousAt
    exact (((hsec _).add (hsec _)).add (hsec _)).continuousWithinAt
  have hr : ContinuousOn (KWEJoin467.residual u) scalarHalfSpace :=
    hL.add (coefficient_smooth.continuousOn.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hu.continuousOn)))
  have htest (φ : Point → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ scalarHalfSpace) : (∫ x, φ x • KWEJoin467.residual u x) = 0 := by
    have hφ2 := hφ.of_le two_le_infty
    have hA : Integrable (weakIntegrand u φ) :=
      compact_integrable hc (((hu.continuousOn.mono hs).mul (lap_cont hφ2).continuousOn).add
        (((coefficient_smooth.continuousOn.mono hs).mul
          (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hu.continuousOn.mono hs)))).mul
            hφ.continuous.continuousOn)) (fun _ hp => weak_zero_off hp u)
    have hB : Integrable (fun x => φ x * KWEJoin467.residual u x) :=
      compact_integrable hc (hφ.continuous.continuousOn.mul (hr.mono hs))
        (fun _ hp => by simp [image_eq_zero_of_nmem_tsupport hp])
    have hgreen := green_zero (K := scalarHalfSpace) (by rwa [ho.interior_eq]) hφ2 hc (by rwa [ho.interior_eq])
    have hsame : (fun x => weakIntegrand u φ x - φ x * KWEJoin467.residual u x) =
        fun x => u x * classicalLap φ x - φ x * classicalLap u x := by
      funext x
      unfold weakIntegrand KWEJoin467.residual
      ring
    rw [← hsame,integral_sub hA hB,hweak φ hφ2 hc hs,zero_sub,neg_eq_zero] at hgreen
    simpa only [smul_eq_mul] using hgreen
  have hae := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hr.locallyIntegrableOn (μ := volume) ho.measurableSet) htest
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr hae) ho hr continuousOn_const

/-- Even the identically zero field fails the actual inhomogeneous weak equation. -/
theorem zero_fails_weak : ¬ WeakEquation (fun _ => 0) := by
  intro h
  have e := classical_of_weak contDiffOn_const h (0,0,1) (by show (0:ℝ)<1; norm_num)
  norm_num [KWEJoin467.residual,classicalLap,coefficient_eq] at e

end KWScalarBox
