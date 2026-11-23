import KerRealLocalGreenCurrent888
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory
open scoped ContDiff Topology ENNReal
namespace CompactCurrentCalculus890

theorem coord_eq_fderiv (g : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hg : DifferentiableAt ℝ g z) :
    spatialCoordDeriv g z j = fderiv ℝ g z (Pi.single j 1) := by
  have hg' : HasFDerivAt g (fderiv ℝ g z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hg.hasFDerivAt
  exact (hg'.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))).deriv

theorem cutoff_mul_smooth (eta g : SpatialPoint → ℝ)
    (heta : ContDiff ℝ (∞ : WithTop ℕ∞) eta)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (hh : tsupport eta ⊆ spatialH) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => eta z * g z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport eta
  · exact heta.contDiffAt.mul
      (hg.contDiffAt (KerRealNestedOperatorCompletion880.spatialH_open.mem_nhds (hh hz)))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hz] with q hq
    simp only [Pi.zero_apply] at hq
    simp [hq]

theorem coord_smooth (g : SpatialPoint → ℝ)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv g z j) spatialH := by
  have hfd := hg.fderiv_of_isOpen KerRealNestedOperatorCompletion880.spatialH_open
    (m := (∞ : WithTop ℕ∞)) (by simp)
  apply (hfd.clm_apply (contDiffOn_const (c := (Pi.single j 1 : SpatialPoint)))).congr
  intro z hz
  exact (coord_eq_fderiv g z j
    ((hg.contDiffAt (KerRealNestedOperatorCompletion880.spatialH_open.mem_nhds hz)).differentiableAt
      (by simp)))

theorem compact_derivative_integral (g : SpatialPoint → ℝ)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (hc : HasCompactSupport g)
    (j : Fin 3) :
    Integrable (fun z => fderiv ℝ g z (Pi.single j 1)) volume ∧
    (∫ z, fderiv ℝ g z (Pi.single j 1)) = 0 := by
  have hd : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => fderiv ℝ g z (Pi.single j 1)) :=
    (hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)).clm_apply contDiff_const
  have hi : Integrable (fun z => fderiv ℝ g z (Pi.single j 1)) volume :=
    hd.continuous.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (Pi.single j 1))
  refine ⟨hi, ?_⟩
  have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure SpatialPoint)) (f := fun _ : SpatialPoint => (1 : ℝ))
    (g := g) (v := Pi.single j 1)
    (by simpa using (integrable_zero SpatialPoint ℝ volume))
    (by simpa using hi)
    (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (differentiable_const _) (hg.differentiable (by simp))
  simpa using H

end CompactCurrentCalculus890
