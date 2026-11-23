import KerRealCompactCurrentIntegral890
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWTargetApproximation MeasureTheory Filter Set
open KerRealCovariantSquareCompletion882 KerRealLocalGreenCurrent888
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealTypeICompactGreenCompletion893

theorem weighted_integrable (eta g : SpatialPoint → ℝ)
    (heta : ContDiff ℝ (∞ : WithTop ℕ∞) eta)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (hc : HasCompactSupport eta) (hh : tsupport eta ⊆ spatialH) :
    Integrable (fun z => (eta z)^2 * g z) spatialMeasure := by
  have hs : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => (eta z)^2 * g z) := by
    simpa only [pow_two, mul_assoc] using
      CompactCurrentCalculus890.cutoff_mul_smooth eta (fun z => eta z * g z)
        heta (heta.contDiffOn.mul hg) hh
  have hcomp : HasCompactSupport (fun z => (eta z)^2 * g z) := by
    apply hc.mono'
    intro z hz
    exact subset_tsupport eta (fun he => hz (by simp [he]))
  exact (hs.continuous.integrable_of_hasCompactSupport hcomp).restrict

theorem cov_energy_integrable (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (eta : SpatialPoint → ℝ) (heta : ContDiff ℝ (∞ : WithTop ℕ∞) eta)
    (hc : HasCompactSupport eta) (hh : tsupport eta ⊆ spatialH) :
    Integrable (fun z => (eta z)^2 *
      (∑ j : Fin 3, ‖covD d j (proj 0 f) z‖^2)) spatialMeasure := by
  apply weighted_integrable eta _ heta _ hc hh
  apply ContDiffOn.sum
  intro j hj
  have h : ContDiffOn ℝ (∞ : WithTop ℕ∞) (covD d j (proj 0 f)) spatialH :=
    (contDiffOn_piLp (2 : ENNReal)).mpr
      (covD_component_smooth d hs (proj 0 f) (proj0_smooth f hf) j)
  exact h.norm_sq ℝ

theorem cutoff_error_integrable (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (eta : SpatialPoint → ℝ) (heta : ContDiff ℝ (∞ : WithTop ℕ∞) eta)
    (hc : HasCompactSupport eta) (hh : tsupport eta ⊆ spatialH) :
    Integrable (cutoffError eta f) spatialMeasure := by
  have hnorm := (proj0_smooth f hf).norm_sq ℝ
  have hj (j : Fin 3) : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => (spatialCoordDeriv eta z j)^2 * ‖proj 0 f z‖^2) spatialH :=
    ((CompactCurrentCalculus890.coord_smooth eta heta.contDiffOn j).pow 2).mul hnorm
  have hdiff : ContDiffOn ℝ (∞ : WithTop ℕ∞) (cutoffError eta f) spatialH := by
    change ContDiffOn ℝ _ (fun z =>
      (∑ j : Fin 3, (spatialCoordDeriv eta z j)^2) * ‖proj 0 f z‖^2) spatialH
    simp_rw [Finset.sum_mul]
    exact ContDiffOn.sum (fun j _ => hj j)
  have hglobal : ContDiff ℝ (∞ : WithTop ℕ∞) (cutoffError eta f) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport eta
    · exact hdiff.contDiffAt (KerRealNestedOperatorCompletion880.spatialH_open.mem_nhds (hh hz))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      have he := not_mem_tsupport_iff_eventuallyEq.mp hz
      filter_upwards [he.eventually_nhds] with q hq
      have hder (j : Fin 3) : spatialCoordDeriv eta q j = 0 := by
        rw [CompactCurrentCalculus890.coord_eq_fderiv eta q j
          (heta.differentiable (by simp) q)]
        have hq' : eta =ᶠ[𝓝 q] (0 : SpatialPoint → ℝ) := hq
        have H := hq'.fderiv_eq (𝕜 := ℝ)
        simpa using congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (Pi.single j 1)) H
      simp [cutoffError, hder]
  have hcomp : HasCompactSupport (cutoffError eta f) := by
    classical
    apply hc.mono'
    intro z hz
    apply Classical.byContradiction
    intro h
    have hd (j : Fin 3) : spatialCoordDeriv eta z j = 0 := by
      rw [CompactCurrentCalculus890.coord_eq_fderiv eta z j
        (heta.differentiable (by simp) z), fderiv_of_not_mem_tsupport ℝ h]
      simp
    exact hz (by simp [cutoffError, hd])
  exact (hglobal.continuous.integrable_of_hasCompactSupport hcomp).restrict

end KerRealTypeICompactGreenCompletion893
