import RestrictK147

/-! Reviewer bridge (review of job 147).  The 086 compact set is K = {r ≤ 2R+1} ∩ cl X with the EUCLIDEAN
radius r = (|z|²+y²)^{1/2} (work/parallel-kw/compact-leaf-b-written-086/PROOF.md:15, 69), while the producer's
`Kset ρ = closedBall 0 (2ρ+1)` uses the sup norm of `SpatialPoint = Fin 3 → ℝ` (a cube).  This module builds R
for the Euclidean K from the producer's general `restrictLin`, with the same two rows, and records K_E ⊆ Kset. -/

set_option autoImplicit false
noncomputable section
namespace KWE3RestrictK147Rev

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWRegularityImports KWE3JetCarrier121 KWE3RestrictK147 MeasureTheory Set Filter Metric

/-- 086's K: Euclidean radius `r = √(z₀² + z₁² + z₂²) ≤ 2ρ+1` (y = z 2). -/
noncomputable def KsetE (ρ : ℝ) : Set SpatialPoint :=
  {z | Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ≤ 2 * ρ + 1}

theorem KsetE_measurable (ρ : ℝ) : MeasurableSet (KsetE ρ) :=
  measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

theorem abs_y_le_r (z : SpatialPoint) : |z 2| ≤ Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)])

theorem KsetE_height (ρ : ℝ) : ∀ z ∈ KsetE ρ, |z 2| ≤ 2 * ρ + 1 :=
  fun z hz => (abs_y_le_r z).trans hz

theorem KsetE_sub_Kset (ρ : ℝ) : KsetE ρ ⊆ Kset ρ := by
  intro z hz
  show z ∈ closedBall 0 (2 * ρ + 1)
  rw [mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg ((Real.sqrt_nonneg _).trans hz)).2 (fun i => ?_)
  rw [Real.norm_eq_abs]
  refine le_trans ?_ hz
  fin_cases i
  · show |z 0| ≤ _
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (z 1), sq_nonneg (z 2)])
  · show |z 1| ≤ _
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (z 0), sq_nonneg (z 2)])
  · exact abs_y_le_r z

/-- R for the Euclidean K of 086. -/
noncomputable def restrictKE (ρ : ℝ) (hρ : 0 ≤ ρ) :
    E3 →L[ℝ] Lp SlotValue 2 (spatialMeasure.restrict (KsetE ρ)) :=
  LinearMap.mkContinuous (restrictLin (KsetE_measurable ρ) (KsetE_height ρ)) (2 * ρ + 1)
    (restrictLin_bound (KsetE_measurable ρ) (KsetE_height ρ) (by linarith))

theorem restrictKE_measure (ρ : ℝ) :
    spatialMeasure.restrict (KsetE ρ) = volume.restrict (KsetE ρ ∩ spatialH) := by
  unfold spatialMeasure
  exact Measure.restrict_restrict (KsetE_measurable ρ)

theorem restrictKE_spec (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ (v : SliceCorrection) (hv : SliceCore v),
      (restrictKE ρ hρ (coreElement v hv) : SpatialPoint → SlotValue)
        =ᵐ[spatialMeasure.restrict (KsetE ρ)]
          fun z => (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => sliceCoefficient v z i)) ∧
    ‖restrictKE ρ hρ‖ ≤ 2 * ρ + 1 :=
  ⟨fun v hv => restrictLin_coreElement (KsetE_measurable ρ) (KsetE_height ρ) v hv,
    LinearMap.mkContinuous_norm_le _ (by linarith) _⟩

end KWE3RestrictK147Rev

#print axioms KWE3RestrictK147Rev.restrictKE_spec
#print axioms KWE3RestrictK147Rev.KsetE_sub_Kset
#print axioms KWE3RestrictK147Rev.restrictKE_measure
