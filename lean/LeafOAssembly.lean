/-
compact-leaf-o-repair-lean-117: IBP primitive on the half-space measure and the conditional O1 assembly.
`leafO1_of_divergence` derives the frozen `LeafO1Statement` from (a) the actual divergence identity
(the product-rule/mixed-partial link of `cert_ineq` to actual fields, named hypothesis) and
(b) integrability of `H0Density` on `spatialMeasure` (named hypothesis).
-/
import LeafOCert
import A3SliceMeasure

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
namespace KWLeafO117

open MeasureTheory Set Filter Topology
open KWA3StaticSlices KWA3SliceCore KWStaticKWAlgebra KWAngularOperator KWAngularCarrier KWValueCarrier KWCSliceJets
open KWA3SliceEnergy KWA3SliceMeasure KWLeafO112 KWLeafO112Review
open scoped ContDiff

theorem sD_eq_fderiv (f : SpatialPoint → ℝ) (hf : Differentiable ℝ f) (j : Fin 3) (z : SpatialPoint) :
    spatialCoordDeriv f z j = fderiv ℝ f z (Pi.single j 1) := by
  have hl : HasDerivAt (fun t : ℝ => Function.update z j t) (Pi.single j 1) (z j) := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = j
    · subst hi; simpa using hasDerivAt_id' (z i)
    · simpa [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const (z j) (z i)
  exact ((hf z).hasFDerivAt.comp_hasDerivAt_of_eq (z j) hl (by simp)).deriv

theorem sD_continuous (W : SpatialPoint → ℝ) (hW : ContDiff ℝ (∞ : WithTop ℕ∞) W) (j : Fin 3) :
    Continuous (fun z => spatialCoordDeriv W z j) := by
  have hd : Differentiable ℝ W := hW.differentiable (by simp)
  simp_rw [sD_eq_fderiv W hd j]
  exact (hW.continuous_fderiv (by simp)).clm_apply continuous_const

theorem sD_compact (W : SpatialPoint → ℝ) (hW : ContDiff ℝ (∞ : WithTop ℕ∞) W) (hc : HasCompactSupport W)
    (j : Fin 3) : HasCompactSupport (fun z => spatialCoordDeriv W z j) := by
  have hd : Differentiable ℝ W := hW.differentiable (by simp)
  simp_rw [sD_eq_fderiv W hd j]
  exact hc.fderiv_apply ℝ (Pi.single j 1)

/-- `∫_{ℝ³} ∂_j W = 0` for smooth compactly supported `W`. -/
theorem integral_sD_eq_zero (W : SpatialPoint → ℝ) (hW : ContDiff ℝ (∞ : WithTop ℕ∞) W)
    (hc : HasCompactSupport W) (j : Fin 3) : ∫ z, spatialCoordDeriv W z j = 0 := by
  have hd : Differentiable ℝ W := hW.differentiable (by simp)
  have h1 : Integrable (fun z : SpatialPoint => fderiv ℝ (fun _ => (1 : ℝ)) z (Pi.single j 1) * W z) := by
    simp
  have h2 : Integrable (fun z : SpatialPoint => (fun _ => (1 : ℝ)) z * fderiv ℝ W z (Pi.single j 1)) := by
    simp only [one_mul]
    exact ((hW.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (Pi.single j 1))
  have h3 : Integrable (fun z : SpatialPoint => (fun _ => (1 : ℝ)) z * W z) := by
    simp only [one_mul]; exact hW.continuous.integrable_of_hasCompactSupport hc
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3 (differentiable_const 1) hd
  simp only [one_mul, fderiv_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
    integral_zero, neg_zero] at key
  simp_rw [sD_eq_fderiv W hd j]
  exact key

theorem measurableSet_spatialH : MeasurableSet spatialH :=
  (isOpen_lt continuous_const (continuous_apply 2)).measurableSet

theorem sD_zero_off (W : SpatialPoint → ℝ) (hW : ContDiff ℝ (∞ : WithTop ℕ∞) W) (j : Fin 3)
    (z : SpatialPoint) (hz : z ∉ tsupport W) : spatialCoordDeriv W z j = 0 := by
  have hd : Differentiable ℝ W := hW.differentiable (by simp)
  rw [sD_eq_fderiv W hd j, (not_mem_tsupport_iff_eventuallyEq.mp hz).fderiv_eq]
  simp

/-- IBP primitive on the half-space measure: `∫_H ∂_j W = 0` when `tsupport W ⊆ H`. -/
theorem integral_sD_spatial_eq_zero (W : SpatialPoint → ℝ) (hW : ContDiff ℝ (∞ : WithTop ℕ∞) W)
    (hc : HasCompactSupport W) (hH : tsupport W ⊆ spatialH) (j : Fin 3) :
    ∫ z, spatialCoordDeriv W z j ∂spatialMeasure = 0 := by
  unfold spatialMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => sD_zero_off W hW j z (fun h => hz (hH h)))]
  exact integral_sD_eq_zero W hW hc j

/-- Pointwise O1 on actual fields, from the certificate and the R1 links (no hypotheses). -/
theorem pointwise_O1 (v : SliceCorrection) (z : SpatialPoint) :
    spatialDensity v z ≤ 5 * H0Density v z
      - (5 * divG (flatV (valueAt v z)) (flatV (derivAt v z 0)) (flatV (derivAt v z 1)) (flatV (derivAt v z 2))
            0 0 0 (1 / z 2)
        + 2 * divH (flatV (valueAt v z)) (flatV (derivAt v z 2)) (1 / z 2)) := by
  have h := cert_ineq (flatV (valueAt v z)) (flatV (derivAt v z 0)) (flatV (derivAt v z 1))
    (flatV (derivAt v z 2)) 0 0 0 (1 / z 2)
  unfold H0Vec at h
  rw [H0Density_flat, H0Flat_eq, spatialDensity_flat]
  linarith

/-- Conditional (O1): the frozen `LeafO1Statement` from the actual divergence identity and `H0Density`
integrability, both named. -/
theorem leafO1_of_divergence
    (hdiv : ∀ v : SliceCorrection, SliceCore v → ∃ W : Fin 3 → SpatialPoint → ℝ,
      (∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (W j) ∧ HasCompactSupport (W j) ∧ tsupport (W j) ⊆ spatialH) ∧
      ∀ z ∈ spatialH, ∑ j, spatialCoordDeriv (W j) z j =
        5 * divG (flatV (valueAt v z)) (flatV (derivAt v z 0)) (flatV (derivAt v z 1)) (flatV (derivAt v z 2))
            0 0 0 (1 / z 2)
          + 2 * divH (flatV (valueAt v z)) (flatV (derivAt v z 2)) (1 / z 2))
    (hint : ∀ v : SliceCorrection, SliceCore v → Integrable (H0Density v) spatialMeasure) :
    LeafO1Statement := by
  intro v hv
  obtain ⟨W, hW, hid⟩ := hdiv v hv
  have hWi : ∀ j, Integrable (fun z => spatialCoordDeriv (W j) z j) spatialMeasure := fun j =>
    ((sD_continuous (W j) (hW j).1 j).integrable_of_hasCompactSupport
      (sD_compact (W j) (hW j).1 (hW j).2.1 j)).mono_measure Measure.restrict_le_self
  have hsum : Integrable (fun z => ∑ j, spatialCoordDeriv (W j) z j) spatialMeasure :=
    integrable_finset_sum _ (fun j _ => hWi j)
  have hg : Integrable (fun z => 5 * H0Density v z - ∑ j, spatialCoordDeriv (W j) z j) spatialMeasure :=
    ((hint v hv).const_mul 5).sub hsum
  have hpt : ∀ᵐ z ∂spatialMeasure, spatialDensity v z ≤ 5 * H0Density v z - ∑ j, spatialCoordDeriv (W j) z j := by
    unfold spatialMeasure
    refine (ae_restrict_iff' measurableSet_spatialH).mpr (Eventually.of_forall (fun z hz => ?_))
    rw [hid z hz]
    exact pointwise_O1 v z
  have hnn : 0 ≤ᵐ[spatialMeasure] spatialDensity v := Eventually.of_forall (spatialDensity_nonneg v)
  calc (∫ z, spatialDensity v z ∂spatialMeasure)
      ≤ ∫ z, (5 * H0Density v z - ∑ j, spatialCoordDeriv (W j) z j) ∂spatialMeasure :=
        integral_mono_of_nonneg hnn hg hpt
    _ = 5 * ∫ z, H0Density v z ∂spatialMeasure := by
        rw [integral_sub ((hint v hv).const_mul 5) hsum, integral_mul_left,
          integral_finset_sum _ (fun j _ => hWi j)]
        simp [integral_sD_spatial_eq_zero (W _) (hW _).1 (hW _).2.1 (hW _).2.2]

end KWLeafO117

#print axioms KWLeafO117.integral_sD_eq_zero
#print axioms KWLeafO117.integral_sD_spatial_eq_zero
#print axioms KWLeafO117.pointwise_O1
#print axioms KWLeafO117.leafO1_of_divergence
