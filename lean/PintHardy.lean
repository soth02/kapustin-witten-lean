import A3SliceEnergy
import LeafOGauge134

set_option autoImplicit false
noncomputable section
namespace KWPintHardy
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure MeasureTheory Set

/-- Literal Hardy slots of the spatial E3 density. Division is Lean's total division. -/
noncomputable def Hv (v : SliceCorrection) (z : SpatialPoint) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 3,
    ((v.1 z i k / z 2)^2 + (v.2 z i k / z 2)^2)

/-- Identical to the explicit U3 gradient sum; no sibling import is used. -/
noncomputable def Gv (v : SliceCorrection) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 4, ∑ k : Fin 3,
    ((spatialCoordDeriv (fun q => v.1 q i k) z j)^2 +
     (spatialCoordDeriv (fun q => v.2 q i k) z j)^2)

/-- Exact target statement is fixed before the algebraic decomposition. -/
noncomputable def HardyAtHeight : Prop :=
  ∀ (v : SliceCorrection) (hv : SliceCore v) (h : ℝ) (hh : 0 < h),
    tsupport (sliceValue v) ⊆ {z | h / 2 < z 2} →
    Integrable (Hv v) spatialMeasure ∧
    (∫ z, Hv v z ∂spatialMeasure) ≤
      (2 / h)^2 * ∫ z, KWLeafO112.valueDensity v z ∂spatialMeasure

theorem density_split (v : SliceCorrection) (z : SpatialPoint) :
    KWA3SliceEnergy.spatialDensity v z = Gv v z + Hv v z := by
  have hg : Gv v z = ∑ i : Fin 4, ∑ k : Fin 3, ∑ j : Fin 3,
      ((spatialCoordDeriv (fun q => v.1 q i k) z j)^2 +
       (spatialCoordDeriv (fun q => v.2 q i k) z j)^2) := by
    unfold Gv
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    exact Finset.sum_comm
  rw [hg]
  simp only [KWA3SliceEnergy.spatialDensity, KWA3SliceEnergy.fieldSpatialDensity,
    Hv, Finset.sum_add_distrib]
  ring

theorem valueDensity_integrable (v : SliceCorrection) (hv : SliceCore v) :
    Integrable (KWLeafO112.valueDensity v) spatialMeasure :=
  KWLeafO134.vD_int v hv

theorem Hv_nonneg (v : SliceCorrection) (z : SpatialPoint) : 0 ≤ Hv v z := by
  unfold Hv
  positivity

theorem Hv_zero_off_support (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (sliceValue v)) : Hv v z = 0 := by
  have h0 : sliceValue v z = 0 := image_eq_zero_of_nmem_tsupport hz
  have h1 : v.1 z = 0 := congrArg Prod.fst h0
  have h2 : v.2 z = 0 := congrArg Prod.snd h0
  simp [Hv, h1, h2]

/-- A scalar estimate, with no field, compact support, measure or integral target. -/
theorem scalar_hardy (c h y : ℝ) (hh : 0 < h) (hy : h / 2 < y) :
    (c / y)^2 ≤ (2 / h)^2 * c^2 := by
  have hy0 : 0 < y := lt_trans (half_pos hh) hy
  have hb : 1 / y ≤ 2 / h := by
    apply (div_le_div_iff₀ hy0 hh).mpr
    linarith
  have hsq : (1 / y)^2 ≤ (2 / h)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hb
  calc
    (c / y)^2 = c^2 * (1 / y)^2 := by ring
    _ ≤ c^2 * (2 / h)^2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
    _ = (2 / h)^2 * c^2 := by ring

theorem hardy_pointwise (v : SliceCorrection) (h : ℝ) (hh : 0 < h)
    (hsupp : tsupport (sliceValue v) ⊆ {z | h / 2 < z 2}) (z : SpatialPoint) :
    Hv v z ≤ (2 / h)^2 * KWLeafO112.valueDensity v z := by
  by_cases hz : z ∈ tsupport (sliceValue v)
  · have hy : h / 2 < z 2 := hsupp hz
    unfold Hv KWLeafO112.valueDensity
    simp only [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply Finset.sum_le_sum
    intro k hk
    simpa only [mul_add] using
      add_le_add (scalar_hardy (v.1 z i k) h (z 2) hh hy)
        (scalar_hardy (v.2 z i k) h (z 2) hh hy)
  · rw [Hv_zero_off_support v z hz]
    exact mul_nonneg (sq_nonneg _) (KWLeafO134.vD_nonneg v z)

theorem Hv_measurable (v : SliceCorrection) (hv : SliceCore v) : Measurable (Hv v) := by
  unfold Hv
  apply Finset.measurable_sum
  intro i hi
  apply Finset.measurable_sum
  intro k hk
  exact (((KWLeafO134.comp1 v hv i k).continuous.measurable.div
    (measurable_pi_apply 2)).pow_const 2).add
    (((KWLeafO134.comp2 v hv i k).continuous.measurable.div
    (measurable_pi_apply 2)).pow_const 2)

theorem hardy_bound (v : SliceCorrection) (hv : SliceCore v) (h : ℝ) (hh : 0 < h)
    (hsupp : tsupport (sliceValue v) ⊆ {z | h / 2 < z 2}) :
    Integrable (Hv v) spatialMeasure ∧
    (∫ z, Hv v z ∂spatialMeasure) ≤
      (2 / h)^2 * ∫ z, KWLeafO112.valueDensity v z ∂spatialMeasure := by
  have hi : Integrable (fun z => (2 / h)^2 * KWLeafO112.valueDensity v z)
      spatialMeasure := (valueDensity_integrable v hv).const_mul _
  have hHv : Integrable (Hv v) spatialMeasure :=
    hi.mono' (Hv_measurable v hv).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Hv_nonneg v z)]
        exact hardy_pointwise v h hh hsupp z)
  refine ⟨hHv, ?_⟩
  calc
    (∫ z, Hv v z ∂spatialMeasure) ≤
        ∫ z, (2 / h)^2 * KWLeafO112.valueDensity v z ∂spatialMeasure :=
      integral_mono hHv hi (hardy_pointwise v h hh hsupp)
    _ = (2 / h)^2 * ∫ z, KWLeafO112.valueDensity v z ∂spatialMeasure :=
      integral_const_mul _ _

theorem hardyAtHeight_proved : HardyAtHeight := hardy_bound
end KWPintHardy
