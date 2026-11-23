import E3JetCarrier121
import Mathlib.MeasureTheory.Function.L2Space

/-! # Contract C3 RESTRICT-K (review 109 SCOPE.md §3 item 3), job 147

`R : E3 →L[ℝ] Lp (EuclideanSpace ℝ Slot) 2 (spatialMeasure.restrict K)`, `K = {r ≤ 2ρ+1}`
(`ρ` is the 086 radius `R`; renamed to avoid the clash with the operator name), built from the
accepted 121 realization `realize X = y • hardyPart X`.  Since `spatialMeasure = volume.restrict X`
(X = {0 < z 2}), `spatialMeasure.restrict K = volume.restrict (K ∩ X)` (`restrictMeasure_eq`).

Rows: agreement `R (coreElement v hv) =ᵐ v|_K` against `realize_coreElement`; norm `‖R‖ ≤ 2ρ+1`.
The bound comes from `|y| ≤ ‖z‖ ≤ 2ρ+1` on K and `‖hardyProj‖ ≤ 1`. -/

set_option autoImplicit false
noncomputable section
namespace KWE3RestrictK147

open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy KWCSliceJets
open KWRegularityImports KWE3JetCarrier121 MeasureTheory Set Filter Metric
open scoped ENNReal

/-- The value space of R: the 24 real slot coefficients. -/
abbrev SlotValue := EuclideanSpace ℝ Slot

/-- `K = {r ≤ 2ρ+1}`, `r = ‖z‖` on `SpatialPoint`. -/
noncomputable def Kset (ρ : ℝ) : Set SpatialPoint := closedBall 0 (2 * ρ + 1)

theorem Kset_measurable (ρ : ℝ) : MeasurableSet (Kset ρ) := measurableSet_closedBall

theorem Kset_height (ρ : ℝ) : ∀ z ∈ Kset ρ, |z 2| ≤ 2 * ρ + 1 := by
  intro z hz
  have h1 : ‖z‖ ≤ 2 * ρ + 1 := by simpa [Kset] using hz
  have h2 : ‖z 2‖ ≤ ‖z‖ := norm_le_pi_norm z 2
  rw [Real.norm_eq_abs] at h2
  linarith

/-- `spatialMeasure.restrict K` is Lebesgue measure restricted to `K ∩ X`. -/
theorem restrictMeasure_eq (ρ : ℝ) :
    spatialMeasure.restrict (Kset ρ) = volume.restrict (Kset ρ ∩ spatialH) := by
  unfold spatialMeasure
  exact Measure.restrict_restrict (Kset_measurable ρ)

/-- The Hardy-slot projection is a contraction. -/
theorem hardyProj_norm_le (x : SliceJetValue) : ‖hardyProj x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  have hl : ∑ i : Slot, ‖(hardyProj x) i‖ ^ 2 = ∑ i : Slot, ‖x (0, i)‖ ^ 2 := rfl
  have hr : ∑ j : Fin 4 × Slot, ‖x j‖ ^ 2 = ∑ c : Fin 4, ∑ i : Slot, ‖x (c, i)‖ ^ 2 :=
    Fintype.sum_prod_type _
  rw [hl, hr]
  exact Finset.single_le_sum (f := fun c : Fin 4 => ∑ i : Slot, ‖x (c, i)‖ ^ 2)
    (fun c _ => Finset.sum_nonneg (fun i _ => sq_nonneg _)) (Finset.mem_univ 0)

theorem hardyProj_opNorm_le : ‖hardyProj‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul]; exact hardyProj_norm_le x)

theorem hardyPart_norm_le (X : E3) : ‖hardyPart (X : SliceJetL2)‖ ≤ ‖X‖ := by
  calc ‖hardyPart (X : SliceJetL2)‖ ≤ ‖hardyPart‖ * ‖(X : SliceJetL2)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖(X : SliceJetL2)‖ := by
        gcongr
        exact (ContinuousLinearMap.norm_compLpL_le hardyProj).trans hardyProj_opNorm_le
    _ = ‖X‖ := by rw [one_mul]; rfl

/-! ## General restriction: any measurable K on which `|y| ≤ c` -/

section general
variable {K : Set SpatialPoint} (hK : MeasurableSet K) {c : ℝ} (hKc : ∀ z ∈ K, |z 2| ≤ c)
include hKc

theorem realize_norm_le (X : E3) {z : SpatialPoint} (hz : z ∈ K) :
    ‖realize X z‖ ≤ c * ‖hardyPart (X : SliceJetL2) z‖ := by
  simp only [realize, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hKc z hz) (norm_nonneg _)

include hK

theorem realize_memLp_restrict (X : E3) : MemLp (realize X) 2 (spatialMeasure.restrict K) := by
  have hm : AEStronglyMeasurable (realize X) spatialMeasure :=
    (continuous_apply (2 : Fin 3)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable (hardyPart (X : SliceJetL2)))
  exact ((Lp.memLp (hardyPart (X : SliceJetL2))).restrict K).of_le_mul (c := c) hm.restrict
    (by filter_upwards [ae_restrict_mem hK] with z hz using realize_norm_le hKc X hz)

/-- The restriction as a linear map `E3 → L2(μ|K)`. -/
noncomputable def restrictLin : E3 →ₗ[ℝ] Lp SlotValue 2 (spatialMeasure.restrict K) where
  toFun X := (realize_memLp_restrict hK hKc X).toLp _
  map_add' X Y := by
    apply Lp.ext
    filter_upwards [(realize_memLp_restrict hK hKc (X + Y)).coeFn_toLp,
      (realize_memLp_restrict hK hKc X).coeFn_toLp, (realize_memLp_restrict hK hKc Y).coeFn_toLp,
      Lp.coeFn_add ((realize_memLp_restrict hK hKc X).toLp _)
        ((realize_memLp_restrict hK hKc Y).toLp _),
      ae_restrict_of_ae (realize_add X Y)] with z h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply]
  map_smul' a X := by
    apply Lp.ext
    filter_upwards [(realize_memLp_restrict hK hKc (a • X)).coeFn_toLp,
      (realize_memLp_restrict hK hKc X).coeFn_toLp,
      Lp.coeFn_smul a ((realize_memLp_restrict hK hKc X).toLp _),
      ae_restrict_of_ae (realize_smul a X)] with z h1 h2 h3 h4
    rw [RingHom.id_apply, h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply]

theorem restrictLin_bound (hc : 0 ≤ c) (X : E3) : ‖restrictLin hK hKc X‖ ≤ c * ‖X‖ := by
  set g := ((Lp.memLp (hardyPart (X : SliceJetL2))).restrict K).toLp _ with hg
  have h1 : ‖restrictLin hK hKc X‖ ≤ c * ‖g‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(realize_memLp_restrict hK hKc X).coeFn_toLp,
      ((Lp.memLp (hardyPart (X : SliceJetL2))).restrict K).coeFn_toLp,
      ae_restrict_mem hK] with z hz1 hz2 hz
    show ‖((realize_memLp_restrict hK hKc X).toLp _ : SpatialPoint → SlotValue) z‖ ≤ _
    rw [hz1, hg, hz2]
    exact realize_norm_le hKc X hz
  have h2 : ‖g‖ ≤ ‖hardyPart (X : SliceJetL2)‖ := by
    rw [hg, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  calc ‖restrictLin hK hKc X‖ ≤ c * ‖g‖ := h1
    _ ≤ c * ‖X‖ := mul_le_mul_of_nonneg_left (h2.trans (hardyPart_norm_le X)) hc

theorem restrictLin_coreElement (v : SliceCorrection) (hv : SliceCore v) :
    (restrictLin hK hKc (coreElement v hv) : SpatialPoint → SlotValue)
      =ᵐ[spatialMeasure.restrict K]
        fun z => (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => sliceCoefficient v z i) := by
  filter_upwards [(realize_memLp_restrict hK hKc (coreElement v hv)).coeFn_toLp,
    ae_restrict_of_ae (realize_coreElement v hv)] with z h1 h2
  exact h1.trans h2

end general

/-! ## C3: K = {r ≤ 2ρ+1} -/

/-- **R**: the restriction `E3 →L[ℝ] L2(K ∩ X)`. -/
noncomputable def restrictK (ρ : ℝ) (hρ : 0 ≤ ρ) :
    E3 →L[ℝ] Lp SlotValue 2 (spatialMeasure.restrict (Kset ρ)) :=
  LinearMap.mkContinuous (restrictLin (Kset_measurable ρ) (Kset_height ρ)) (2 * ρ + 1)
    (restrictLin_bound (Kset_measurable ρ) (Kset_height ρ) (by linarith))

/-- **C3 RESTRICT-K** (both rows): agreement with the literal field on K for every SliceCore
field, and `‖R‖ ≤ 2ρ+1`. -/
theorem restrictK_spec (ρ : ℝ) (hρ : 0 ≤ ρ) :
    (∀ (v : SliceCorrection) (hv : SliceCore v),
      (restrictK ρ hρ (coreElement v hv) : SpatialPoint → SlotValue)
        =ᵐ[spatialMeasure.restrict (Kset ρ)]
          fun z => (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => sliceCoefficient v z i)) ∧
    ‖restrictK ρ hρ‖ ≤ 2 * ρ + 1 :=
  ⟨fun v hv => restrictLin_coreElement (Kset_measurable ρ) (Kset_height ρ) v hv,
    LinearMap.mkContinuous_norm_le _ (by linarith) _⟩

end KWE3RestrictK147

#print axioms KWE3RestrictK147.restrictK_spec
#print axioms KWE3RestrictK147.restrictMeasure_eq
#print axioms KWE3RestrictK147.hardyProj_norm_le
