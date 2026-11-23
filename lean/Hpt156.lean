import ClauseOne333
import S5Lean240
import Controls240

set_option autoImplicit false
noncomputable section
namespace KWGlueHpt156
open scoped ContDiff
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports MeasureTheory
open KWEnergyStepC3S5Lean240 KWEnergyStepC3Glue333
open KWE3RestrictK147Rev (KsetE restrictKE)
open KWE3JetCarrier121 (coreElement)

theorem packed_field_norm_sq (v : SliceCorrection) (z : SpatialPoint) :
    ‖KWA3OutputL2.pack (KWA3TransverseSymmetry.fieldValue (v.1 z) (v.2 z))‖ ^ 2 =
      ‖slotVec v z‖ ^ 2 := by
  rw [KWA3OutputL2.pack_norm_sq, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp [slotVec, sliceCoefficient, KWAlignedAugmentedSource.density,
    KWA3TransverseSymmetry.fieldValue, Fintype.sum_prod_type, Fin.sum_univ_succ]
  ring

theorem sigma_norm_sq (φ : SpatialPoint → ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    ‖sigmaPt (spatialGrad φ z) (v.1 z) (v.2 z)‖ ^ 2 = gradSq φ z * ‖slotVec v z‖ ^ 2 := by
  rw [KWEnergyStepC3S5Controls240.sigmaPt_norm_sq, packed_field_norm_sq]
  simp [spatialGrad, gradSq, Fin.sum_univ_succ]

theorem spatialGrad_continuous {φ : SpatialPoint → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (spatialGrad φ) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [spatialGrad] using (continuous_const : Continuous (fun _ : SpatialPoint => (0 : ℝ)))
  · simp only [spatialGrad, Fin.cases_succ]
    rw [spatial_coord_eq_fderiv φ hφ j]
    exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

theorem sigma_continuous_generic (g : SpatialPoint → Fin 4 → ℝ)
    (a b : SpatialPoint → Fin 4 → Fin 3 → ℝ)
    (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => sigmaPt (g z) (a z) (b z)) := by
  have hf : Continuous (fun z => KWA3TransverseSymmetry.fieldValue (a z) (b z)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun z => a z 0)
      exact (continuous_apply 0).comp ha
    · change Continuous (fun z => a z 1)
      exact (continuous_apply 1).comp ha
    · change Continuous (fun z => a z 2)
      exact (continuous_apply 2).comp ha
    · change Continuous (fun z => a z 3)
      exact (continuous_apply 3).comp ha
    · change Continuous (fun z => b z 0)
      exact (continuous_apply 0).comp hb
    · change Continuous (fun z => b z 1)
      exact (continuous_apply 1).comp hb
    · change Continuous (fun z => b z 2)
      exact (continuous_apply 2).comp hb
    · change Continuous (fun z => b z 3)
      exact (continuous_apply 3).comp hb
  have hm : Continuous (fun z => ∑ i : Fin 4, g z i •
      KWA3TransverseSymmetry.matrixAction (KWPrincipalSymbol.symbol i)
        (KWA3TransverseSymmetry.fieldValue (a z) (b z))) := by
    apply continuous_finset_sum
    intro i _
    apply ((continuous_apply i).comp hg).smul
    apply continuous_pi
    intro r
    apply continuous_pi
    intro k
    unfold KWA3TransverseSymmetry.matrixAction
    apply continuous_finset_sum
    intro c _
    exact continuous_const.mul ((continuous_apply k).comp ((continuous_apply c).comp hf))
  have hn : Continuous KWA3StaticTimeSplit.normalize := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_apply 7
    · exact continuous_apply 0
    · exact continuous_apply 1
    · exact continuous_apply 2
    · exact (continuous_apply 6).neg
    · exact continuous_apply 5
    · exact (continuous_apply 4).neg
    · exact continuous_apply 3
  unfold sigmaPt
  simp only [← KWA3OutputL2.packMap_apply]
  exact KWA3OutputL2.packMap.continuous.comp (hn.comp hm)

theorem sigma_continuous {φ : SpatialPoint → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {v : SliceCorrection} (hv : SliceCore v) :
    Continuous (fun z => sigmaPt (spatialGrad φ z) (v.1 z) (v.2 z)) :=
  sigma_continuous_generic _ _ _ (spatialGrad_continuous hφ)
    hv.1.continuous.fst hv.1.continuous.snd

theorem sigma_le (R : ℝ) {φ : SpatialPoint → ℝ}
    (hs : tsupport (spatialGrad φ) ⊆ KsetE R) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ z ∈ KsetE R, gradSq φ z ≤ C) (v : SliceCorrection) (z : SpatialPoint) :
    ‖sigmaPt (spatialGrad φ z) (v.1 z) (v.2 z)‖ ≤
      Real.sqrt C * ‖(KsetE R).indicator (slotVec v) z‖ := by
  have he : ‖sigmaPt (spatialGrad φ z) (v.1 z) (v.2 z)‖ = ‖gradTerm φ v z‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [sigma_norm_sq, gradTerm_norm_sq]
  rw [he]
  exact gradTerm_norm_le R hs hC0 hC v z

theorem sigma_memLp (R : ℝ) (hR : 0 ≤ R) {φ : SpatialPoint → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : tsupport (spatialGrad φ) ⊆ KsetE R)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ KsetE R, gradSq φ z ≤ C)
    {v : SliceCorrection} (hv : SliceCore v) :
    MemLp (fun z => sigmaPt (spatialGrad φ z) (v.1 z) (v.2 z)) 2 spatialMeasure := by
  apply ((memLp_slot_indicator R hR hv).const_smul (Real.sqrt C)).mono'
    (sigma_continuous hφ hv).aestronglyMeasurable
  exact Filter.Eventually.of_forall (sigma_le R hs hC0 hC v)

theorem cutoff_memLp (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R)
    {φ : SpatialPoint → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ z ∈ spatialH, |φ z| ≤ 1) (hs : tsupport (spatialGrad φ) ⊆ KsetE R)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ KsetE R, gradSq φ z ≤ C)
    {v : SliceCorrection} (hv : SliceCore v) (hm : MemLp (KWE3HExt146.Hpt d v) 2 spatialMeasure) :
    MemLp (KWE3HExt146.Hpt d (cutoffMul φ v)) 2 spatialMeasure := by
  have hmul : MemLp (fun z => φ z • KWE3HExt146.Hpt d v z) 2 spatialMeasure := by
    apply hm.mono (hφ.continuous.aestronglyMeasurable.smul hm.1)
    filter_upwards [ae_mem_spatialH] with z hz
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb z hz)
  have he : KWE3HExt146.Hpt d (cutoffMul φ v) =
      (fun z => φ z • KWE3HExt146.Hpt d v z) +
      (fun z => sigmaPt (spatialGrad φ z) (v.1 z) (v.2 z)) :=
    funext (s5Body d φ hφ v hv)
  rw [he]
  exact hmul.add (sigma_memLp R hR hφ hs hC0 hC hv)
end KWGlueHpt156
