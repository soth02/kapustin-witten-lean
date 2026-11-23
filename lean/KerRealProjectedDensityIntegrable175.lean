import KerRealProjectedDensityBound175
import KerRealTypeIIKernelLifts897
import ProjectionFibre776

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealProjectedDensity175
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open MeasureTheory
open scoped ContDiff

/-! Card KERNEL-P-PROJECTED-SECTOR-ENERGY-INTEGRATED-THE-S-Lean (planner unit kernel/189/E1b).

Step 1 re-derives the pointwise sector bound inline from the two accepted listed children
`KerRealProjectedDensityBound175.density_jet` and `.clm_sq` plus the accepted 804 lemma
`KerRealProjectionAlgebra800.firstJet_proj` (the parent `proj_density_le175` is not cited).
Step 2 integrates it: domination by `‖projCLM s‖² · spatialDensity v`, a.e. on
`spatialMeasure = volume.restrict spatialH`, and measurability from continuity on `spatialH`. -/

/-- The original slice energy density is pointwise nonnegative (sum of squares). -/
private theorem spatialDensity_nonneg_e1b (u : SliceCorrection) (z : SpatialPoint) :
    0 ≤ KWA3SliceEnergy.spatialDensity u z := by
  unfold KWA3SliceEnergy.spatialDensity KWA3SliceEnergy.fieldSpatialDensity
  apply add_nonneg <;>
  · apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro k _
    exact add_nonneg (Finset.sum_nonneg (fun a _ => sq_nonneg _)) (sq_nonneg _)

/-- Step 1 (inline pointwise bound; same composition as the 1596 source lines 30-49,
re-stated here from the listed children only). -/
private theorem proj_density_le_e1b (s : Fin 5) (w : Field) (z : SpatialPoint)
    (hw : DifferentiableAt ℝ w z) :
    KWA3SliceEnergy.spatialDensity (decode (proj s w)) z ≤
      ‖KerRealProjectionAlgebra800.projCLM s‖ ^ 2 *
        KWA3SliceEnergy.spatialDensity (decode w) z := by
  have hp : DifferentiableAt ℝ (proj s w) z :=
    (KerRealProjectionAlgebra800.projCLM s).differentiableAt.comp z hw
  rw [KerRealProjectedDensityBound175.density_jet _ _ hp,
    KerRealProjectedDensityBound175.density_jet _ _ hw]
  have hd : (∑ j : Fin 3, ‖KerRealProjectionAlgebra800.firstJet (proj s w) z j‖ ^ 2) ≤
      ‖KerRealProjectionAlgebra800.projCLM s‖ ^ 2 *
        ∑ j : Fin 3, ‖KerRealProjectionAlgebra800.firstJet w z j‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [KerRealProjectionAlgebra800.firstJet_proj s w z j hw]
    exact KerRealProjectedDensityBound175.clm_sq (KerRealProjectionAlgebra800.projCLM s) _
  have hv : ‖(z 2)⁻¹ • proj s w z‖ ^ 2 ≤
      ‖KerRealProjectionAlgebra800.projCLM s‖ ^ 2 * ‖(z 2)⁻¹ • w z‖ ^ 2 := by
    simpa only [map_smul, KerRealProjectionAlgebra800.projCLM_apply, proj] using
      KerRealProjectedDensityBound175.clm_sq (KerRealProjectionAlgebra800.projCLM s)
        ((z 2)⁻¹ • w z)
  nlinarith [hd, hv]

/-- The coordinate line derivative is the Fréchet derivative on the coordinate vector. -/
private theorem firstJet_eq_fderiv_e1b (f : Field) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    KerRealProjectionAlgebra800.firstJet f z j = fderiv ℝ f z (Pi.single j 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (Function.update z j (z j)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))).deriv

private theorem one_le_infty_e1b : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)

/-- Differentiability at each point of the open half-space. -/
private theorem diffAt_e1b (w : Field) (hw : ContDiffOn ℝ (∞ : WithTop ℕ∞) w spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) : DifferentiableAt ℝ w z :=
  (hw.differentiableOn one_le_infty_e1b).differentiableAt
    (KerRealProjectionAlgebra800.openH.mem_nhds hz)

/-- The projected density is continuous on `spatialH` for a field smooth on `spatialH`. -/
private theorem proj_density_continuousOn_e1b (s : Fin 5) (w : Field)
    (hw : ContDiffOn ℝ (∞ : WithTop ℕ∞) w spatialH) :
    ContinuousOn (fun z => KWA3SliceEnergy.spatialDensity (decode (proj s w)) z) spatialH := by
  have hfd : ContinuousOn (fderiv ℝ w) spatialH :=
    hw.continuousOn_fderiv_of_isOpen KerRealProjectionAlgebra800.openH one_le_infty_e1b
  have hwc : ContinuousOn w spatialH := hw.continuousOn
  have hinv : ContinuousOn (fun z : SpatialPoint => (z 2)⁻¹) spatialH :=
    (continuous_apply 2).continuousOn.inv₀ (fun z hz => (show (0 : ℝ) < z 2 from hz).ne')
  have hG : ContinuousOn (fun z : SpatialPoint =>
      (∑ j : Fin 3,
        ‖KerRealProjectionAlgebra800.projCLM s (fderiv ℝ w z (Pi.single j 1))‖ ^ 2) +
        ‖(z 2)⁻¹ • KerRealProjectionAlgebra800.projCLM s (w z)‖ ^ 2) spatialH := by
    apply ContinuousOn.add
    · apply continuousOn_finset_sum
      intro j _
      exact ((KerRealProjectionAlgebra800.projCLM s).continuous.comp_continuousOn
        (hfd.clm_apply continuousOn_const)).norm.pow 2
    · exact (hinv.smul ((KerRealProjectionAlgebra800.projCLM s).continuous.comp_continuousOn
        hwc)).norm.pow 2
  refine hG.congr ?_
  intro z hz
  have hwz : DifferentiableAt ℝ w z := diffAt_e1b w hw z hz
  have hp : DifferentiableAt ℝ (proj s w) z :=
    (KerRealProjectionAlgebra800.projCLM s).differentiableAt.comp z hwz
  simp only []
  rw [KerRealProjectedDensityBound175.density_jet _ _ hp]
  have hsum : (∑ j : Fin 3, ‖KerRealProjectionAlgebra800.firstJet (proj s w) z j‖ ^ 2) =
      ∑ j : Fin 3,
        ‖KerRealProjectionAlgebra800.projCLM s (fderiv ℝ w z (Pi.single j 1))‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [KerRealProjectionAlgebra800.firstJet_proj s w z j hwz, firstJet_eq_fderiv_e1b w z j hwz,
      ← KerRealProjectionAlgebra800.projCLM_apply]
  rw [hsum]
  rfl

/-- Card target (exact frozen telescope of STATEMENT.lean). -/
theorem proj_density_integrable175 (s : Fin 5) (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure) :
    Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj s (value v))) z)
      spatialMeasure := by
  have hw : ContDiffOn ℝ (∞ : WithTop ℕ∞) (value v) spatialH :=
    KerRealTypeIIKernelLifts897.value_smoothOn v hv
  have hmeas : MeasurableSet spatialH := KerRealProjectionAlgebra800.openH.measurableSet
  have hae : AEStronglyMeasurable
      (fun z => KWA3SliceEnergy.spatialDensity (decode (proj s (value v))) z)
      spatialMeasure := by
    unfold spatialMeasure
    exact (proj_density_continuousOn_e1b s (value v) hw).aestronglyMeasurable hmeas
  refine (hE.const_mul (‖KerRealProjectionAlgebra800.projCLM s‖ ^ 2)).mono' hae ?_
  have hmem : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH := by
    unfold spatialMeasure
    exact ae_restrict_mem hmeas
  filter_upwards [hmem] with z hz
  have hle := proj_density_le_e1b s (value v) z (diffAt_e1b (value v) hw z hz)
  rw [KerRealProjectionFibre776.decode_value] at hle
  rw [Real.norm_eq_abs, abs_of_nonneg (spatialDensity_nonneg_e1b _ z)]
  exact hle

end KerRealProjectedDensity175
