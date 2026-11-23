import Input1CollarLimit
import Input1StepAProjection
import Input1SameClass
set_option autoImplicit false
open MeasureTheory Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 Input1UpperGraphGeometry1547 Input1StepAProjection
open scoped ENNReal ContDiff
namespace Input1ProjectedHardy

noncomputable def projectedCone (lambda : ℝ) (H : E → V) (x : Space) : V :=
  P27 (Input1SameClass.cone lambda H x)

theorem smooth (lambda : ℝ) (H : E → V)
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2}) :
    ContDiffOn ℝ ∞ (projectedCone lambda H) {x : Space | 0 < x 2} :=
  P27.contDiff.comp_contDiffOn hs

theorem trace (lambda : ℝ) (H : E → V) (p : Sphere) :
    projectedCone lambda H p.val = P27 (frame (-1) p.val (H (diskCoordinates p))) := by
  have hnorm : ‖p.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using p.property
  simp only [projectedCone, Input1SameClass.cone, hnorm, Real.one_rpow, inv_one, one_smul,
    diskCoordinates]

/-- Both real integrals needed by the cutoff limit are finite for the original
completed vector and its very same disk representative. -/
theorem integrable_trace (lambda : ℝ) (z : SourceHS735) (f0 : Sphere → V)
    (hf : MemLp f0 2 area) (hclass : hf.toLp f0 = sourceInclusion735 z)
    (H : E → V) (hae : ∀ᵐ p ∂area, f0 p = H (diskCoordinates p))
    (hs : ContDiffOn ℝ ∞ (Input1SameClass.cone lambda H) {x : Space | 0 < x 2}) :
    Integrable (fun p : Sphere => ‖projectedCone lambda H p.val‖^2) area ∧
    Integrable (fun p : Sphere => ‖(tau p)⁻¹ • projectedCone lambda H p.val‖^2) area := by
  let g := fun p : Sphere => projectedCone lambda H p.val
  have cg : ContinuousOn g upper := (smooth lambda H hs).continuousOn.comp
    continuous_subtype_val.continuousOn (fun _ hp => hp)
  have mg : AEStronglyMeasurable g area := cg.aestronglyMeasurable upper_open.measurableSet
  have sqle (p : Sphere) : ‖g p‖ ^ 2 ≤ ‖H (diskCoordinates p)‖ ^ 2 := by
    dsimp [g]
    rw [trace]
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_P27_le _) 2).trans_eq
      (Input1FrameEnergy039.Uinv_norm_sq p _)
  have mass : Integrable (fun p => ‖g p‖ ^ 2) area := by
    apply ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf).mono'
      (mg.norm.pow 2)
    filter_upwards [hae] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hp]
    exact sqle p
  refine ⟨mass, ⟨((continuous_tau.measurable.inv.aestronglyMeasurable.smul mg).norm.pow 2), ?_⟩⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p => sq_nonneg _)).mpr
  apply lt_of_le_of_lt _ (show ENNReal.ofReal (4*‖z‖^2) < ⊤ from ENNReal.ofReal_lt_top)
  apply le_trans _ (Input1HardySlot072Consumer.hardy_framed z f0 hf hclass H hae)
  apply lintegral_mono
  intro p
  apply ENNReal.ofReal_le_ofReal
  dsimp only [g]
  rw [trace, ← map_smul]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_P27_le _) 2

end Input1ProjectedHardy
#print axioms Input1ProjectedHardy.integrable_trace
