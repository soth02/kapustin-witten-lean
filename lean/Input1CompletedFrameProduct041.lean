import Input1CompletedFrame039
import Input1FrameCorrectionTest041
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 KWKerRealISpec721
open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CompletedFrameProduct041

theorem pointwise_product (xi eta : Core) (j : Fin 3) (p : Sphere) :
    (inner (nablaS (UinvCore xi) p j) (eta.val p) : ℝ) =
      (inner (nablaS xi p j) ((UCore eta).val p) : ℝ) +
        (inner (xi.val p) ((Input1FrameCorrectionTest041.correctionCore eta j).val p) : ℝ) := by
  rw [Input1FrameDifferential027.UinvCore_nablaS, inner_add_left,
    Input1FrameAlgebra027.Uinv_adjoint, Input1FrameEnergy039.frame_adjoint]
  rfl

theorem summands_integrable (xi eta : Core) (j : Fin 3) :
    Integrable (fun p : Sphere => (inner (nablaS xi p j) ((UCore eta).val p) : ℝ)) area ∧
    Integrable (fun p : Sphere => (inner (xi.val p)
      ((Input1FrameCorrectionTest041.correctionCore eta j).val p) : ℝ)) area := by
  constructor
  · exact ((nablaS_continuous xi j).inner (core_continuous (UCore eta))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((core_continuous xi).inner
      (core_continuous (Input1FrameCorrectionTest041.correctionCore eta j))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem core_product (xi eta : Core) (j : Fin 3) :
    (inner (derivativeL2 (UinvCore xi) j) (coreL2 eta) : ℝ) =
      (inner (derivativeL2 xi j) (coreL2 (UCore eta)) : ℝ) +
        (inner (coreL2 xi) (coreL2 (Input1FrameCorrectionTest041.correctionCore eta j)) : ℝ) := by
  change (inner (continuousL2 _ _) (continuousL2 _ _) : ℝ) =
    (inner (continuousL2 _ _) (continuousL2 _ _) : ℝ) +
      (inner (continuousL2 _ _) (continuousL2 _ _) : ℝ)
  rw [continuousL2_inner, continuousL2_inner, continuousL2_inner,
    ← integral_add (summands_integrable xi eta j).1 (summands_integrable xi eta j).2]
  exact integral_congr_ae (Filter.Eventually.of_forall (pointwise_product xi eta j))

theorem completed_product (eta : Core) (j : Fin 3) (z : SourceHS735) :
    (inner ((Input1CompletedFrame039.completedFrame z).val j) (coreL2 eta) : ℝ) =
      (inner (z.val j) (coreL2 (UCore eta)) : ℝ) +
        (inner (sourceInclusion735 z) (coreL2 (Input1FrameCorrectionTest041.correctionCore eta j)) : ℝ) := by
  have hV : Continuous (fun z : SourceHS735 => z.val j) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => KWKerRealDomain722.LS) j).continuous.comp
      continuous_subtype_val
  refine sourceEmbed_dense.induction_on z ?_ ?_
  · exact isClosed_eq ((hV.comp Input1CompletedFrame039.completedFrame.continuous).inner continuous_const)
      ((hV.inner continuous_const).add
        (Input1WeakDerivative038.sourceInclusion_continuous.inner continuous_const))
  · intro xi
    rw [Input1CompletedFrame039.completedFrame_core,
      show (sourceEmbed (UinvCore xi)).val j = derivativeL2 (UinvCore xi) j from energyJet_apply _ _,
      show (sourceEmbed xi).val j = derivativeL2 xi j from energyJet_apply _ _,
      sourceInclusion_core Input1AngularBounds034.angular_bounds]
    exact core_product xi eta j

theorem completed_frame_product (eta : Core) (j : Fin 3) :
    ∃ etaPlus : Core,
      (∀ p : Sphere, etaPlus.val p =
        frame 1 (tangentProjection p (sigma j)) (eta.val p)) ∧
      (∀ z : SourceHS735,
        ⟪(Input1CompletedFrame039.completedFrame z).val j, coreL2 eta⟫_ℝ =
          ⟪z.val j, coreL2 (UCore eta)⟫_ℝ +
            ⟪sourceInclusion735 z, coreL2 etaPlus⟫_ℝ) :=
  ⟨Input1FrameCorrectionTest041.correctionCore eta j, fun _ => rfl, completed_product eta j⟩
end Input1CompletedFrameProduct041
