import Input1FrameEnergy039
import Input1WeakDerivative038
import Input1FrameAlgebra027
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 KWKerRealISpecHilbert722 KWKerRealISpec721
open KWKerRealISpecOmegaExt722
open scoped InnerProductSpace RealInnerProductSpace
namespace Input1CompletedFrame039

theorem embed_add (x y : Core) :
    sourceEmbed (addCore x y) = sourceEmbed x + sourceEmbed y := by
  apply Subtype.ext
  exact congrArg energyProjection (coreJet_addCore x y) |>.trans (map_add _ _ _)

theorem embed_smul (c : ℝ) (x : Core) :
    sourceEmbed (smulCore c x) = c • sourceEmbed x := by
  apply Subtype.ext
  exact congrArg energyProjection (coreJet_smulCore c x) |>.trans (map_smul _ _ _)

theorem frame_add (x y : Core) : UinvCore (addCore x y) =
    addCore (UinvCore x) (UinvCore y) := frameCore_addCore (-1) x y

theorem frame_smul (c : ℝ) (x : Core) : UinvCore (smulCore c x) =
    smulCore c (UinvCore x) := frameCore_smulCore (-1) c x

theorem core_bound (x : Core) : ‖sourceEmbed (UinvCore x)‖ ≤ 2 * ‖sourceEmbed x‖ := by
  have h := Input1FrameEnergy039.inverse_frame_energy_bound x
  rw [← sourceEmbed_norm_sq, ← sourceEmbed_norm_sq] at h
  nlinarith [norm_nonneg (sourceEmbed (UinvCore x)), norm_nonneg (sourceEmbed x)]

theorem frame_congr (x y : Core) (h : sourceEmbed x = sourceEmbed y) :
    sourceEmbed (UinvCore x) = sourceEmbed (UinvCore y) := by
  have hb := core_bound (addCore x (smulCore (-1) y))
  rw [frame_add, frame_smul, embed_add, embed_smul, embed_add, embed_smul, h] at hb
  simp only [neg_one_smul, add_neg_cancel, norm_zero, mul_zero] at hb
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa only [sub_eq_add_neg] using hb))

noncomputable def coreRange : Submodule ℝ SourceHS735 where
  carrier := Set.range sourceEmbed
  zero_mem' := ⟨zeroCore, by apply Subtype.ext; simp [sourceEmbed, energyJet, coreJet_zero]⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨addCore x y, embed_add x y⟩
  smul_mem' := by
    rintro c _ ⟨x,rfl⟩
    exact ⟨smulCore c x, embed_smul c x⟩

noncomputable def representative (z : coreRange) : Core := Classical.choose z.property

theorem representative_spec (z : coreRange) : sourceEmbed (representative z) = z.val :=
  Classical.choose_spec z.property

noncomputable def rangeAction (z : coreRange) : SourceHS735 :=
  sourceEmbed (UinvCore (representative z))

theorem rangeAction_eq (z : coreRange) (x : Core) (hx : sourceEmbed x = z.val) :
    rangeAction z = sourceEmbed (UinvCore x) :=
  frame_congr _ _ ((representative_spec z).trans hx.symm)

noncomputable def rangeLinear : coreRange →ₗ[ℝ] SourceHS735 where
  toFun := rangeAction
  map_add' := by
    intro z w
    rw [rangeAction_eq (z+w) (addCore (representative z) (representative w))
      (by rw [embed_add, representative_spec, representative_spec]; rfl), frame_add, embed_add]
    rfl
  map_smul' := by
    intro c z
    rw [rangeAction_eq (c • z) (smulCore c (representative z))
      (by rw [embed_smul, representative_spec]; rfl), frame_smul, embed_smul]
    rfl

noncomputable def rangeMap : coreRange →L[ℝ] SourceHS735 :=
  rangeLinear.mkContinuous 2 (fun z => by
    change ‖sourceEmbed (UinvCore (representative z))‖ ≤ 2 * ‖z‖
    simpa only [representative_spec] using core_bound (representative z))

theorem range_dense : DenseRange coreRange.subtypeL := by
  intro z
  have h : Set.range sourceEmbed ⊆ Set.range coreRange.subtypeL := by
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨sourceEmbed x, ⟨x,rfl⟩⟩,rfl⟩
  exact (closure_mono h) (sourceEmbed_dense z)

noncomputable instance rangeNormedSpace : NormedSpace ℝ coreRange := Submodule.normedSpace coreRange

noncomputable def completedFrame : SourceHS735 →L[ℝ] SourceHS735 :=
  rangeMap.extend coreRange.subtypeL range_dense
    (show Isometry coreRange.subtypeL from fun _ _ => rfl).isUniformInducing

theorem completedFrame_core (x : Core) :
    completedFrame (sourceEmbed x) = sourceEmbed (UinvCore x) := by
  have h := ContinuousLinearMap.extend_eq rangeMap coreRange.subtypeL range_dense
    (show Isometry coreRange.subtypeL from fun _ _ => rfl).isUniformInducing
    (⟨sourceEmbed x, ⟨x,rfl⟩⟩ : coreRange)
  exact h.trans (rangeAction_eq _ x rfl)

theorem completedFrame_bound (z : SourceHS735) : ‖completedFrame z‖ ≤ 2 * ‖z‖ := by
  refine sourceEmbed_dense.induction_on z ?_ ?_
  · exact isClosed_le completedFrame.continuous.norm (continuous_const.mul continuous_norm)
  · intro x
    rw [completedFrame_core]
    exact core_bound x

theorem core_testing (x eta : Core) :
    ⟪coreL2 (UinvCore x), coreL2 eta⟫_ℝ = ⟪coreL2 x, coreL2 (UCore eta)⟫_ℝ := by
  change ⟪continuousL2 _ _, continuousL2 _ _⟫_ℝ = ⟪continuousL2 _ _, continuousL2 _ _⟫_ℝ
  rw [continuousL2_inner, continuousL2_inner]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with p
  exact Input1FrameAlgebra027.Uinv_adjoint p (x.val p) (eta.val p)

theorem completedFrame_testing (z : SourceHS735) (eta : Core) :
    ⟪sourceInclusion735 (completedFrame z), coreL2 eta⟫_ℝ =
      ⟪sourceInclusion735 z, coreL2 (UCore eta)⟫_ℝ := by
  have hs := Input1WeakDerivative038.sourceInclusion_continuous
  refine sourceEmbed_dense.induction_on z ?_ ?_
  · exact isClosed_eq ((hs.comp completedFrame.continuous).inner continuous_const)
      (hs.inner continuous_const)
  · intro x
    rw [completedFrame_core, sourceInclusion_core Input1AngularBounds034.angular_bounds,
      sourceInclusion_core Input1AngularBounds034.angular_bounds]
    exact core_testing x eta

theorem completed_inverse_frame :
    ∃ T : SourceHS735 →L[ℝ] SourceHS735,
      (∀ xi : Core, T (sourceEmbed xi) = sourceEmbed (UinvCore xi)) ∧
      (∀ z : SourceHS735, ‖T z‖ ≤ 2 * ‖z‖) ∧
      (∀ (z : SourceHS735) (eta : Core),
        ⟪sourceInclusion735 (T z), coreL2 eta⟫_ℝ =
          ⟪sourceInclusion735 z, coreL2 (UCore eta)⟫_ℝ) :=
  ⟨completedFrame, completedFrame_core, completedFrame_bound, completedFrame_testing⟩
end Input1CompletedFrame039
