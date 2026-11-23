import KerRealTypeIINormSplit804

set_option autoImplicit false
noncomputable section
namespace KerRealEvenTwoRows899
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3HExt146 KWTargetApproximation KWRegularityImports
open KerRealProjectionAlgebra800 KerRealTypeIINormSplit804
open scoped ContDiff RealInnerProductSpace

theorem co0 (f : Field) (z : SpatialPoint) :
    co 1 0 f z = (Real.sqrt 2)⁻¹ * (f z (1,1,1) - f z (1,2,2)) := by
  change inner (f z) (rt (b 1 1) (-b 2 2)) = _
  rw [rt, inner_smul_right, inner_add_right, inner_neg_right, b, b, inner_e, inner_e]
  ring

theorem co1 (f : Field) (z : SpatialPoint) :
    co 1 1 f z = (Real.sqrt 2)⁻¹ * (f z (1,1,2) + f z (1,2,1)) := by
  change inner (f z) (rt (b 1 2) (b 2 1)) = _
  rw [rt, inner_smul_right, inner_add_right, b, b, inner_e, inner_e]

theorem co_deriv (k : ℕ) (f : Field) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    spatialCoordDeriv (co 1 k f) z j = co 1 k (fun _ => firstJet f z j) z := by
  have hh := ((innerSL ℝ ((sectorBasis 1)[k]?.getD 0)).hasFDerivAt.comp_hasDerivAt
    (z j) (line_differentiable f z j hf).hasDerivAt).deriv
  simpa only [Function.comp_def, spatialCoordDeriv, co, innerSL_apply, firstJet,
    real_inner_comm] using hh

theorem Hpt_raw (d : Data) (f : Field) (z : SpatialPoint)
    (hf : DifferentiableAt ℝ f z) :
    Hpt d (decode f) z = KWA3OutputL2.pack (rawH
      (fun j => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z))
      (Real.exp (-U d (insertTime 0 z))) (Pr d (insertTime 0 z)) (Pi d (insertTime 0 z))
      (fun i => f z i) (fun j i => firstJet f z j i)) := by
  have ha : sliceJets (decode f).1 z =
      (fun axis => Fin.cases (fun _ _ => 0)
        (fun j i k => firstJet f z j (0,i,k)) axis) := by
    funext axis i k
    refine Fin.cases ?_ (fun j => ?_) axis
    · rfl
    · exact firstJet_component f z j hf (0,i,k)
  have hb : sliceJets (decode f).2 z =
      (fun axis => Fin.cases (fun _ _ => 0)
        (fun j i k => firstJet f z j (1,i,k)) axis) := by
    funext axis i k
    refine Fin.cases ?_ (fun j => ?_) axis
    · rfl
    · exact firstJet_component f z j hf (1,i,k)
  unfold Hpt transverse
  rw [ha, hb]
  rfl

/-- The two coefficient equations extracted from the actual rows 7 and 8.
The other two rows have respectively minus the second and plus the first residual. -/
theorem coefficient_equations (d : Data) (f : Field) (z : SpatialPoint)
    (hf : DifferentiableAt ℝ f z) (hker : Hpt d (decode (proj 1 f)) z = 0) :
    ∀ k : Fin 2, spatialCoordDeriv (co 1 k.val f) z 2 =
      KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z) * co 1 k.val f z := by
  rw [Hpt_raw d (proj 1 f) z (proj_differentiable 1 f z hf)] at hker
  have h7 := congrArg (fun v : KWA3OutputL2.OutputValue => v (2,1)) hker
  have h8 := congrArg (fun v : KWA3OutputL2.OutputValue => v (2,2)) hker
  simp only [KWA3OutputL2.pack_component, firstJet_proj 1 f z _ hf,
    proj, projValue_rawP, rawH_row_7, rawH_row_8] at h7 h8
  simp [rawP] at h7 h8
  intro k
  rw [co_deriv k.val f z 2 hf]
  fin_cases k
  · simp only [Fin.val_zero, co0]
    linear_combination (2 * (Real.sqrt 2)⁻¹) * h7
  · simp only [Fin.val_one, co1]
    linear_combination (2 * (Real.sqrt 2)⁻¹) * h8

end KerRealEvenTwoRows899
