import HemispherePairingInterface

/-! # Packet 020, Helper B: volume-a.e. bridges for the shell field

* `liftGen_congr_ae_volume`: representative independence of `liftGen` upgraded from the
  restricted measure `spatialMeasure = volume.restrict spatialH` to the full volume, using that
  both lifts vanish off `spatialH`.
* `LM_shellField_slot_ae_liftV`: slot `t` of the matrix generator applied to the smooth shell field
  agrees volume-a.e. with the value lift of the frozen tangential profile.  The equator
  `{q 2 = 0}` is null (`volume_height_zero`); at positive height the accepted pointwise identity
  `coreShell_matrix_generator_eq` applies, at negative height both sides vanish. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWShellAngularPairing

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **Representative independence of the lift, for the full volume.** -/
theorem liftGen_congr_ae_volume {g : ℝ → ℝ} {φ ψ : sphere (0 : E3) 1 → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) (hψ : Measurable ψ) (h : φ =ᵐ[σplus] ψ) :
    liftGen g φ =ᵐ[(volume : Measure SpatialPoint)] liftGen g ψ := by
  have h1 : liftGen g φ =ᵐ[(volume : Measure SpatialPoint).restrict spatialH] liftGen g ψ :=
    liftGen_ae_eq_of_ae_eq hg hφ hψ h
  have h2 : ∀ᵐ z ∂(volume : Measure SpatialPoint), z ∈ spatialH → liftGen g φ z = liftGen g ψ z :=
    (ae_restrict_iff' measurableSet_spatialH).1 h1
  filter_upwards [h2] with z hz
  by_cases hmem : z ∈ spatialH
  · exact hz hmem
  · rw [liftGen_eq_zero_of_not_mem _ _ hmem, liftGen_eq_zero_of_not_mem _ _ hmem]

/-- **Slot `t` of the matrix generator of the shell field is the value lift of the tangential
profile, volume-a.e.** -/
theorem LM_shellField_slot_ae_liftV {v : SliceCorrection} (hv : SliceCore v) (R : ℝ) (t : Slot) :
    (fun q => LM (shellField v R) q t) =ᵐ[(volume : Measure SpatialPoint)]
      liftV η₀ (tangentialProfile v R t) := by
  have h : ∀ᵐ q ∂(volume : Measure SpatialPoint), q 2 ≠ 0 := by
    rw [ae_iff]
    simpa using volume_height_zero
  filter_upwards [h] with q hq
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · have hn : q ∉ spatialH := not_lt.2 hneg.le
    rw [liftV_apply, dif_neg hn, LM_apply_gen]
    refine Finset.sum_eq_zero fun f _ => ?_
    unfold gen
    refine Finset.sum_eq_zero fun j _ => ?_
    have hF : (fun z => shellField v R z (f.1, f.2, t.2.2)) = coreShell v R (f.1, f.2, t.2.2) := by
      funext z; rfl
    rw [hF, spatialCoordDeriv_coreShell_eq_zero_of_neg R _ hneg j, mul_zero]
  · rw [coreShell_matrix_generator_eq hv q hpos, PiLp.smul_apply, liftV_apply,
      dif_pos (show q ∈ spatialH from hpos), tangentialProfile_apply, smul_eq_mul]

end KWShellAngularPairing

#print axioms KWShellAngularPairing.liftGen_congr_ae_volume
#print axioms KWShellAngularPairing.LM_shellField_slot_ae_liftV
