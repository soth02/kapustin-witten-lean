import LocalMetric888
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KerRealCovariantSquareCompletion882
open scoped ContDiff RealInnerProductSpace ENNReal
namespace KerRealLocalGreenCurrent888
theorem typeI_local_green_current
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f KWA3SliceCore.spatialH)
    (z : KWA3StaticSlices.SpatialPoint) (hz : z ∈ KWA3SliceCore.spatialH) :
    (∑ j : Fin 3, KWA3StaticSlices.spatialCoordDeriv
      (fun q => inner (proj 0 f q) (covD d j (proj 0 f) q)) z j) =
      (∑ j : Fin 3, ‖covD d j (proj 0 f) z‖ ^ 2) +
      (∑ i : Fin 3, ‖phiAct d i (proj 0 f) z‖ ^ 2) -
      inner (projValue 0 (f z)) (projValue 0 (literalH d (literalH d f) z)) := by
  have hg := proj0_smooth f hf
  have hgc (c : Fin 2 × (Fin 4 × Fin 3)) :
      DifferentiableAt ℝ (fun q => proj 0 f q c) z :=
    (((contDiffOn_piLp (2 : ENNReal)).mp hg c).contDiffAt
      (KerRealNestedOperatorCompletion880.spatialH_open.mem_nhds hz)).differentiableAt
        (by simp)
  have hdc (j : Fin 3) (c : Fin 2 × (Fin 4 × Fin 3)) :
      DifferentiableAt ℝ (fun q => covD d j (proj 0 f) q c) z :=
    ((covD_component_smooth d hs (proj 0 f) hg j c).contDiffAt
      (KerRealNestedOperatorCompletion880.spatialH_open.mem_nhds hz)).differentiableAt
        (by simp)
  have hj (j : Fin 3) := covariant_inner_rule d (proj 0 f)
    (covD d j (proj 0 f)) z j hgc (hdc j)
  simp only [real_inner_self_eq_norm_sq] at hj
  have hdiv :
      (∑ j : Fin 3, spatialCoordDeriv
        (fun q => inner (proj 0 f q) (covD d j (proj 0 f) q)) z j) =
      ∑ j : Fin 3, (‖covD d j (proj 0 f) z‖ ^ 2 +
        inner (proj 0 f z) (covD d j (covD d j (proj 0 f)) z)) :=
    Finset.sum_congr rfl (fun j _ => hj j)
  simp only [Finset.sum_add_distrib] at hdiv
  have hsquare := congrArg (fun v : FieldValue => (inner (projValue 0 (f z)) v : ℝ))
    (typeI_covariant_square d hs f hf z hz)
  simp only [inner_sub_right, inner_neg_right, inner_sum] at hsquare
  have hmass := KerRealHiggsMassPairing884.higgs_mass_pairing d f z
  simp only [proj] at hdiv hsquare hmass ⊢
  linarith only [hdiv, hsquare, hmass]
end KerRealLocalGreenCurrent888
