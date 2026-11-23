import E3HExt146
import CTransverseOperator

/-!
# CORE-HBOUND-Lean (job core-hbound-transverse-lean-189): the Typed161:106 `hBound` binder, unconditionally

Target (Typed161.lean:106, literal): `∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C`.

Changed mechanism vs core-hbound-lean-180: the residual binders `hReg`/`hPt` of
`KWCoreHBound180.hBound_of_potential` are discharged on the actual `Hpt d` through the
coefficient form of `transverse` (KWCTransverseOperator, CTransverseOperator.lean:147/159/176):
`Hpt d v z = transverseCoefficient d z (sliceEnergyJet v z)` for `0 < z 2`, with
`‖transverseCoefficient d z‖ ≤ M` on the open half-space from `ScalarSmooth d`, `S1 d`, `S2 d`
(accepted 090 bound, 096 Schauder supplier).  These three are conjuncts of `ScalarData d`
(MinimumTarget.lean:34), so no named hypothesis remains.  The jet carries the Hardy slot `v/y`
(CSliceJets), which is where the 086/011 `1/y` potential bound is absorbed.
Off the half-space nothing is needed: `spatialMeasure` is the restriction to `spatialH`, so the
pointwise bound is used almost everywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWCoreHBound189
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3OutputL2 KWA3StaticTimeSplit KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWCTransverseOperator
open MeasureTheory

/-- The literal jet of a core field is square integrable (as KWCoreHBound180.jet_memLp). -/
theorem jet_memLp (v : SliceCorrection) (hv : SliceCore v) :
    MemLp (sliceEnergyJet v) 2 spatialMeasure :=
  (Lp.memLp (coreElement v hv : SliceJetL2)).ae_eq (coreElement_represents v hv)

/-- **Generic step, a.e. form** of KWCoreHBound180.boundOn_of_pointwise. -/
theorem boundOn_of_ae_pointwise (T : SliceCorrection → SpatialPoint → OutputValue) (K : ℝ)
    (hK : 0 ≤ K)
    (hReg : ∀ v : SliceCorrection, SliceCore v → AEStronglyMeasurable (T v) spatialMeasure)
    (hPt : ∀ v : SliceCorrection, SliceCore v →
      ∀ᵐ z ∂spatialMeasure, ‖T v z‖ ≤ K * ‖sliceEnergyJet v z‖) :
    BoundOn T K := by
  refine ⟨hK, fun v hv => ?_⟩
  have hm : MemLp (T v) 2 spatialMeasure :=
    (jet_memLp v hv).of_le_mul (hReg v hv) (hPt v hv)
  refine ⟨hm, ?_⟩
  have hle : ∀ᵐ z ∂spatialMeasure,
      ‖(hm.toLp (T v)) z‖ ≤ K * ‖(coreElement v hv : SliceJetL2) z‖ := by
    filter_upwards [hm.coeFn_toLp, coreElement_represents v hv, hPt v hv] with z h1 h2 h3
    rw [h1, h2]; exact h3
  have := Lp.norm_le_mul_norm_of_ae_le_mul hle
  simpa using this

/-- `hPt` on the open half-space: the whole operator is a bounded coefficient map of the jet. -/
theorem Hpt_pointwise (d : Data) (hs : ScalarSmooth d) (hS1 : S1 d) (hS2 : S2 d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : SliceCorrection, ∀ z ∈ spatialH,
      ‖Hpt d v z‖ ≤ K * ‖sliceEnergyJet v z‖ := by
  obtain ⟨M, hM, hb⟩ := transverseCoefficient_bound d hs hS1 hS2
  refine ⟨M, hM, fun v z hz => ?_⟩
  have h : Hpt d v z = transverseCoefficient d z (sliceEnergyJet v z) :=
    (transverseCoefficient_apply d v z hz).symm
  rw [h]
  exact ((transverseCoefficient d z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb z hz) (norm_nonneg _))

/-- `hReg` on the actual `Hpt d`. -/
theorem Hpt_aestronglyMeasurable (d : Data) (hs : ScalarSmooth d)
    (v : SliceCorrection) (hv : SliceCore v) :
    AEStronglyMeasurable (Hpt d v) spatialMeasure := by
  have hA : AEStronglyMeasurable (transverseCoefficient d) spatialMeasure :=
    (transverseCoefficient_continuousOn d hs).aestronglyMeasurable spatialH_measurable
  have hJ : AEStronglyMeasurable (sliceEnergyJet v) spatialMeasure :=
    (jet_memLp v hv).aestronglyMeasurable
  have hC : AEStronglyMeasurable (fun z => transverseCoefficient d z (sliceEnergyJet v z))
      spatialMeasure :=
    Continuous.comp_aestronglyMeasurable₂
      (g := fun (A : SliceJetValue →L[ℝ] OutputValue) (x : SliceJetValue) => A x)
      (continuous_fst.clm_apply continuous_snd) hA hJ
  refine hC.congr ?_
  filter_upwards [ae_restrict_mem spatialH_measurable] with z hz
  exact transverseCoefficient_apply d v z hz

/-- The 180 residual binders, in 180's exact form except that `hPt` is a.e. -/
theorem hReg_actual (d : Data) :
    ∀ _hd : ValidData d, ScalarData d →
      ∀ v : SliceCorrection, SliceCore v → AEStronglyMeasurable (Hpt d v) spatialMeasure :=
  fun _ hs v hv => Hpt_aestronglyMeasurable d hs.1 v hv

/-- **Primary.** The literal Typed161:106 `hBound` binder, with no hypothesis. -/
theorem hBound_actual (d : Data) :
    ∀ _hd : ValidData d, ScalarData d → ∃ C : ℝ, BoundOn (Hpt d) C := by
  intro _hd hs
  obtain ⟨K, hK, hP⟩ := Hpt_pointwise d hs.1 hs.2.1 hs.2.2.1
  refine ⟨K, boundOn_of_ae_pointwise (Hpt d) K hK
    (fun v hv => Hpt_aestronglyMeasurable d hs.1 v hv) (fun v _ => ?_)⟩
  filter_upwards [ae_restrict_mem spatialH_measurable] with z hz
  exact hP v z hz

/-- Non-vacuity witness for the generic step: zero operator, zero constant. -/
theorem boundOn_zero_witness : BoundOn (fun _ _ => (0 : OutputValue)) 0 :=
  boundOn_of_ae_pointwise _ 0 le_rfl (fun _ _ => aestronglyMeasurable_const)
    (fun _ _ => Filter.Eventually.of_forall (fun _ => by simp))

end KWCoreHBound189

#print axioms KWCoreHBound189.hBound_actual
#print axioms KWCoreHBound189.hReg_actual
#print axioms KWCoreHBound189.Hpt_pointwise
#print axioms KWCoreHBound189.boundOn_of_ae_pointwise
#print axioms KWCoreHBound189.boundOn_zero_witness
