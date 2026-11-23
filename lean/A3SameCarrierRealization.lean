import A3UnweightedSequence
import A3CoreApproximation
import A3NormalizedCore
import A3AlignedPullbackSmooth
import A3SmoothWeakIdentification
import A3PhysicalWeakField

noncomputable section
namespace KWA3SameCarrierRealization
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EnergyCarrier
open KWA3CoreLinear KWA3UnweightBounds KWA3UnweightedSequence KWA1IntegralWeight
open KWA2CoreSobolev KWCoreEnergyFinite KWA3SmoothCoreTools KWA3NormalizedCore
open KWA3HalfSpaceCutoff KWA3CutoffBounds MeasureTheory Set Filter
open KWMinimumTarget KWTargetApproximation KWA3WeakValue KWA3PhysicalWeakField
open KWStaticKWDerivatives (coordDeriv slice)
open scoped Topology ENNReal ContDiff

theorem energyJet_eq_of_eventuallyEq (nu : ℝ) (u v : Correction) (p : Point)
    (he : correctionValue u =ᶠ[𝓝 p] correctionValue v) :
    energyJet nu u p = energyJet nu v p := by
  have hc (a : Slot) : (fun q => coefficient (weightedCorrection nu u) q a) =ᶠ[𝓝 p]
      (fun q => coefficient (weightedCorrection nu v) q a) := by
    filter_upwards [he] with q hq
    have hA := congrArg Prod.fst hq
    have hP := congrArg Prod.snd hq
    simp only [correctionValue] at hA hP
    simp only [coefficient,weightedCorrection]
    split <;> simp only [hA,hP]
  ext idx
  rcases idx with ⟨axis,a⟩
  refine Fin.cases ?_ (fun i => ?_) axis
  · change energyJet nu u p (0,a)=energyJet nu v p (0,a)
    simp only [energyJet_hardy]
    exact congrArg (fun z : ℝ => z / p 3) (hc a).eq_of_nhds
  · change energyJet nu u p (i.succ,a)=energyJet nu v p (i.succ,a)
    simp only [energyJet_derivative]
    unfold coordDeriv slice
    have ht : Tendsto (fun t : ℝ => Function.update p i t) (𝓝 (p i)) (𝓝 p) := by
      simpa using (hasDerivAt_update p i (p i)).continuousAt.tendsto
    exact ((hc a).comp_tendsto ht).deriv_eq

/-- The existing core weight/shear identity is local and therefore applies to
every smooth interior field; the old cutoff is used only to copy one germ. -/
theorem smooth_weighted_jet (nu : ℝ) (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace) :
    (weight nu (p 3))⁻¹ • energyJet 0 u p =
      jetShear (nu/(1+p 3)) (energyJet nu u p) := by
  obtain ⟨n,hn⟩ := (eventually_local_one p hp).exists
  have he : correctionValue (cutField u n) =ᶠ[𝓝 p] correctionValue u := by
    filter_upwards [hn] with q hq
    change cutoff n q • correctionValue u q = correctionValue u q
    rw [hq,one_smul]
  simpa only [energyJet_eq_of_eventuallyEq 0 _ _ p he,
    energyJet_eq_of_eventuallyEq nu _ _ p he] using
      actual_weighted_jet nu (cutField u n) (cutField_core u hu n) p hp

theorem unweight_represents (nu : ℝ) (hnu : 0 ≤ nu) (u : Correction)
    (hu : SmoothCorrection u) (J : JetL2) (hJ : Represents nu u J) :
    Represents 0 u (unweightedJetL2 nu hnu J) := by
  filter_upwards [unweightedJetL2_represents nu hnu J,hJ,
    ae_restrict_mem halfSpace_open.measurableSet] with p he hj hp
  rw [he,unweightJet,hj,←smooth_weighted_jet nu u hu p hp,smul_smul]
  have hw : weight nu (p 3) ≠ 0 :=
    ne_of_gt (KWA2AlignedQuadratic.weight_bounds nu hnu p hp).1
  rw [mul_inv_cancel₀ hw,one_smul]

theorem represented_energy (nu : ℝ) (u : Correction) (J : JetL2)
    (hJ : Represents nu u J) : weightedEnergy nu u = ‖J‖ₑ := by
  rw [←energyJet_L2_energy,←eLpNorm_congr_ae hJ]
  exact (Lp.enorm_def J).symm

theorem represented_sequence_energy_zero (u : Correction) (hu : SmoothCorrection u)
    (J : JetL2) (hJ : Represents 0 u J) (f : ℕ → Correction)
    (hf : ∀ n, Core (f n))
    (ht : Tendsto (fun n => coreRepresentative 0 (f n) (hf n)) atTop (𝓝 J)) :
    Tendsto (fun n => energy (subtractCorrection (f n) u)) atTop (𝓝 0) := by
  have he n : energy (subtractCorrection (f n) u) =
      ‖coreRepresentative 0 (f n) (hf n)-J‖ₑ := by
    have hr : Represents 0 (f n-u) (coreRepresentative 0 (f n) (hf n)-J) := by
      filter_upwards [coreRepresentative_represents 0 (f n) (hf n),hJ,
        Lp.coeFn_sub (coreRepresentative 0 (f n) (hf n)) J,
        ae_restrict_mem halfSpace_open.measurableSet] with p hn hj hs hp
      rw [hs,Pi.sub_apply,hn,hj,energyJet_sub_on (f n) u (hf n).1.contDiffOn hu p hp]
    simpa only [weightedEnergy,KWA3NormIntegrals.weightedCorrection_zero] using
      represented_energy 0 (f n-u) _ hr
  simp_rw [he]
  simpa only [sub_self,enorm_zero] using
    continuous_enorm.continuousAt.tendsto.comp
      (ht.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => J) atTop (𝓝 J)))

/-- Both target approximation clauses reuse the original carrier sequence;
the weighted witness is exactly its weighted field, not a new cutoff family. -/
theorem original_core_sequence (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (u : Correction) (hu : SmoothCorrection u) (hrep : Represents nu u X.val) :
    ∃ f : ℕ → Correction, ∃ hf : ∀ n, Core (f n),
      Tendsto (fun n => coreElement nu (f n) (hf n)) atTop (𝓝 X) ∧
      Tendsto (fun n => energy (subtractCorrection (f n) u)) atTop (𝓝 0) ∧
      Tendsto (fun n => energy (subtractCorrection (weightedCorrection nu (f n))
        (weightedCorrection nu u))) atTop (𝓝 0) := by
  obtain ⟨f,hf,ht⟩ := core_sequence nu X
  have hj := (carrierInclusion nu).continuous.continuousAt.tendsto.comp ht
  change Tendsto (fun n => coreRepresentative nu (f n) (hf n)) atTop (𝓝 X.val) at hj
  refine ⟨f,hf,ht,?_,?_⟩
  · apply represented_sequence_energy_zero u hu _ (unweight_represents nu hnu u hu X.val hrep) f hf
    have h := (unweightJetMap nu hnu).continuous.continuousAt.tendsto.comp hj
    change Tendsto (fun n => unweightedJetL2 nu hnu (coreRepresentative nu (f n) (hf n)))
      atTop (𝓝 (unweightedJetL2 nu hnu X.val)) at h
    simpa only [unweight_core] using h
  · have hr : Represents 0 (weightedCorrection nu u) X.val :=
      hrep.trans (Filter.Eventually.of_forall (normalized_jet nu u))
    apply represented_sequence_energy_zero _ (weighted_smooth nu u hu) _ hr
      (fun n => weightedCorrection nu (f n)) (fun n => KWA2WeightedCore.core_weighted nu (f n) (hf n))
    have he n : coreRepresentative 0 (weightedCorrection nu (f n))
        (KWA2WeightedCore.core_weighted nu (f n) (hf n)) = coreRepresentative nu (f n) (hf n) := by
      apply Lp.ext
      filter_upwards [coreRepresentative_represents 0 (weightedCorrection nu (f n))
        (KWA2WeightedCore.core_weighted nu (f n) (hf n)),
        coreRepresentative_represents nu (f n) (hf n)] with p h0 hn
      rw [h0,hn,normalized_jet nu (f n) p]
    simpa only [he] using hj

theorem same_carrier_energy (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (u : Correction) (hu : SmoothCorrection u) (hrep : Represents nu u X.val) :
    weightedEnergy nu u = ‖X.val‖ₑ ∧
    energy u = ‖unweightedJetL2 nu hnu X.val‖ₑ ∧
    energy u + weightedEnergy nu u ≤ ENNReal.ofReal ((2+nu)*‖X.val‖) := by
  have hw := represented_energy nu u X.val hrep
  have h0 : energy u = ‖unweightedJetL2 nu hnu X.val‖ₑ := by
    simpa only [weightedEnergy,KWA3NormIntegrals.weightedCorrection_zero] using
      represented_energy 0 u _ (unweight_represents nu hnu u hu X.val hrep)
  refine ⟨hw,h0,?_⟩
  rw [hw,h0,←ofReal_norm,←ofReal_norm,←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [unweightedJetL2_norm nu hnu X.val]

/-- The literal norm/core portion of SmoothRealization, from smoothness and
representation of the SAME carrier element. No REG or inverse premise. -/
theorem same_carrier_core_energy (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (u : Correction) (hu : SmoothCorrection u) (hrep : Represents nu u X.val) :
    CoreApproximable u ∧ CoreApproximable (weightedCorrection nu u) ∧
    energy u + weightedEnergy nu u ≤ ENNReal.ofReal ((2+nu)*‖X.val‖) := by
  obtain ⟨f,hf,_ht,h0,hw⟩ := original_core_sequence nu hnu X u hu hrep
  exact ⟨⟨f,hf,h0⟩,
    ⟨fun n => weightedCorrection nu (f n),fun n => KWA2WeightedCore.core_weighted nu (f n) (hf n),hw⟩,
    (same_carrier_energy nu hnu X u hu hrep).2.2⟩

/-- The target's faithful realization follows once the smooth physical field
represents the original carrier after actual alignment. All core and energy
clauses are conclusions; no SmoothRealization or REG is assumed. -/
theorem smoothRealization_of_represents (d : KWTargetApproximation.Data)
    (s : KWTargetApproximation.Amplitude) (hg : KWTargetApproximation.ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) (v : Correction)
    (hv : SmoothCorrection v) (hrep : Represents nu (alignedCorrection d s v) X.val) :
    SmoothRealization d nu s X v := by
  have h := same_carrier_core_energy nu hnu X (alignedCorrection d s v)
    (KWA3AlignedPullbackSmooth.aligned_smooth d s hg v hv) hrep
  exact ⟨hv,hrep,h.1,h.2.1,h.2.2⟩

/-- A smooth representative of the ACTUAL physical field retains the original
carrier and its core witnesses. No weak-derivative equality, energy bound,
regularity import or smooth-existence assertion is supplied as a premise. -/
theorem physical_smooth_same_carrier (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (v : Correction) (hv : SmoothCorrection v)
    (he : correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X)) :
    SmoothRealization d nu s X v := by
  have hp := KWA3WeakCoordinateMeasure.correction_pullback_ae (alignment d s)
    (KWA3WeakCoordinateMeasure.alignment_nonsingular d s hg) v (physicalField d s nu X) he
  change correctionValue (alignedCorrection d s v) =ᵐ[halfSpaceMeasure]
    correctionValue (alignedCorrection d s (KWA1Operator.inverseCorrection d s (unweightedField nu X))) at hp
  rw [KWA1Operator.inverse_correction_roundtrip d s hg (unweightedField nu X)] at hp
  have hw : correctionValue (weightedCorrection nu (alignedCorrection d s v)) =ᵐ[halfSpaceMeasure]
      correctionValue (valueField nu X) := by
    filter_upwards [hp,ae_restrict_mem halfSpace_open.measurableSet] with p h hpH
    have hweight : correctionValue (weightedCorrection nu (alignedCorrection d s v)) p =
        correctionValue (weightedCorrection nu (unweightedField nu X)) p := by
      change (weight nu (p 3))⁻¹ • correctionValue (alignedCorrection d s v) p =
        (weight nu (p 3))⁻¹ • correctionValue (unweightedField nu X) p
      rw [h]
    exact hweight.trans (weight_inverse_on nu X hpH)
  apply smoothRealization_of_represents d s hg nu hnu X v hv
  exact KWA3SmoothWeakIdentification.normalized_smooth_represents nu X _
    (KWA3AlignedPullbackSmooth.aligned_smooth d s hg v hv) hw

end KWA3SameCarrierRealization
