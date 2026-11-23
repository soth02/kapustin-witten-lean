import AnalyticShapes713
import KerRealA1InteriorRegularityImport759
import RepresentativeEnergy743
import E3WeakGrad186
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import KerRealInteriorWeakGradient784

/-! Partial A1 bridges. No regularity premise or A1 theorem is asserted.
The unchanged target preflight is retained in attempts/SKELETON.lean. -/
set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA1SmoothRepresentative784
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWE3JetCarrier121 KWSequential713 KWRegularityImports MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- The decoder preserves all 24 coefficients, without a regularity assumption. -/
theorem coefficient_decode (g : SpatialPoint → FieldValue) (z : SpatialPoint) (i : Slot) :
    sliceCoefficient (decode g) z i = g z i := by
  obtain ⟨s, i, k⟩ := i
  fin_cases s <;> simp [sliceCoefficient, decode]

/-- The Euclidean field and the pair-of-fields encodings agree exactly. -/
theorem value_decode (g : SpatialPoint → FieldValue) : value (decode g) = g := by
  funext z
  apply PiLp.ext
  intro i
  exact coefficient_decode g z i

/-- Interior smoothness is preserved on the literal open half-space. -/
theorem smooth_decode (g : SpatialPoint → FieldValue)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue (decode g)) spatialH := by
  have hc : ∀ i : Slot, ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => g z i) spatialH :=
    (contDiffOn_piLp 2).mp hg
  apply ContDiffOn.prodMk
  · apply contDiffOn_pi.mpr
    intro i
    exact contDiffOn_pi.mpr (fun k => hc (0, i, k))
  · apply contDiffOn_pi.mpr
    intro i
    exact contDiffOn_pi.mpr (fun k => hc (1, i, k))

/-- The import's local-L2 requirement already follows from the original carrier. -/
theorem realization_localL2 (X : E3) (K : Set SpatialPoint) (hK : IsCompact K)
    (_hKH : K ⊆ spatialH) : MemLp (realize X) 2 (spatialMeasure.restrict K) :=
  realize_memLp_compact X hK

/-- Value agreement fixes the Hardy slots; the three derivative agreements fix
all remaining slots. No smoothness or datum guard is added to this algebraic step. -/
theorem jet_agreement_of_value_derivative (X : E3) (v : SliceCorrection)
    (hv : value v =ᵐ[spatialMeasure] realize X)
    (hD : ∀ i : Slot, ∀ j : Fin 3,
      (fun z => spatialCoordDeriv (fun q => sliceCoefficient v q i) z j) =ᵐ[spatialMeasure]
        (fun z => (X : SliceJetL2) z (j.succ, i))) :
    (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure] (fun z => (X : SliceJetL2) z) := by
  have hd : ∀ᵐ z ∂spatialMeasure, ∀ i : Slot, ∀ j : Fin 3,
      spatialCoordDeriv (fun q => sliceCoefficient v q i) z j =
        (X : SliceJetL2) z (j.succ, i) := by
    simpa only [ae_all_iff] using hD
  have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  filter_upwards [hv, hd, hH,
    hardyProj.coeFn_compLpL (p := 2) (μ := spatialMeasure) (X : SliceJetL2)]
    with z hvz hdz hz hp
  apply PiLp.ext
  rintro ⟨a, i⟩
  refine Fin.cases ?_ (fun j => ?_) a
  · have hval := congrArg (fun w : FieldValue => w i) hvz
    simp only [value, realize, hardyPart, PiLp.smul_apply, smul_eq_mul,
      WithLp.equiv_symm_pi_apply] at hval
    rw [hp] at hval
    rw [sliceEnergyJet_hardy, hval]
    simp only [hardyProj, LinearMap.coe_toContinuousLinearMap', hardyProjLin,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.equiv_symm_pi_apply]
    exact mul_div_cancel_left₀ _ (ne_of_gt hz)
  · rw [sliceEnergyJet_derivative]
    exact hdz i j

/-- Once the literal jet is identified, Hact-kernel membership gives the
pointwise operator equation almost everywhere, with no regularity assumption. -/
theorem Hpt_ae_zero_of_jet (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : E3)
    (hX : KWCoreLowerBoundTyped161.Hact d C hB X = 0) (v : SliceCorrection)
    (hj : (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
      (fun z => (X : SliceJetL2) z)) :
    KWE3HExt146.Hpt d v =ᵐ[spatialMeasure] 0 := by
  have hcore : ∀ v (hv : SliceCore v), (fun z => (KWCoreLowerBoundTyped161.Hact d C hB) (coreElement v hv) z) =ᵐ[spatialMeasure] KWE3HExt146.Hpt d v := KWE3WeakRows157.HA_core d hB
  have he := KWE3BoundOnRows176.E3_rowMap d
    (KWCoreLowerBoundTyped161.Hact d C hB) hcore X
  have hzero : (fun z => (KWCoreLowerBoundTyped161.Hact d C hB X) z) =ᵐ[spatialMeasure] 0 := by
    rw [hX]
    exact Lp.coeFn_zero _ _ _
  have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  filter_upwards [hj, he, hzero, hH] with z hjz hez hzz hz
  rw [KWE3BoundOnRows176.Hpt_eq_rowMap d v z (ne_of_gt hz), hjz, ← hez]
  exact hzz

/-- The final a.e.-to-pointwise step uses volume on H, not positive measure on
all ambient open sets for the restricted measure (which would be false). -/
theorem Hpt_pointwise_zero_of_jet (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : E3)
    (hX : KWCoreLowerBoundTyped161.Hact d C hB X = 0) (v : SliceCorrection)
    (hj : (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
      (fun z => (X : SliceJetL2) z))
    (hc : ContinuousOn (KWE3HExt146.Hpt d v) spatialH) :
    ∀ z ∈ spatialH, KWE3HExt146.Hpt d v z = 0 := by
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq
    (μ := volume) (Hpt_ae_zero_of_jet d C hB X hX v hj)
    KWE3WeakGrad186.spatialH_isOpen hc continuousOn_const

/-- A smooth value representative has exactly the stored ordinary derivatives.
This uses uniqueness of weak derivatives, not differentiation of an a.e. equality. -/
theorem derivative_agreement_of_smooth_value (X : E3) (g : SpatialPoint → FieldValue)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (he : g =ᵐ[spatialMeasure] realize X) (i : Slot) (j : Fin 3) :
    (fun z => spatialCoordDeriv (fun q => g q i) z j) =ᵐ[spatialMeasure]
      (fun z => (X : SliceJetL2) z (j.succ, i)) := by
  have hgi := (contDiffOn_piLp 2).mp hg i
  have hei : (fun z => realize X z i) =ᵐ[spatialMeasure] (fun z => g z i) := by
    filter_upwards [he] with z hz
    exact congrArg (fun w : FieldValue => w i) hz.symm
  have hw := KerRealInteriorWeakGradient784.weakGrad_congr _ _ _
    (KWE3WeakGrad186.E3_weakGrad X i) hei
  exact KWE3WeakForm122.weakGrad_unique spatialH KWE3WeakGrad186.spatialH_isOpen
    _ _ _ (KerRealInteriorWeakGradient784.smoothOn_weakGrad _ hgi) hw j

/-- The full actual jet, including the Hardy slot, is forced by a smooth
value representative of the original E3 element. -/
theorem jet_agreement_of_smooth_value (X : E3) (g : SpatialPoint → FieldValue)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (he : g =ᵐ[spatialMeasure] realize X) :
    (fun z => sliceEnergyJet (decode g) z) =ᵐ[spatialMeasure]
      (fun z => (X : SliceJetL2) z) := by
  apply jet_agreement_of_value_derivative X (decode g)
  · simpa only [value_decode] using he
  · intro i j
    simpa only [coefficient_decode] using derivative_agreement_of_smooth_value X g hg he i j

/-- Downstream A1 consequences once a smooth value representative is actually
constructed. The last clause here is a.e. operator vanishing, not the still
unproved continuity of Hpt from the original ScalarData guard. -/
theorem decoded_consequences (d : KWTargetApproximation.Data) (C : ℝ)
    (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C) (X : E3)
    (hX : KWCoreLowerBoundTyped161.Hact d C hB X = 0)
    (g : SpatialPoint → FieldValue)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH)
    (he : g =ᵐ[spatialMeasure] realize X) :
    ∃ v : SliceCorrection,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH ∧
      value v =ᵐ[spatialMeasure] realize X ∧
      (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure] (fun z => (X : SliceJetL2) z) ∧
      Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure ∧
      (∫ z, KWA3SliceEnergy.spatialDensity v z ∂spatialMeasure) = ‖X‖^2 ∧
      KWE3HExt146.Hpt d v =ᵐ[spatialMeasure] 0 := by
  have hj := jet_agreement_of_smooth_value X g hg he
  obtain ⟨hi, hn⟩ := KerRealSeamA1A4743.representative_energy_of_jet X (decode g) hj
  exact ⟨decode g, smooth_decode g hg, by simpa only [value_decode] using he,
    hj, hi, hn, Hpt_ae_zero_of_jet d C hB X hX (decode g) hj⟩

end KerRealStep5RowA1SmoothRepresentative784
