import A3LocalizedNormalizedEnergyBound

/-! Physical energy and literal ordinary-domain entry for the actual
localized normalized correction. No normalized energy or domain membership
is a premise; the cutoff is ambiently smooth down to the boundary. -/
set_option autoImplicit false
noncomputable section
namespace KWA3LocalizedNormalizedEnergy
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA4FrameExtraction
open KWTargetBoundary KWMinimumTarget KWTargetApproximation
open KWA3LocalizedNormalizedEnergyJet KWA3LocalizedNormalizedEnergyMultiplier
open KWA3LocalizedNormalizedEnergyBound KWA3RotationPhysical KWA3GaugeActualFirstJets
open KWA3StaticCommutator KWA3OrdinaryParametrix Set
open scoped ContDiff ENNReal
local instance : NormedAddCommGroup Rot := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Rot := Matrix.normedSpace

theorem localized_normalized_finiteEnergy (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s))
    (K : Set BoundaryPoint) (hK : IsCompact K) (hKU : K ⊆ physicalOrdinary d s)
    (chi : Point → ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hs : tsupport chi ⊆ {p | boundaryPoint p∈K ∧ p 3≤1})
    (v : Correction) (hv : SmoothCorrection v) (hE : FiniteEnergy v) :
    SmoothCorrection (scalarMultiply chi (normalizeCorrection d s v)) ∧
    energySquared (scalarMultiply chi (normalizeCorrection d s v))<⊤ ∧
    FiniteEnergy (scalarMultiply chi (normalizeCorrection d s v)) := by
  have hM := localizedMatrix_smooth d s hg hQ K hKU chi hc (fun _ hp=>(hs hp).1)
  obtain ⟨C,_,hC⟩ := localized_jet_bound d s hg hQ K hK hKU chi hc hs
  have he := matrix_energy_finite _ hM v hv hE C hC
  rw [localized_matrix_correction] at he
  refine ⟨?_,he,?_⟩
  · simpa only [localized_matrix_correction] using matrixCorrection_smooth _ hM v hv
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) he.ne

theorem localized_normalized_domain (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (hQ : ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s))
    (K : Set BoundaryPoint) (hK : IsCompact K) (hKU : K ⊆ physicalOrdinary d s)
    (chi : Point → ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hs : tsupport chi ⊆ {p | boundaryPoint p∈K ∧ p 3≤1})
    (v : Correction) (hv : SmoothCorrection v) (hE : FiniteEnergy v)
    (Ω : Set Point) (hΩ : SupportedInHalfSpace Ω chi) (lambda : ℝ) (hlambda : lambda≤1/2) :
    OrdinaryDomainData Ω lambda (scalarMultiply chi (normalizeCorrection d s v)) := by
  obtain ⟨hw,_,hF⟩ := localized_normalized_finiteEnergy d s hg hQ K hK hKU chi hc hs v hv hE
  apply domainData_of_finiteEnergy Ω lambda _ hlambda hw _ _ hF
  · intro p hp hnot
    simp [correctionValue,scalarMultiply,hΩ p hp hnot]
  · refine ⟨K,hK,?_⟩
    intro p _ hp
    have hn : p∉tsupport chi := fun h=>hp (hs h).1
    have hz : chi p=0 := (not_mem_tsupport_iff_eventuallyEq.mp hn).eq_of_nhds
    simp [correctionValue,scalarMultiply,hz]

/-- One geometry radius is selected before the bend, compact physical
window, ambient cutoff, correction and domain exponent. The conclusion is
literal integral-domain data, not a source parametrix realization. -/
theorem small_localized_normalized_domain (d : Data) (hd : ValidData d) :
    ∃rho : ℝ,0<rho ∧ ∀s : Amplitude,amplitudeSize s<rho →
      ∀K : Set BoundaryPoint,IsCompact K → K ⊆ physicalOrdinary d s →
      ∀chi : Point → ℝ,ContDiff ℝ (∞ : WithTop ℕ∞) chi →
      tsupport chi ⊆ {p | boundaryPoint p∈K ∧ p 3≤1} →
      ∀v : Correction,SmoothCorrection v → FiniteEnergy v →
      ∀Ω : Set Point,SupportedInHalfSpace Ω chi →
      ∀lambda : ℝ,lambda≤1/2 →
        OrdinaryDomainData Ω lambda (scalarMultiply chi (normalizeCorrection d s v)) := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs K hK hKU chi hc hsup v hv hE Ω hΩ lambda hlambda
  exact localized_normalized_domain d s (hg s hs).1 (hg s hs).2.1 K hK hKU
    chi hc hsup v hv hE Ω hΩ lambda hlambda

end KWA3LocalizedNormalizedEnergy
