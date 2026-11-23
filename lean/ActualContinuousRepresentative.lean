import ActualPotentialIdentification
import LocalizedWeakSourceNeighborhood

noncomputable section
set_option autoImplicit false
namespace KWActualContinuousRepresentative
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry
open KWLocalizedWeakSource KWWeakClifford KWWeakScalar KWWeakPrincipal KWDiracKernel
open KWActualPotentialIdentification KWWeakActualField MeasureTheory Set Filter
open KWA3WeakProduct
open scoped Topology

theorem actual_potentialRepresentative_continuous
    (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu)
    (chi : Point → ℝ) (hchi : scalarTest chi)
    (hs : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume) :
    Continuous (correctionValue
      (potentialRepresentative chi (approximation d s) (physicalField d s nu X))) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    exact (actual_rowPotential_continuous d s nu X chi hchi hs 0 (Fin.castAdd 4 i) k).div_const kernelMass
  · apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    exact (actual_rowPotential_continuous d s nu X chi hchi hs 0 (Fin.natAdd 4 i) k).div_const kernelMass

theorem actual_potential_represents_cutoff
    (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (chi : Point → ℝ) (hchi : scalarTest chi)
    (hs : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume) :
    correctionValue (scalarMultiply chi (physicalField d s nu X)) =ᵐ[volume]
      correctionValue (potentialRepresentative chi (approximation d s) (physicalField d s nu X)) := by
  have hall : ∀ᵐ x : Point, ∀ r : Fin 8, ∀ k : Fin 3,
      cutoffValue chi (physicalField d s nu X) (fieldSlot r k) x =
        rowPotential chi (approximation d s) (physicalField d s nu X) 0 r k x / kernelMass :=
    ae_all_iff.mpr (fun r => ae_all_iff.mpr (fun k =>
      actual_rowPotential_identification d s nu hnu X he chi hchi hs r k))
  filter_upwards [hall] with x hx
  apply Prod.ext
  · funext i k
    have hh := hx (Fin.castAdd 4 i) k
    simpa [field_slot_connection, cutoffValue, coefficient, correctionValue,
      scalarMultiply, potentialRepresentative] using hh
  · funext i k
    have hh := hx (Fin.natAdd 4 i) k
    simpa [field_slot_higgs, cutoffValue, coefficient, correctionValue,
      scalarMultiply, potentialRepresentative] using hh

/-- The original weak field, on each interior neighborhood, is represented
by a continuous field built from its actual localized nonlinear source.
No source, inverse, improved norm, or representative is supplied as a premise. -/
theorem actual_local_continuous_representative
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (p : Point) (hp : p ∈ halfSpace) :
    ∃ W : Set Point, IsOpen W ∧ p ∈ W ∧ W ⊆ halfSpace ∧
      ∃ v : Correction, Continuous (correctionValue v) ∧
        correctionValue (physicalField d s nu X) =ᵐ[volume.restrict W] correctionValue v := by
  obtain ⟨chi, W, hchi, hWo, hWp, hWH, hplateau, _, _, hs⟩ :=
    actual_localized_source_data d s hg nu hnu X he p hp
  refine ⟨W, hWo, hWp, hWH,
    potentialRepresentative chi (approximation d s) (physicalField d s nu X),
    actual_potentialRepresentative_continuous d s nu X chi hchi hs, ?_⟩
  have ha := ae_restrict_of_ae (s := W)
    (actual_potential_represents_cutoff d s nu hnu X he chi hchi hs)
  filter_upwards [ha, ae_restrict_mem hWo.measurableSet] with x hx hxW
  rw [← hx]
  exact (cutoff_preserves_field_on_plateau chi (physicalField d s nu X) W hplateau hxW).symm

end KWActualContinuousRepresentative
