import ActualLocalC1RepresentativePotential

noncomputable section
set_option autoImplicit false
namespace KWActualLocalC1Representative
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry KWA3WeakProduct
open KWLocalizedWeakSource KWWeakClifford KWActualPotentialIdentification KWActualContinuousRepresentative
open KWWeakActualField
open MeasureTheory Set Filter
open scoped ContDiff

/-- The weak equation remains attached to the original carrier. The first
representative is substituted only in the value-dependent localized source. -/
theorem second_potential_represents_original_cutoff
    (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (chi : Point → ℝ) (hchi : scalarTest chi)
    (v : Correction) (W : Set Point) (hW : MeasurableSet W) (hchiW : tsupport chi⊆W)
    (hv : correctionValue (physicalField d s nu X) =ᵐ[volume.restrict W] correctionValue v)
    (hs : MemLp (localizedSource chi (approximation d s) v) 8 volume) :
    correctionValue (scalarMultiply chi (physicalField d s nu X)) =ᵐ[volume]
      correctionValue (potentialRepresentative chi (approximation d s) v) := by
  have ha := localizedSource_congr_on_plateau_ae chi hchi (approximation d s)
    (physicalField d s nu X) v W hW hchiW hv
  have hsraw := (memLp_congr_ae ha).mpr hs
  have hrep := actual_potential_represents_cutoff d s nu hnu X he chi hchi hsraw
  rw [potentialRepresentative_congr_source_ae chi (approximation d s)
    (physicalField d s nu X) v ha] at hrep
  exact hrep

theorem second_potential_represents_original_on_plateau
    (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (chi : Point → ℝ) (hchi : scalarTest chi)
    (v : Correction) (W : Set Point) (hW : MeasurableSet W) (hchiW : tsupport chi⊆W)
    (hv : correctionValue (physicalField d s nu X) =ᵐ[volume.restrict W] correctionValue v)
    (hs : MemLp (localizedSource chi (approximation d s) v) 8 volume)
    (V : Set Point) (hV : MeasurableSet V) (hp : ∀x∈V,chi x=1) :
    correctionValue (physicalField d s nu X) =ᵐ[volume.restrict V]
      correctionValue (potentialRepresentative chi (approximation d s) v) := by
  have ha := ae_restrict_of_ae (s := V)
    (second_potential_represents_original_cutoff d s nu hnu X he chi hchi v W hW hchiW hv hs)
  filter_upwards [ha,ae_restrict_mem hV] with x hx hxV
  rw [←hx]
  exact (cutoff_preserves_field_on_plateau chi (physicalField d s nu X) V hp hxV).symm

end KWActualLocalC1Representative
