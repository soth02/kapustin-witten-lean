import ActualContinuousRepresentative

noncomputable section
set_option autoImplicit false
namespace KWActualLocalC1Representative
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWLocalizedWeakSource KWWeakClifford KWActualPotentialIdentification
open MeasureTheory Set Filter

theorem localizedSource_congr_value (chi : Point → ℝ) (B v w : Correction) (p : Point)
    (hp : correctionValue v p = correctionValue w p) :
    localizedSource chi B v p = localizedSource chi B w p := by
  simp only [localizedSource, actualForce, cutoffSymbol, fieldVector, hp]

/-- Equality on the first plateau is sufficient: both second localized
sources vanish outside their common compact cutoff support. -/
theorem localizedSource_congr_on_plateau_ae
    (chi : Point → ℝ) (hchi : scalarTest chi) (B v w : Correction)
    (W : Set Point) (hW : MeasurableSet W) (hs : tsupport chi⊆W)
    (hv : correctionValue v =ᵐ[volume.restrict W] correctionValue w) :
    localizedSource chi B v =ᵐ[volume] localizedSource chi B w := by
  have h := (ae_restrict_iff' hW).mp hv
  filter_upwards [h] with p hp
  by_cases hpW : p∈W
  · exact localizedSource_congr_value chi B v w p (hp hpW)
  · have hn : p∉tsupport chi := fun h => hpW (hs h)
    rw [localizedSource_zero_off chi hchi B v p hn, localizedSource_zero_off chi hchi B w p hn]

theorem rowPotential_congr_source_ae (chi : Point → ℝ) (B v w : Correction)
    (hs : localizedSource chi B v =ᵐ[volume] localizedSource chi B w)
    (epsilon : ℝ) (r : Fin 8) (k : Fin 3) (x : Point) :
    rowPotential chi B v epsilon r k x = rowPotential chi B w epsilon r k x := by
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [hs] with y hy
  rw [hy]

theorem potentialRepresentative_congr_source_ae (chi : Point → ℝ) (B v w : Correction)
    (hs : localizedSource chi B v =ᵐ[volume] localizedSource chi B w) :
    potentialRepresentative chi B v = potentialRepresentative chi B w := by
  apply Prod.ext
  · funext x i k
    exact congrArg (fun t : ℝ => t/KWDiracKernel.kernelMass)
      (rowPotential_congr_source_ae chi B v w hs 0 (Fin.castAdd 4 i) k x)
  · funext x i k
    exact congrArg (fun t : ℝ => t/KWDiracKernel.kernelMass)
      (rowPotential_congr_source_ae chi B v w hs 0 (Fin.natAdd 4 i) k x)

end KWActualLocalC1Representative
