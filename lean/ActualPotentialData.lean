import LocalizedWeakSourceLp
import ActualSourceReconstruction

noncomputable section
set_option autoImplicit false
namespace KWActualPotentialData
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry
open KWLocalizedWeakSource KWWeakClifford KWWeakScalar KWWeakActualField KWWeakPrincipal
open MeasureTheory Set
open scoped ENNReal

theorem compact_memLp_eight_integrable {E : Type*} [NormedAddCommGroup E]
    (f : Point → E) (hf : MemLp f 8 volume) (hc : HasCompactSupport f) :
    Integrable f := by
  letI : IsFiniteMeasure (volume.restrict (tsupport f)) :=
    isFiniteMeasure_restrict.mpr hc.measure_ne_top
  have hlocal := hf.mono_measure (Measure.restrict_le_self (s := tsupport f))
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp
    (hlocal.integrable (by norm_num))

theorem actual_source_component_integrable
    (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu)
    (chi : Point → ℝ) (hchi : scalarTest chi)
    (hsource : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume)
    (r : Fin 8) (k : Fin 3) :
    Integrable (fun p => localizedSource chi (approximation d s) (physicalField d s nu X) p (r,k)) := by
  have h1 := compact_memLp_eight_integrable _ hsource
    (localizedSource_compact chi hchi _ _)
  exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℝ) (r,k)).integrable_comp h1

theorem actual_cutoff_component_integrable
    (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (chi : Point → ℝ) (hchi : scalarTest chi) (r : Fin 8) (k : Fin 3) :
    Integrable (cutoffValue chi (physicalField d s nu X) (fieldSlot r k)) :=
  (entry_cutoff_compact_weak d s nu hnu X he chi hchi (fieldSlot r k)).value_integrable

end KWActualPotentialData
