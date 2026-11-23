import ActualPotentialFields
import KernelL8Holder
import WeakPotentialIdentification

noncomputable section
set_option autoImplicit false
namespace KWActualPotentialIdentification
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry
open KWLocalizedWeakSource KWWeakClifford KWWeakScalar KWWeakPrincipal KWDiracKernel
open KWActualPotentialData KWKernelL8Potential KWKernelL8Holder
open KWActualSourceReconstruction KWWeakPotentialIdentification MeasureTheory Set Filter
open scoped Topology

theorem actual_rowPotential_continuous
    (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu)
    (chi : Point → ℝ) (hchi : scalarTest chi)
    (hs : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume)
    (epsilon : ℝ) (r : Fin 8) (k : Fin 3) :
    Continuous (rowPotential chi (approximation d s) (physicalField d s nu X) epsilon r k) := by
  exact continuous_finset_sum Finset.univ (fun a _ => potential_continuous epsilon r a _
    (localized_source_component_memLp chi _ _ hs a k)
    (actual_source_component_integrable d s nu X chi hchi hs a k))

/-- Identification of every actual weak component with its normalized
singular potential. The source is the literal cutoff of the nonlinear
force plus the positive principal cutoff commutator. -/
theorem actual_rowPotential_identification
    (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0 ≤ nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (chi : Point → ℝ) (hchi : scalarTest chi)
    (hs : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume)
    (r : Fin 8) (k : Fin 3) :
    cutoffValue chi (physicalField d s nu X) (fieldSlot r k) =ᵐ[volume]
      fun x => rowPotential chi (approximation d s) (physicalField d s nu X) 0 r k x / kernelMass := by
  obtain ⟨C, hC⟩ := actual_rowPotential_bound d s nu X chi hchi hs r k
  apply normalized_reconstruction_ae
    (fun epsilon => rowPotential chi (approximation d s) (physicalField d s nu X) epsilon r k)
    (rowPotential chi (approximation d s) (physicalField d s nu X) 0 r k)
    (cutoffValue chi (physicalField d s nu X) (fieldSlot r k))
    (actual_cutoff_component_integrable d s nu hnu X he chi hchi r k)
    (actual_rowPotential_continuous d s nu X chi hchi hs 0 r k)
    (Eventually.of_forall (fun epsilon => rowPotential_aestronglyMeasurable chi _ _ hs epsilon r k))
    C (Eventually.of_forall hC)
    (fun x => (actual_rowPotential_limit d s nu X chi hchi hs r k x).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with epsilon heps
  intro x
  exact actual_source_regularized_identity d s nu hnu X he chi hchi epsilon heps.ne' x r k

end KWActualPotentialIdentification
