import ActualPotentialData
import KernelL8Potential

noncomputable section
set_option autoImplicit false
namespace KWActualPotentialIdentification
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry
open KWLocalizedWeakSource KWWeakClifford KWWeakScalar KWWeakPrincipal KWDiracKernel
open KWActualPotentialData KWKernelL8Potential KWKernelL8Near MeasureTheory Set Filter
open scoped Topology

def rowPotential (chi : Point → ℝ) (B v : Correction)
    (epsilon : ℝ) (r : Fin 8) (k : Fin 3) (x : Point) : ℝ :=
  ∑ a : Fin 8, potential epsilon r a (fun y => localizedSource chi B v y (a,k)) x

/-- The normalized field keeps the original connection/Higgs slots.
All eight principal rows and all three Lie components occur literally. -/
def potentialRepresentative (chi : Point → ℝ) (B v : Correction) : Correction :=
  (fun x i k => rowPotential chi B v 0 (Fin.castAdd 4 i) k x / kernelMass,
   fun x i k => rowPotential chi B v 0 (Fin.natAdd 4 i) k x / kernelMass)

theorem rowPotential_aestronglyMeasurable
    (chi : Point → ℝ) (B v : Correction)
    (hs : MemLp (localizedSource chi B v) 8 volume)
    (epsilon : ℝ) (r : Fin 8) (k : Fin 3) :
    AEStronglyMeasurable (rowPotential chi B v epsilon r k) volume := by
  exact Finset.aestronglyMeasurable_sum Finset.univ (fun a _ =>
    potential_aestronglyMeasurable epsilon r a _
      (localized_source_component_memLp chi B v hs a k))

theorem actual_rowPotential_bound
    (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu)
    (chi : Point → ℝ) (hchi : scalarTest chi)
    (hs : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume)
    (r : Fin 8) (k : Fin 3) :
    ∃ C : ℝ, ∀ epsilon x,
      |rowPotential chi (approximation d s) (physicalField d s nu X) epsilon r k x| ≤ C := by
  let f := fun a : Fin 8 => fun y : Point =>
    localizedSource chi (approximation d s) (physicalField d s nu X) y (a,k)
  refine ⟨∑ a : Fin 8, (nearConstant * (eLpNorm (f a) 8 volume).toReal +
      4 * ∫ y, |f a y|), ?_⟩
  intro epsilon x
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro a _
  exact potential_bound epsilon r a (f a)
    (localized_source_component_memLp chi _ _ hs a k)
    (actual_source_component_integrable d s nu X chi hchi hs a k) x

theorem actual_rowPotential_limit
    (d : Data) (s : Amplitude) (nu : ℝ) (X : EnergyCarrier nu)
    (chi : Point → ℝ) (hchi : scalarTest chi)
    (hs : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume)
    (r : Fin 8) (k : Fin 3) (x : Point) :
    Tendsto (fun epsilon : ℝ =>
      rowPotential chi (approximation d s) (physicalField d s nu X) epsilon r k x)
      (𝓝 0) (𝓝 (rowPotential chi (approximation d s) (physicalField d s nu X) 0 r k x)) := by
  exact tendsto_finset_sum Finset.univ (fun a _ => potential_limit r a _
    (localized_source_component_memLp chi _ _ hs a k)
    (actual_source_component_integrable d s nu X chi hchi hs a k) x)

end KWActualPotentialIdentification
