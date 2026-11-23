import PhysicalCoreSequence
import BoundedCompositionAlgebra
import WeakCliffordVectors

noncomputable section
namespace KWNonlinearWeakTests
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA2CoreSobolev KWA3EnergyCarrier KWA3LocalWeakLimit KWA3PhysicalWeakField
open KWPhysicalCoreSequence KWBoundedComposition KWA3EuclideanCoordinates KWWeakClifford
open KWA3CoreIBP MeasureTheory Filter Set
open scoped ENNReal Topology

/-- Pin the Bool/Fin2 convention before assembling the 24-vector limit. -/
theorem fieldVector_coefficient (v : Correction) (p : Point) (a : FieldIndex) :
    fieldVector v p a = coefficient v p (slotOfField a) := by
  rcases a with ⟨b, i, k⟩
  cases b <;> simp [fieldVector, slotOfField, coefficient, correctionValue,
    KWA3EuclideanCoordinates.euclideanState_apply]

/-- One physical smooth core sequence, with a common almost-everywhere
subsequence on each fixed interior compact set. All vector derivatives use
the already proved coordinate convention, not formal derivatives of the limit. -/
theorem physical_vector_core_sequence
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∃ w : ℕ → Correction, (∀ n, Core (w n)) ∧
      ∀ K : Set Point, IsCompact K → K ⊆ halfSpace →
        StrongL2 (halfSpaceMeasure.restrict K) (fun n => fieldVector (w n))
          (fieldVector (physicalField d s nu X)) ∧
        (∀ i, StrongL2 (halfSpaceMeasure.restrict K)
          (fun n => vectorDerivative (fieldVector (w n)) i)
          (fun p => weakGradient (physicalWeakDerivative d s nu hnu X) p i)) ∧
        ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∀ᵐ p ∂halfSpaceMeasure.restrict K,
            Tendsto (fun n => fieldVector (w (ns n)) p) atTop
              (𝓝 (fieldVector (physicalField d s nu X) p)) := by
  obtain ⟨w, hw, hv, hd⟩ := physical_core_sequence d s hg nu hnu X
  refine ⟨w, hw, ?_⟩
  intro K hK hKH
  have hvect : StrongL2 (halfSpaceMeasure.restrict K) (fun n => fieldVector (w n))
      (fieldVector (physicalField d s nu X)) := by
    apply StrongL2.of_euclidean_components
    intro a
    obtain ⟨hg', hf', ht⟩ := hv (slotOfField a) K hK hKH
    simpa only [fieldVector_coefficient] using StrongL2.of_toLp hf' hg' ht
  refine ⟨hvect, ?_, hvect.exists_subsequence_ae⟩
  intro i
  apply StrongL2.of_euclidean_components
  intro a
  obtain ⟨hg', hf', ht⟩ := hd i (slotOfField a) K hK hKH
  have hh := StrongL2.of_toLp hf' hg' ht
  simpa only [vectorDerivative, weakGradient, WithLp.equiv_symm_pi_apply,
    fieldVector_coefficient] using hh

end KWNonlinearWeakTests
