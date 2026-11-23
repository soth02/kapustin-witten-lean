import NonlinearWeakTestsLimits
import NonlinearWeakTestsSequence
import P8TruncationBounds

noncomputable section
namespace KWNonlinearWeakTests
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA3EuclideanCoordinates KWWeakClifford KWA3CoreIBP KWA2CoreSobolev
open KWA3EnergyCarrier KWA3PhysicalWeakField KWBoundedComposition KWP8Truncation
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-- Conclusions for the actual two fixed-L truncations. This package is
proved below from a genuine core sequence, not supplied as an analytic input. -/
structure P8CutoffLimits (μ : Measure Point) (eta : Point → ℝ) (L : ℝ)
    (u : ℕ → Point → EuclideanState) (v : Point → EuclideanState)
    (z : Fin 4 → Point → EuclideanState) : Prop where
  vector_test : ∀ n, VectorTest (cutoffVector eta (G L) (u n))
  vector_values : StrongL2 μ (fun n => cutoffVector eta (G L) (u n))
    (cutoffVector eta (G L) v)
  vector_derivatives : ∀ i, StrongL2 μ
    (fun n => vectorDerivative (cutoffVector eta (G L) (u n)) i)
    (cutoffVectorGradient eta (G L) (dG L) v z i)
  vector_ae : ∀ᵐ p ∂μ, Tendsto (fun n => cutoffVector eta (G L) (u n) p)
    atTop (𝓝 (cutoffVector eta (G L) v p))
  scalar_test : ∀ n, scalarTest (cutoffScalar eta (H L) (u n))
  scalar_values : StrongL2 μ (fun n => cutoffScalar eta (H L) (u n))
    (cutoffScalar eta (H L) v)
  scalar_derivatives : ∀ i, StrongL2 μ
    (fun n => D (cutoffScalar eta (H L) (u n)) i)
    (cutoffScalarGradient eta (H L) (dH L) v z i)
  scalar_ae : ∀ᵐ p ∂μ, Tendsto (fun n => cutoffScalar eta (H L) (u n) p)
    atTop (𝓝 (cutoffScalar eta (H L) v p))

theorem p8_cutoff_limits (μ : Measure Point) (K : Set Point) (hK : IsCompact K)
    (eta : Point → ℝ) (he : scalarTest eta) (L : ℝ) (hL : 0 < L)
    (u : ℕ → Point → EuclideanState) (v : Point → EuclideanState)
    (z : Fin 4 → Point → EuclideanState) (hus : ∀ n, ContDiff ℝ ∞ (u n))
    (hu : StrongL2 (μ.restrict K) u v)
    (hz : ∀ i, StrongL2 (μ.restrict K) (fun n => vectorDerivative (u n) i) (z i))
    (hae : ∀ᵐ p ∂μ.restrict K, Tendsto (fun n => u n p) atTop (𝓝 (v p))) :
    P8CutoffLimits (μ.restrict K) eta L u v z := by
  have hGc : Continuous (dG L) := by
    have hh : fderiv ℝ (G L) = dG L := funext (fderiv_G L hL)
    rw [← hh]
    exact (G_smooth L hL).continuous_fderiv (by simp)
  have hHc : Continuous (dH L) := by
    have hh : fderiv ℝ (H L) = dH L := funext (fderiv_H L hL)
    rw [← hh]
    exact (H_smooth L hL).continuous_fderiv (by simp)
  obtain ⟨hvt, hvv, hvd, hva⟩ := cutoffVector_strongL2 μ K hK eta he u v z hus hu hz hae
    (G L) ((G_smooth L hL).of_le le_top) (dG L) (G_hasFDerivAt L hL) (G_zero L)
    hGc (7 * L ^ 6) (by positivity) (dG_opNorm_bound L hL)
  obtain ⟨hst, hsv, hsd, hsa⟩ := cutoffScalar_strongL2 μ K hK eta he u v z hus hu hz hae
    (H L) ((H_smooth L hL).of_le le_top) (dH L) (H_hasFDerivAt L hL) (H_zero L)
    hHc (4 * L ^ 3) (by positivity) (dH_opNorm_bound L hL)
  exact ⟨hvt, hvv, hvd, hva, hst, hsv, hsd, hsa⟩

/-- The original physical carrier supplies a single smooth core sequence.
For each cutoff, one AE subsequence validates both truncations for every fixed
positive L. No approximating field is assumed to satisfy the PDE. -/
theorem physical_p8_test_sequences (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∃ w : ℕ → Correction, (∀ n, Core (w n)) ∧
      ∀ eta : Point → ℝ, scalarTest eta →
        ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∀ L : ℝ, 0 < L →
            P8CutoffLimits (halfSpaceMeasure.restrict (tsupport eta)) eta L
              (fun n => fieldVector (w (ns n))) (fieldVector (physicalField d s nu X))
              (fun i p => weakGradient (physicalWeakDerivative d s nu hnu X) p i) := by
  obtain ⟨w, hw, hall⟩ := physical_vector_core_sequence d s hg nu hnu X
  refine ⟨w, hw, ?_⟩
  intro eta he
  obtain ⟨hv, hd, ns, hns, hae⟩ := hall (tsupport eta) he.2.1 he.2.2
  refine ⟨ns, hns, ?_⟩
  intro L hL
  apply p8_cutoff_limits halfSpaceMeasure (tsupport eta) he.2.1 eta he L hL
    (fun n => fieldVector (w (ns n))) (fieldVector (physicalField d s nu X))
    (fun i p => weakGradient (physicalWeakDerivative d s nu hnu X) p i)
  · intro n
    exact euclideanState.contDiff.comp (hw (ns n)).1
  · exact hv.subsequence ns hns
  · intro i
    exact (hd i).subsequence ns hns
  · exact hae

end KWNonlinearWeakTests
