import NonlinearWeakTestsP4
import NonlinearWeakTestsSupport
import StrongL2Globalization

noncomputable section
namespace KWNonlinearWeakTests
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWRegularityImports
open KWA3EuclideanCoordinates KWWeakClifford KWA3CoreIBP KWA2CoreSobolev
open KWA3EnergyCarrier KWA3PhysicalWeakField KWBoundedComposition KWP4Truncation
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

private theorem support_of_zero_off {F : Type*} [Zero F] {K : Set Point} (f : Point → F)
    (hf : ∀ p, p ∉ K → f p = 0) : Function.support f ⊆ K := by
  intro p hp
  by_contra hn
  exact hp (hf p hn)

theorem P4CutoffLimits.global (eta : Point → ℝ) (he : scalarTest eta) (L : ℝ) (hL : 0 < L)
    (u : ℕ → Point → EuclideanState) (v : Point → EuclideanState)
    (z : Fin 4 → Point → EuclideanState) (hus : ∀ n, ContDiff ℝ ∞ (u n))
    (h : P4CutoffLimits (halfSpaceMeasure.restrict (tsupport eta)) eta L u v z) :
    P4CutoffLimits volume eta L u v z := by
  have hK : MeasurableSet (tsupport eta) := (isClosed_tsupport eta).measurableSet
  have hG : ContDiff ℝ ∞ (G L) := (G_smooth L hL).of_le le_top
  have hH : ContDiff ℝ ∞ (H L) := (H_smooth L hL).of_le le_top
  have hvs n : Function.support (cutoffVector eta (G L) (u n)) ⊆ tsupport eta :=
    support_of_zero_off _ (cutoffVector_zero_off eta (G L) (u n))
  have hvl : Function.support (cutoffVector eta (G L) v) ⊆ tsupport eta :=
    support_of_zero_off _ (cutoffVector_zero_off eta (G L) v)
  have hss n : Function.support (cutoffScalar eta (H L) (u n)) ⊆ tsupport eta :=
    support_of_zero_off _ (cutoffScalar_zero_off eta (H L) (u n))
  have hsl : Function.support (cutoffScalar eta (H L) v) ⊆ tsupport eta :=
    support_of_zero_off _ (cutoffScalar_zero_off eta (H L) v)
  have hm : halfSpaceMeasure.restrict (tsupport eta) = volume.restrict (tsupport eta) :=
    Measure.restrict_restrict_of_subset he.2.2
  refine ⟨h.vector_test,
    StrongL2.global_from_halfSpace hK he.2.2 h.vector_values hvs hvl,
    ?_, ?_, h.scalar_test,
    StrongL2.global_from_halfSpace hK he.2.2 h.scalar_values hss hsl, ?_, ?_⟩
  · intro i
    apply StrongL2.global_from_halfSpace hK he.2.2 (h.vector_derivatives i)
    · intro n
      exact support_of_zero_off _
        (cutoffVectorDerivative_zero_off eta he (G L) hG (u n) (hus n) i)
    · exact support_of_zero_off _ (cutoffVectorGradient_zero_off eta (G L) (dG L) v z i)
  · have hh := h.vector_ae
    rw [hm] at hh
    exact ae_limit_global_of_support hK hh hvs hvl
  · intro i
    apply StrongL2.global_from_halfSpace hK he.2.2 (h.scalar_derivatives i)
    · intro n
      exact support_of_zero_off _
        (cutoffScalarDerivative_zero_off eta he (H L) hH (u n) (hus n) i)
    · exact support_of_zero_off _
        (cutoffScalarGradient_zero_off eta he.1 (H L) (dH L) v z i)
  · have hh := h.scalar_ae
    rw [hm] at hh
    exact ae_limit_global_of_support hK hh hss hsl

/-- Actual whole-space admissible nonlinear tests for each physical carrier.
The cutoff is fixed before choosing one subsequence; that subsequence works
for both G_L and H_L and for every fixed L>0. All derivatives are literal D. -/
theorem physical_p4_global_test_sequences
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∃ w : ℕ → Correction, (∀ n, Core (w n)) ∧
      ∀ eta : Point → ℝ, scalarTest eta →
        ∃ ns : ℕ → ℕ, StrictMono ns ∧
          ∀ L : ℝ, 0 < L →
            P4CutoffLimits volume eta L (fun n => fieldVector (w (ns n)))
              (fieldVector (physicalField d s nu X))
              (fun i p => weakGradient (physicalWeakDerivative d s nu hnu X) p i) := by
  obtain ⟨w, hw, ht⟩ := physical_p4_test_sequences d s hg nu hnu X
  refine ⟨w, hw, ?_⟩
  intro eta he
  obtain ⟨ns, hns, hh⟩ := ht eta he
  refine ⟨ns, hns, ?_⟩
  intro L hL
  exact P4CutoffLimits.global eta he L hL _ _ _
    (fun n => euclideanState.contDiff.comp (hw (ns n)).1) (hh L hL)

end KWNonlinearWeakTests
