import NonlinearWeakTestsChain
import BoundedCompositionCutoff

noncomputable section
namespace KWNonlinearWeakTests
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EuclideanCoordinates KWWeakClifford
open KWA3CoreIBP KWBoundedComposition MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

def cutoffVectorGradient (eta : Point → ℝ) (G : EuclideanState → EuclideanState)
    (A : EuclideanState → EuclideanState →L[ℝ] EuclideanState)
    (u : Point → EuclideanState) (v : Fin 4 → Point → EuclideanState)
    (i : Fin 4) (p : Point) : EuclideanState :=
  (2 * eta p * D eta i p) • G (u p) + eta p ^ 2 • A (u p) (v i p)

def cutoffScalarGradient (eta : Point → ℝ) (H : EuclideanState → ℝ)
    (A : EuclideanState → EuclideanState →L[ℝ] ℝ)
    (u : Point → EuclideanState) (v : Fin 4 → Point → EuclideanState)
    (i : Fin 4) (p : Point) : ℝ :=
  D eta i p * H (u p) + eta p * A (u p) (v i p)

/-- Admissible smooth vector tests converge with their actual derivatives.
The weak limiting derivative is the explicit first-order chain expression. -/
theorem cutoffVector_strongL2 (μ : Measure Point) (K : Set Point) (hK : IsCompact K)
    (eta : Point → ℝ) (he : scalarTest eta)
    (u : ℕ → Point → EuclideanState) (v : Point → EuclideanState)
    (z : Fin 4 → Point → EuclideanState) (hus : ∀ n, ContDiff ℝ ∞ (u n))
    (hu : StrongL2 (μ.restrict K) u v)
    (hz : ∀ i, StrongL2 (μ.restrict K) (fun n => vectorDerivative (u n) i) (z i))
    (hae : ∀ᵐ p ∂μ.restrict K, Tendsto (fun n => u n p) atTop (𝓝 (v p)))
    (G : EuclideanState → EuclideanState) (hGs : ContDiff ℝ ∞ G)
    (A : EuclideanState → EuclideanState →L[ℝ] EuclideanState)
    (hG : ∀ x, HasFDerivAt G (A x) x) (hG0 : G 0 = 0) (hA : Continuous A)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖A x‖ ≤ M) :
    (∀ n, VectorTest (cutoffVector eta G (u n))) ∧
      StrongL2 (μ.restrict K) (fun n => cutoffVector eta G (u n)) (cutoffVector eta G v) ∧
      (∀ i, StrongL2 (μ.restrict K)
        (fun n => vectorDerivative (cutoffVector eta G (u n)) i)
        (cutoffVectorGradient eta G A v z i)) ∧
      ∀ᵐ p ∂μ.restrict K, Tendsto (fun n => cutoffVector eta G (u n) p)
        atTop (𝓝 (cutoffVector eta G v p)) := by
  obtain ⟨hv, hd, hvae⟩ := bounded_composition_strongL2 hu hz hae G A hG hG0 hA M hM0 hM
  refine ⟨fun n => cutoffVector_test eta he G hGs (u n) (hus n),
    hv.compact_smul K hK (fun p => eta p ^ 2) (he.1.continuous.pow 2), ?_, ?_⟩
  · intro i
    have ht := (hv.compact_smul K hK (fun p => 2 * eta p * D eta i p)
      ((continuous_const.mul he.1.continuous).mul (D_smooth eta he.1 i).continuous)).add
        ((hd i).compact_smul K hK (fun p => eta p ^ 2) (he.1.continuous.pow 2))
    apply ht.congr
    · intro n
      exact Eventually.of_forall fun p =>
        (cutoffVector_derivative eta G A (u n) p i
          (he.1.differentiable (by simp) p) ((hus n).differentiable (by simp) p) (hG _)).symm
    · exact Eventually.of_forall fun _ => rfl
  · filter_upwards [hvae] with p hp
    exact tendsto_const_nhds.smul hp

theorem cutoffScalar_strongL2 (μ : Measure Point) (K : Set Point) (hK : IsCompact K)
    (eta : Point → ℝ) (he : scalarTest eta)
    (u : ℕ → Point → EuclideanState) (v : Point → EuclideanState)
    (z : Fin 4 → Point → EuclideanState) (hus : ∀ n, ContDiff ℝ ∞ (u n))
    (hu : StrongL2 (μ.restrict K) u v)
    (hz : ∀ i, StrongL2 (μ.restrict K) (fun n => vectorDerivative (u n) i) (z i))
    (hae : ∀ᵐ p ∂μ.restrict K, Tendsto (fun n => u n p) atTop (𝓝 (v p)))
    (H : EuclideanState → ℝ) (hHs : ContDiff ℝ ∞ H)
    (A : EuclideanState → EuclideanState →L[ℝ] ℝ)
    (hH : ∀ x, HasFDerivAt H (A x) x) (hH0 : H 0 = 0) (hA : Continuous A)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, ‖A x‖ ≤ M) :
    (∀ n, scalarTest (cutoffScalar eta H (u n))) ∧
      StrongL2 (μ.restrict K) (fun n => cutoffScalar eta H (u n)) (cutoffScalar eta H v) ∧
      (∀ i, StrongL2 (μ.restrict K) (fun n => D (cutoffScalar eta H (u n)) i)
        (cutoffScalarGradient eta H A v z i)) ∧
      ∀ᵐ p ∂μ.restrict K, Tendsto (fun n => cutoffScalar eta H (u n) p)
        atTop (𝓝 (cutoffScalar eta H v p)) := by
  obtain ⟨hv, hd, hvae⟩ := bounded_composition_strongL2 hu hz hae H A hH hH0 hA M hM0 hM
  refine ⟨fun n => cutoffScalar_test eta he H hHs (u n) (hus n),
    hv.compact_smul K hK eta he.1.continuous, ?_, ?_⟩
  · intro i
    have ht := (hv.compact_smul K hK (D eta i) (D_smooth eta he.1 i).continuous).add
      ((hd i).compact_smul K hK eta he.1.continuous)
    apply ht.congr
    · intro n
      exact Eventually.of_forall fun p =>
        (cutoffScalar_derivative eta H A (u n) p i
          (he.1.differentiable (by simp) p) ((hus n).differentiable (by simp) p) (hH _)).symm
    · exact Eventually.of_forall fun _ => rfl
  · filter_upwards [hvae] with p hp
    exact tendsto_const_nhds.mul hp

end KWNonlinearWeakTests
