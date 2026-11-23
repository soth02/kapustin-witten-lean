import NonlinearWeakTestsLimits
import WeakScalarLocalIntegrability

noncomputable section
namespace KWNonlinearWeakTests
open KWTargetPerturbation KWRegularityImports KWA3EuclideanCoordinates KWWeakClifford
open KWA3CoreIBP KWWeakScalar Set
open scoped ContDiff

theorem cutoffVector_zero_off (eta : Point → ℝ) (G : EuclideanState → EuclideanState)
    (u : Point → EuclideanState) (p : Point) (hp : p ∉ tsupport eta) :
    cutoffVector eta G u p = 0 := by
  simp [cutoffVector, scalar_cutoff_zero eta p hp]

theorem cutoffScalar_zero_off (eta : Point → ℝ) (H : EuclideanState → ℝ)
    (u : Point → EuclideanState) (p : Point) (hp : p ∉ tsupport eta) :
    cutoffScalar eta H u p = 0 := by
  simp [cutoffScalar, scalar_cutoff_zero eta p hp]

theorem cutoffVectorGradient_zero_off (eta : Point → ℝ)
    (G : EuclideanState → EuclideanState)
    (A : EuclideanState → EuclideanState →L[ℝ] EuclideanState)
    (u : Point → EuclideanState) (v : Fin 4 → Point → EuclideanState)
    (i : Fin 4) (p : Point) (hp : p ∉ tsupport eta) :
    cutoffVectorGradient eta G A u v i p = 0 := by
  simp [cutoffVectorGradient, scalar_cutoff_zero eta p hp]

theorem cutoffScalarGradient_zero_off (eta : Point → ℝ) (he : ContDiff ℝ ∞ eta)
    (H : EuclideanState → ℝ) (A : EuclideanState → EuclideanState →L[ℝ] ℝ)
    (u : Point → EuclideanState) (v : Fin 4 → Point → EuclideanState)
    (i : Fin 4) (p : Point) (hp : p ∉ tsupport eta) :
    cutoffScalarGradient eta H A u v i p = 0 := by
  simp [cutoffScalarGradient, scalar_cutoff_zero eta p hp,
    scalar_cutoff_derivative_zero eta he i p hp]

theorem cutoffVector_component_support (eta : Point → ℝ)
    (G : EuclideanState → EuclideanState) (u : Point → EuclideanState) (a : FieldIndex) :
    tsupport (fun p => cutoffVector eta G u p a) ⊆ tsupport eta := by
  apply closure_mono
  intro p hp hz
  exact hp (by simp [cutoffVector, hz])

theorem cutoffVectorDerivative_zero_off (eta : Point → ℝ) (he : scalarTest eta)
    (G : EuclideanState → EuclideanState) (hG : ContDiff ℝ ∞ G)
    (u : Point → EuclideanState) (hu : ContDiff ℝ ∞ u)
    (i : Fin 4) (p : Point) (hp : p ∉ tsupport eta) :
    vectorDerivative (cutoffVector eta G u) i p = 0 := by
  ext a
  have ha := cutoffVector_test eta he G hG u hu a
  change D (fun q => cutoffVector eta G u q a) i p = 0
  apply scalar_cutoff_derivative_zero _ ha.1 i p
  exact fun hh => hp (cutoffVector_component_support eta G u a hh)

theorem cutoffScalarDerivative_zero_off (eta : Point → ℝ) (he : scalarTest eta)
    (H : EuclideanState → ℝ) (hH : ContDiff ℝ ∞ H)
    (u : Point → EuclideanState) (hu : ContDiff ℝ ∞ u)
    (i : Fin 4) (p : Point) (hp : p ∉ tsupport eta) :
    D (cutoffScalar eta H u) i p = 0 := by
  apply scalar_cutoff_derivative_zero _ (cutoffScalar_test eta he H hH u hu).1 i p
  exact fun hh => hp (tsupport_mul_subset_left hh)

end KWNonlinearWeakTests
