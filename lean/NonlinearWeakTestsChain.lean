import WeakCliffordVectors
import BoundedCompositionPassage

noncomputable section
namespace KWNonlinearWeakTests
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EuclideanCoordinates KWWeakClifford
open KWA3CoreIBP KWA3SmoothCoreTools MeasureTheory Set Filter
open scoped ContDiff Topology

theorem vectorDerivative_eq_fderiv (u : Point → EuclideanState) (p : Point) (i : Fin 4)
    (hu : DifferentiableAt ℝ u p) :
    vectorDerivative u i p = fderiv ℝ u p (coordinateVector i) := by
  ext a
  let pr : EuclideanState →L[ℝ] ℝ := PiLp.proj 2 (fun _ : FieldIndex => ℝ) a
  have hh := pr.hasFDerivAt.comp p hu.hasFDerivAt
  change D (fun q => pr (u q)) i p = pr (fderiv ℝ u p (coordinateVector i))
  rw [D, coordDeriv_eq_fderiv_at (fun q => pr (u q)) p i hh.differentiableAt]
  change (fderiv ℝ (pr ∘ u) p) (coordinateVector i) = _
  rw [hh.fderiv]
  rfl

def cutoffVector (eta : Point → ℝ) (G : EuclideanState → EuclideanState)
    (u : Point → EuclideanState) (p : Point) : EuclideanState :=
  eta p ^ 2 • G (u p)

def cutoffScalar (eta : Point → ℝ) (H : EuclideanState → ℝ)
    (u : Point → EuclideanState) (p : Point) : ℝ := eta p * H (u p)

/-- Exact chain and product rule on each actual smooth approximant. -/
theorem cutoffVector_derivative (eta : Point → ℝ) (G : EuclideanState → EuclideanState)
    (A : EuclideanState → EuclideanState →L[ℝ] EuclideanState)
    (u : Point → EuclideanState) (p : Point) (i : Fin 4)
    (he : DifferentiableAt ℝ eta p) (hu : DifferentiableAt ℝ u p)
    (hG : HasFDerivAt G (A (u p)) (u p)) :
    vectorDerivative (cutoffVector eta G u) i p =
      (2 * eta p * D eta i p) • G (u p) +
        eta p ^ 2 • A (u p) (vectorDerivative u i p) := by
  have hg := hG.comp p hu.hasFDerivAt
  have hs : HasFDerivAt (fun q => eta q ^ 2)
      (eta p • fderiv ℝ eta p + eta p • fderiv ℝ eta p) p := by
    simpa only [pow_two] using he.hasFDerivAt.mul he.hasFDerivAt
  have hh := hs.smul hg
  change vectorDerivative (fun q => eta q ^ 2 • (G ∘ u) q) i p = _
  rw [vectorDerivative_eq_fderiv _ p i hh.differentiableAt, hh.fderiv]
  rw [vectorDerivative_eq_fderiv _ p i hu, D, coordDeriv_eq_fderiv_at _ p i he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, smul_eq_mul]
  module

theorem cutoffScalar_derivative (eta : Point → ℝ) (H : EuclideanState → ℝ)
    (A : EuclideanState → EuclideanState →L[ℝ] ℝ)
    (u : Point → EuclideanState) (p : Point) (i : Fin 4)
    (he : DifferentiableAt ℝ eta p) (hu : DifferentiableAt ℝ u p)
    (hH : HasFDerivAt H (A (u p)) (u p)) :
    D (cutoffScalar eta H u) i p =
      D eta i p * H (u p) + eta p * A (u p) (vectorDerivative u i p) := by
  have hh := he.hasFDerivAt.mul (hH.comp p hu.hasFDerivAt)
  change D (fun q => eta q * (H ∘ u) q) i p = _
  rw [D, coordDeriv_eq_fderiv_at (fun q => eta q * (H ∘ u) q) p i hh.differentiableAt,
    hh.fderiv]
  rw [vectorDerivative_eq_fderiv _ p i hu, D, coordDeriv_eq_fderiv_at _ p i he]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    Function.comp_apply, smul_eq_mul]
  ring

theorem cutoffVector_test (eta : Point → ℝ) (he : scalarTest eta)
    (G : EuclideanState → EuclideanState) (hG : ContDiff ℝ ∞ G)
    (u : Point → EuclideanState) (hu : ContDiff ℝ ∞ u) :
    VectorTest (cutoffVector eta G u) := by
  intro a
  have hm : ContDiff ℝ ∞ (fun p => G (u p) a) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : FieldIndex => ℝ) a).contDiff.comp (hG.comp hu)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [cutoffVector, PiLp.smul_apply, smul_eq_mul] using (he.1.pow 2).mul hm
  · exact he.2.1.mono (fun p hp hz => hp (by simp [cutoffVector, hz]))
  · apply Subset.trans (closure_mono ?_) he.2.2
    intro p hp hz
    exact hp (by simp [cutoffVector, hz])

theorem cutoffScalar_test (eta : Point → ℝ) (he : scalarTest eta)
    (H : EuclideanState → ℝ) (hH : ContDiff ℝ ∞ H)
    (u : Point → EuclideanState) (hu : ContDiff ℝ ∞ u) :
    scalarTest (cutoffScalar eta H u) := by
  refine ⟨he.1.mul (hH.comp hu), ?_, ?_⟩
  · exact he.2.1.mono (fun p hp hz => hp (by simp [cutoffScalar, hz]))
  · exact tsupport_mul_subset_left.trans he.2.2

end KWNonlinearWeakTests
