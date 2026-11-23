import KerRealScaledProfileSmooth1057
import KerRealScaledProfileValues1059
import Mathlib.Analysis.Convolution
set_option autoImplicit false
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealBoundedMollifierConvolution1062

/-- Reflection-and-translation invariance of `volume` on `SpatialPoint = Fin 3 → ℝ`
preserves integrability of `z ↦ g (x - z)` at every center `x`. -/
theorem sub_left_integrable
    (g : SpatialPoint → ℝ)
    (hg : Integrable g (volume : Measure SpatialPoint))
    (x : SpatialPoint) :
    Integrable (fun z : SpatialPoint => g (x - z)) (volume : Measure SpatialPoint) :=
  hg.comp_sub_left x

/-- Every-center integrability of `z ↦ |g (x - z)|` for an integrable `g`. -/
theorem sub_left_abs_integrable
    (g : SpatialPoint → ℝ)
    (hg : Integrable g (volume : Measure SpatialPoint))
    (x : SpatialPoint) :
    Integrable (fun z : SpatialPoint => |g (x - z)|) (volume : Measure SpatialPoint) :=
  (sub_left_integrable g hg x).abs

/-- Reflection-and-translation invariance of `volume` preserves the `L¹` integral of `|g|`. -/
theorem integral_abs_sub_left
    (g : SpatialPoint → ℝ)
    (x : SpatialPoint) :
    (∫ z : SpatialPoint, |g (x - z)|) = ∫ y : SpatialPoint, |g y| :=
  integral_sub_left_eq_self (fun y : SpatialPoint => |g y|) (volume : Measure SpatialPoint) x

/-- Pointwise domination of the mollified integrand by `(a ^ 3)⁻¹ * |g (x - z)|` for `0 < a`,
using `0 ≤ rho_a z ≤ (a ^ 3)⁻¹` from `KerRealScaledProfileValues1059`. -/
theorem scaled_profile_mul_abs_le
    (a : ℝ) (ha : 0 < a) (g : SpatialPoint → ℝ) (x z : SpatialPoint) :
    |((a ^ 3)⁻¹ *
        KerRealPoissonProfile1050.profile1045
          (KerRealRadialLaplacian1025.radialQ z / a ^ 2)) * g (x - z)| ≤
      (a ^ 3)⁻¹ * |g (x - z)| := by
  rw [abs_mul, abs_of_nonneg (KerRealScaledProfileValues1059.scaled_profile_nonneg a ha z)]
  exact mul_le_mul_of_nonneg_right
    (KerRealScaledProfileValues1059.scaled_profile_le a ha z) (abs_nonneg (g (x - z)))

/-- Every-center integrability of the mollified product `z ↦ rho_a z * g (x - z)`
for `0 < a` and `hg : Integrable g volume`. -/
theorem scaled_profile_mul_integrable
    (a : ℝ) (ha : 0 < a) (g : SpatialPoint → ℝ)
    (hg : Integrable g (volume : Measure SpatialPoint))
    (x : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (fun z : SpatialPoint => rho z * g (x - z)) (volume : Measure SpatialPoint) := by
  intro rho
  refine Integrable.mono' ((sub_left_abs_integrable g hg x).const_mul (a ^ 3)⁻¹) ?_ ?_
  · exact ((KerRealScaledProfileSmooth1057.scaled_profile_contDiff a).continuous.aestronglyMeasurable).mul
      (sub_left_integrable g hg x).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun z => ?_)
    rw [Real.norm_eq_abs]
    exact scaled_profile_mul_abs_le a ha g x z

/-- Every-center absolute integral bound
`∫ z, |rho_a z * g (x - z)| ≤ (a ^ 3)⁻¹ * ∫ y, |g y|`. -/
theorem scaled_profile_mul_abs_integral_le
    (a : ℝ) (ha : 0 < a) (g : SpatialPoint → ℝ)
    (hg : Integrable g (volume : Measure SpatialPoint))
    (x : SpatialPoint) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    (∫ z : SpatialPoint, |rho z * g (x - z)|) ≤
      (a ^ 3)⁻¹ * (∫ y : SpatialPoint, |g y|) := by
  intro rho
  have hmono :
      (∫ z : SpatialPoint, |rho z * g (x - z)|) ≤
        ∫ z : SpatialPoint, (a ^ 3)⁻¹ * |g (x - z)| := by
    exact integral_mono
      (scaled_profile_mul_integrable a ha g hg x).abs
      ((sub_left_abs_integrable g hg x).const_mul (a ^ 3)⁻¹)
      (fun z => scaled_profile_mul_abs_le a ha g x z)
  calc
    (∫ z : SpatialPoint, |rho z * g (x - z)|)
        ≤ ∫ z : SpatialPoint, (a ^ 3)⁻¹ * |g (x - z)| := hmono
    _ = (a ^ 3)⁻¹ * (∫ z : SpatialPoint, |g (x - z)|) := by
        rw [integral_const_mul]
    _ = (a ^ 3)⁻¹ * (∫ y : SpatialPoint, |g y|) := by
        rw [integral_abs_sub_left g x]

/-- Identification of the literal integral `x ↦ ∫ z, rho_a z * g (x - z)` with
`MeasureTheory.convolution` under `ContinuousLinearMap.lsmul ℝ ℝ`. -/
theorem scaled_profile_convolution_eq
    (a : ℝ) (g : SpatialPoint → ℝ) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    MeasureTheory.convolution rho g (ContinuousLinearMap.lsmul ℝ ℝ)
      (volume : Measure SpatialPoint) =
      (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * g (x - z)) := by
  intro rho
  funext x
  simpa only [smul_eq_mul] using
    (MeasureTheory.convolution_lsmul (μ := (volume : Measure SpatialPoint))
      (f := rho) (g := g) (x := x))

/-- Global `C^∞` smoothness of the literal mollifier convolution integral
`x ↦ ∫ z, rho_a z * g (x - z)` for `0 < a` and `hg : Integrable g volume`. -/
theorem scaled_profile_convolution_contDiff
    (a : ℝ) (ha : 0 < a) (g : SpatialPoint → ℝ)
    (hg : Integrable g (volume : Measure SpatialPoint)) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * g (x - z)) := by
  intro rho
  rw [← scaled_profile_convolution_eq a g]
  exact (KerRealScaledProfileSmooth1057.hasCompactSupport_scaled_profile a ha).contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ)
    (KerRealScaledProfileSmooth1057.scaled_profile_contDiff a)
    hg.locallyIntegrable

theorem bounded_mollifier_convolution
    (a : ℝ) (ha : 0 < a) (g : SpatialPoint → ℝ)
    (hg : Integrable g (volume : Measure SpatialPoint)) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    (∀ x : SpatialPoint,
      Integrable (fun z => rho z * g (x - z)) (volume : Measure SpatialPoint) ∧
      (∫ z : SpatialPoint, |rho z * g (x - z)|) ≤
        (a ^ 3)⁻¹ * (∫ y : SpatialPoint, |g y|)) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * g (x - z)) := by
  refine ⟨fun x => ⟨scaled_profile_mul_integrable a ha g hg x,
    scaled_profile_mul_abs_integral_le a ha g hg x⟩,
    scaled_profile_convolution_contDiff a ha g hg⟩
end KerRealBoundedMollifierConvolution1062
