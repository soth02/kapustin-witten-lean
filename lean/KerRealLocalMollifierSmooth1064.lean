import KerRealBoundedMollifierConvolution1062
import Mathlib.MeasureTheory.Function.LocallyIntegrable
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealLocalMollifierSmooth1064

/-- The literal scaled profile is zero on and outside its quadratic support boundary. -/
theorem scaled_profile_zero (a : ℝ) (ha : 0 < a) (z : SpatialPoint)
    (hz : a ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z) :
    (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ z / a ^ 2) = 0 := by
  rw [KerRealPoissonProfile1050.profile1045_eq_zero_of_one_le
    ((le_div_iff₀ (sq_pos_of_pos ha)).2 (by simpa using hz)), mul_zero]

/-- Pointwise localization; no measurability of the raw function is used here. -/
theorem raw_truncated_product (K : Set SpatialPoint) (g : SpatialPoint → ℝ)
    (a : ℝ) (ha : 0 < a) (x : SpatialPoint)
    (hbuffer : ∀ z : SpatialPoint,
      KerRealRadialLaplacian1025.radialQ z ≤ a ^ 2 → x - z ∈ K) :
    ∀ z : SpatialPoint,
      ((a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)) * g (x - z) =
      ((a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)) * K.indicator g (x - z) := by
  intro z
  by_cases hz : KerRealRadialLaplacian1025.radialQ z ≤ a ^ 2
  · rw [Set.indicator_of_mem (hbuffer z hz)]
  · rw [scaled_profile_zero a ha z (le_of_lt (lt_of_not_ge hz)), zero_mul, zero_mul]

theorem local_mollifier_smooth
    (Omega U K : Set SpatialPoint) (hO : IsOpen Omega) (hU : IsOpen U)
    (hK : IsCompact K) (hKO : K ⊆ Omega)
    (g : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (a : ℝ) (ha : 0 < a)
    (hbuffer : ∀ x ∈ U, ∀ z : SpatialPoint,
      KerRealRadialLaplacian1025.radialQ z ≤ a ^ 2 → x - z ∈ K) :
    let rho : SpatialPoint → ℝ := fun z => (a ^ 3)⁻¹ *
      KerRealPoissonProfile1050.profile1045
        (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    Integrable (K.indicator g) (volume : Measure SpatialPoint) ∧
    (∀ x ∈ U, Integrable (fun z : SpatialPoint => rho z * g (x - z)) volume) ∧
    Set.EqOn (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * g (x-z))
      (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * K.indicator g (x-z)) U ∧
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * g (x-z)) U := by
  intro rho
  have hgK : Integrable (K.indicator g) (volume : Measure SpatialPoint) :=
    (integrable_indicator_iff hK.measurableSet).2 (hg.integrableOn_compact_subset hKO hK)
  have hprod (x : SpatialPoint) (hx : x ∈ U) :
      (fun z : SpatialPoint => rho z * g (x - z)) =
      (fun z : SpatialPoint => rho z * K.indicator g (x - z)) :=
    funext (raw_truncated_product K g a ha x (hbuffer x hx))
  have heq : Set.EqOn (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * g (x-z))
      (fun x : SpatialPoint => ∫ z : SpatialPoint, rho z * K.indicator g (x-z)) U := by
    intro x hx
    exact congrArg (fun f : SpatialPoint → ℝ => ∫ z : SpatialPoint, f z) (hprod x hx)
  refine ⟨hgK, ?_, heq, ?_⟩
  · intro x hx
    rw [hprod x hx]
    exact KerRealBoundedMollifierConvolution1062.scaled_profile_mul_integrable a ha _ hgK x
  · exact (KerRealBoundedMollifierConvolution1062.scaled_profile_convolution_contDiff
      a ha _ hgK).contDiffOn.congr heq

end KerRealLocalMollifierSmooth1064
