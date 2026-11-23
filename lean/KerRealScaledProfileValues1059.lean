import KerRealPoissonProfile1050
import KerRealRadialLaplacian1025
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices
namespace KerRealScaledProfileValues1059

/-- The Euclidean squared radius `radialQ` on `SpatialPoint = Fin 3 → ℝ` is even. -/
theorem radialQ_neg (z : SpatialPoint) :
    KerRealRadialLaplacian1025.radialQ (-z) = KerRealRadialLaplacian1025.radialQ z := by
  simp only [KerRealRadialLaplacian1025.radialQ, Fin.sum_univ_three, Pi.neg_apply]
  ring

/-- The Euclidean squared radius `radialQ` vanishes at the origin `0 : SpatialPoint`. -/
theorem radialQ_zero : KerRealRadialLaplacian1025.radialQ 0 = 0 := by
  simp only [KerRealRadialLaplacian1025.radialQ, Fin.sum_univ_three, Pi.zero_apply]
  ring

/-- Pointwise nonnegativity of the fixed scaled profile for `0 < a`. -/
theorem scaled_profile_nonneg (a : ℝ) (ha : 0 < a) (z : SpatialPoint) :
    0 ≤ (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ z / a ^ 2) := by
  have ha3 : 0 ≤ (a ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg ha.le 3)
  have hb := (KerRealPoissonProfile1050.profile1045_bounds
    (KerRealRadialLaplacian1025.radialQ z / a ^ 2)).1
  exact mul_nonneg ha3 hb

/-- Pointwise evenness (`z ↦ -z` symmetry) of the fixed scaled profile. -/
theorem scaled_profile_even (a : ℝ) (z : SpatialPoint) :
    (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ (-z) / a ^ 2) =
      (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ z / a ^ 2) := by
  rw [radialQ_neg]

/-- Uniform pointwise upper bound `(a ^ 3)⁻¹` of the fixed scaled profile for `0 < a`. -/
theorem scaled_profile_le (a : ℝ) (ha : 0 < a) (z : SpatialPoint) :
    (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ z / a ^ 2) ≤ (a ^ 3)⁻¹ := by
  have ha3 : 0 ≤ (a ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg ha.le 3)
  have hb := (KerRealPoissonProfile1050.profile1045_bounds
    (KerRealRadialLaplacian1025.radialQ z / a ^ 2)).2
  exact mul_le_of_le_one_right ha3 hb

/-- Value of the fixed scaled profile at the origin `z = 0`. -/
theorem scaled_profile_zero (a : ℝ) :
    (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ 0 / a ^ 2) = (a ^ 3)⁻¹ := by
  rw [radialQ_zero, zero_div, KerRealPoissonProfile1050.profile1045_zero, mul_one]

theorem scaled_profile_pointwise (a : ℝ) (ha : 0 < a) :
    (∀ z : SpatialPoint, 0 ≤ (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ z / a ^ 2)) ∧
    (∀ z : SpatialPoint, (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ (-z) / a ^ 2) =
      (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ z / a ^ 2)) ∧
    (∀ z : SpatialPoint, (a ^ 3)⁻¹ * KerRealPoissonProfile1050.profile1045
      (KerRealRadialLaplacian1025.radialQ z / a ^ 2) ≤ (a ^ 3)⁻¹) :=
  ⟨scaled_profile_nonneg a ha, scaled_profile_even a, scaled_profile_le a ha⟩

end KerRealScaledProfileValues1059
