import Input2ExceptionalGeometryK0Verified
import Input2ExceptionalGeometryK1Verified
import Input2PhysicalFourGap

set_option autoImplicit false
open scoped ContDiff
namespace Input2ConeComparison

theorem four_all_modes (k : ℤ) : FourGap k := by
  by_cases hk : k ≤ -1 ∨ 2 ≤ k
  · exact four_exterior_gap k hk
  by_cases hz : k=0
  · subst k
    obtain ⟨A,V,hA,hV,hgap⟩ := Input2CorrectedIntegration.corrected_integrated ((0 : ℤ) : ℝ)
      (Input2ExceptionalGeometryK0.coeff (Real.sqrt 2)) (Input2ExceptionalGeometryK0.coeff_symm _) (by simpa only [Int.cast_zero,Int.cast_one] using Input2ExceptionalGeometryK0.actual_psd)
    intro ψ hψ hs
    have h := hgap ψ hψ hs
    simp only [hA,hV,four_matrix_principal,four_matrix_potential,Complex.ofReal_intCast] at h
    exact h
  have hz : k=1 := by omega
  subst k
  obtain ⟨A,V,hA,hV,hgap⟩ := Input2CorrectedIntegration.corrected_integrated ((1 : ℤ) : ℝ)
    (Input2ExceptionalGeometryK1.coeff (Real.sqrt 2)) (Input2ExceptionalGeometryK1.coeff_symm _) (by simpa only [Int.cast_zero,Int.cast_one] using Input2ExceptionalGeometryK1.actual_psd)
  intro ψ hψ hs
  have h := hgap ψ hψ hs
  simp only [hA,hV,four_matrix_principal,four_matrix_potential,Complex.ofReal_intCast] at h
  exact h

end Input2ConeComparison
