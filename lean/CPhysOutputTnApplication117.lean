import CPhysOutputTnPrincipalSplit115

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysOutputTnApplication117
open KWCPhys363

theorem extend_zero (h : ℝ) : extend (0 : P) h = 0 := by
  simp [extend]

theorem heightDeriv_zero (h : ℝ) : heightDeriv (0 : P) h = 0 := by
  funext k
  simp [heightDeriv, extend_zero]

theorem angular_zero (n : ℤ) (h : ℝ) : angular n (0 : P) h = 0 := by
  funext k
  simp [angular, extend_zero, mv]

theorem Tn_zero (n : ℤ) (h : ℝ) : Tn n (0 : P) h = 0 := by
  funext k
  simp [Tn, heightDeriv_zero, angular_zero, extend_zero, mv]

/-- The importing application keeps every height guard and the arbitrary signed mode. -/
theorem importing_application (n : ℤ) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    Tn n (0 : P) h =
      ((-(s h) : ℝ) : ℂ) • mv X (heightDeriv (0 : P) h) +
        mv ((M h).transpose * C h)
          (angular n (0 : P) h + (a h : ℂ) • mv L (extend (0 : P) h)) +
        mv ((M h).transpose * V0 h) (extend (0 : P) h) :=
  CPhysOutputTnPrincipalSplit115.Tn_principal_split n 0 h hh0 hh1

theorem consistency_instance (n : ℤ) :
    Tn n (0 : P) (1 / 2) = 0 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by
  exact ⟨Tn_zero n _, by norm_num, by norm_num⟩

theorem boundary_guards :
    ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < 1) ∧
    ¬ (0 < (1 : ℝ) ∧ (1 : ℝ) < 1) := by norm_num

end CPhysOutputTnApplication117
