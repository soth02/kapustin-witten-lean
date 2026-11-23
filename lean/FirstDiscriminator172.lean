import GmOffDiagSym159
import UpperFactors169
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmOffDiagGrowingColumnSixJet172

theorem rp_one_expansion (y x : ℝ) :
    GmOffDiagSym159.Rp 1 (x*y) = (Real.exp (x*y)-Real.exp (-(x*y)))/2 := by
  simp [GmOffDiagSym159.Rp, Real.sinh_eq]

theorem rp_one_first (y x : ℝ) :
    deriv (fun t : ℝ => GmOffDiagSym159.Rp 1 (t*y)) x =
      y * Real.cosh (x*y) := by
  have h := ((hasDerivAt_id x).mul_const y).sinh
  simpa [GmOffDiagSym159.Rp, mul_comm] using h.deriv

theorem inverse_scale (y x : ℝ) (hy : y ≠ 0) :
    (x*y)⁻¹ = (4/y)*GmOffDiagDenominatorSixJet166.t x := by
  unfold GmOffDiagDenominatorSixJet166.t
  by_cases hx : x=0
  · subst x; simp
  · field_simp; ring

theorem guards_member : (0:ℝ)<1 ∧ (1:ℝ)<2 ∧ (1:ℝ)≤1 ∧ (1:ℝ)≤4-1 := by norm_num
theorem guards_nonmember : ¬ ((0:ℝ)<0 ∧ (0:ℝ)<2) := by norm_num

end GmOffDiagGrowingColumnSixJet172
