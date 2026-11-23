import CPhysOutputHermitianSymmetries134
import CPhysCurrentCoefficientDerivative146

set_option autoImplicit false
open scoped Matrix
open KWCPhys363
namespace CPhysZeroMeridianOutputClearing175

theorem H_eq (h : ℝ) :
    q h • G - (2 * p h) • L = q h • CPhysOutputHermitianSymmetries134.F h := by
  have hc : q h * a h = -(2 * p h) := by
    unfold a
    field_simp [CPhysCurrentCoefficientDerivative146.q_ne_zero h]
    ring
  simp only [CPhysOutputHermitianSymmetries134.F, smul_add, smul_smul, hc]
  module

theorem B0_eq (h : ℝ) (hh0 : 0 < h) :
    p h • (kr Kmat0 adXf + kr Kmat1 adYf) +
      (1 + 3 * h ^ 2) • kr Kmat2 adT = (h * q h) • V0 h := by
  have hn : h * q h ≠ 0 :=
    mul_ne_zero (ne_of_gt hh0) (CPhysCurrentCoefficientDerivative146.q_ne_zero h)
  simp only [V0, smul_add, smul_smul, mul_div_cancel₀ _ hn]

theorem literal_zero_output_meridian_clearing
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
    let Tt : Mat24 := kr Kmat2 adT
    let H : Mat24 := q h • G - (2 * p h) • L
    let B0 : Mat24 := p h • Tx + (1 + 3 * h ^ 2) • Tt
    let Ac : Mat24 :=
      (h ^ 2) • (Y * H) - (h * s h) • (X * Y * H) +
        (h • (1 : Mat24) - s h • X) * (s h • B0) -
        (h * s h * q h / 2) • (1 : Mat24)
    Ac = (h * s h * q h) • CPhysOutputHermitianSymmetries134.R h := by
  dsimp only
  rw [H_eq, B0_eq h hh0]
  have hs := CPhysOutputHermitianSymmetries134.s_ne_zero h hh0 hh1
  have hc : (h * s h * q h) * (h / s h) = h ^ 2 * q h := by
    field_simp
    <;> ring
  simp only [CPhysOutputHermitianSymmetries134.R,
    CPhysOutputHermitianSymmetries134.B_formula h hs,
    CPhysOutputHermitianSymmetries134.Pm,
    CPhysOutputHermitianSymmetries134.M_transpose,
    sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
    smul_add, smul_smul, one_mul, hc]
  simp only [mul_assoc]
  module
end CPhysZeroMeridianOutputClearing175
