import CPhysMeridianQuarticNormalForm237
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense05
set_option maxHeartbeats 800000 in
theorem ndiag (h r : ℝ) : ZPN209.litN h r 5 5 = 2*r^4 + 8*r^2*h^2 + 16*h^4 := by
  rw [CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form]
  simp only [X, Y, L, Matrix.add_mul, Matrix.mul_add, KWCPhysFrame007.kr_mul, Matrix.one_mul, Matrix.mul_one]
  norm_num [kr, slot, fibre, Matrix.mul_apply, Fin.sum_univ_eight, Fin.sum_univ_succ, Fin.coe_ofNat_eq_mod, Kmat0, Kmat1, Kmat2, Nx, Nw, signedMatrix, adT, adXf, adYf]
  simp (config := { decide := true })
  <;> ring
end Dense05
