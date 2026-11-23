import CPhysData

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysFrameMatrixActionLinearity108

theorem mv_add_vec (B : KWCPhys363.Mat24) (u w : KWCPhys363.C24) :
    KWCPhys363.mv B (u + w) = KWCPhys363.mv B u + KWCPhys363.mv B w := by
  funext i
  simp only [KWCPhys363.mv, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem mv_smul_vec (B : KWCPhys363.Mat24) (c : ℂ) (u : KWCPhys363.C24) :
    KWCPhys363.mv B (c • u) = c • KWCPhys363.mv B u := by
  funext i
  simp only [KWCPhys363.mv, Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem mv_add_mat (B C : KWCPhys363.Mat24) (u : KWCPhys363.C24) :
    KWCPhys363.mv (B + C) u = KWCPhys363.mv B u + KWCPhys363.mv C u := by
  funext i
  simp only [KWCPhys363.mv, Matrix.add_apply, Complex.ofReal_add,
    add_mul, Finset.sum_add_distrib, Pi.add_apply]

theorem mv_sub_mat (B C : KWCPhys363.Mat24) (u : KWCPhys363.C24) :
    KWCPhys363.mv (B - C) u = KWCPhys363.mv B u - KWCPhys363.mv C u := by
  funext i
  simp only [KWCPhys363.mv, Matrix.sub_apply, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]

theorem mv_smul_mat (r : ℝ) (B : KWCPhys363.Mat24) (u : KWCPhys363.C24) :
    KWCPhys363.mv (r • B) u = (r : ℂ) • KWCPhys363.mv B u := by
  funext i
  simp only [KWCPhys363.mv, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Pi.smul_apply]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

end CPhysFrameMatrixActionLinearity108
