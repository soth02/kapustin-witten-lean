import Dense03Data
open KWCPhys363
open scoped Matrix BigOperators
namespace Dense03

theorem mul_t_row3 (M : Mat24) (c : Fin 24) :
    ((kr Kmat0 adXf + kr Kmat1 adYf + kr Kmat2 adT) * M) 3 c = M 8 c - M 22 c := by
  norm_num [Matrix.one_apply, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ, kr, slot, fibre,
    Kmat0, Kmat1, Kmat2, signedMatrix, adXf, adYf, adT, Fin.coe_ofNat_eq_mod]
  rfl
theorem mul_tt_row3 (M : Mat24) (c : Fin 24) :
    (kr Kmat2 adT * M) 3 c = 0 := by
  norm_num [Matrix.one_apply, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ, kr, slot, fibre,
    Kmat2, signedMatrix, adT, Fin.coe_ofNat_eq_mod]
theorem mul_x_row3 (M : Mat24) (c : Fin 24) : (X * M) 3 c = M 18 c := by
  norm_num [Matrix.one_apply, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ, X, Nx, kr, slot, fibre,
    signedMatrix, Fin.coe_ofNat_eq_mod] <;> rfl
theorem mul_y_row3 (M : Mat24) (c : Fin 24) : (Y * M) 3 c = -M 9 c := by
  norm_num [Matrix.one_apply, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ, Y, Nw, kr, slot, fibre,
    signedMatrix, Fin.coe_ofNat_eq_mod] <;> rfl
theorem mul_y_row18 (M : Mat24) (c : Fin 24) : (Y * M) 18 c = M 0 c := by
  norm_num [Matrix.one_apply, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ, Y, Nw, kr, slot, fibre,
    signedMatrix, Fin.coe_ofNat_eq_mod] <;> rfl
theorem mul_l_row9 (M : Mat24) (c : Fin 24) : (L * M) 9 c = 0 := by
  norm_num [Matrix.one_apply, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ, L, kr, slot, fibre,
    adT, Fin.coe_ofNat_eq_mod]
theorem mul_tx_row9 (M : Mat24) (c : Fin 24) :
    ((kr Kmat0 adXf + kr Kmat1 adYf) * M) 9 c = M 14 c - M 16 c := by
  norm_num [Matrix.one_apply, Fin.ext_iff, Matrix.mul_apply, Fin.sum_univ_succ, kr, slot, fibre,
    Kmat0, Kmat1, signedMatrix, adXf, adYf, Fin.coe_ofNat_eq_mod]
  rfl

set_option maxHeartbeats 800000 in
theorem meridian_row3 (h r : ℝ) (c : Fin 24) :
    ZPN209.litN h r 3 c =
      (if c = 3 then 2 * r^4 else 0) +
      (if c = 13 ∨ c = 17 then (16 / 3 : ℝ) * r * h^3 else 0) := by
  rw [CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_assoc, mul_t_row3, mul_tt_row3, mul_x_row3, mul_y_row3,
    mul_y_row18, mul_l_row9, mul_tx_row9]
  fin_cases c <;> norm_num [Matrix.one_apply, Fin.ext_iff, kr, slot, fibre, Kmat0, Kmat1, Kmat2,
    signedMatrix, adXf, adYf, adT, X, Y, L, Nx, Nw, Fin.coe_ofNat_eq_mod] <;> ring

end Dense03
