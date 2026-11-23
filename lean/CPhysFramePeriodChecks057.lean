import CPhysFramePeriodicity057

set_option autoImplicit false
namespace CPhysFramePeriodChecks057
open KWCPhys363 CPhysFramePeriodicity057

theorem literal_consumer (alpha : Real) :
    U (2 * Real.pi) = (1 : Mat24) ∧
    U (alpha + 2 * Real.pi) = U alpha :=
  ⟨U_two_pi, U_periodic alpha⟩

theorem negative_consumer (alpha : Real) :
    U (-alpha + 2 * Real.pi) = U (-alpha) := U_periodic (-alpha)

theorem U_zero : U 0 = (1 : Mat24) := by
  have h := U_periodic 0
  simpa only [zero_add, U_two_pi] using h.symm

theorem U_neg_two_pi : U (-(2 * Real.pi)) = (1 : Mat24) := by
  have h := U_periodic (-(2 * Real.pi))
  simpa only [neg_add_cancel, U_zero] using h.symm

theorem j_zero_row (k : Fin 8) : j 0 k = 0 := by
  fin_cases k
  · exact KWCPhysFrame007.j_entry0_0
  · exact KWCPhysFrame007.j_entry0_1
  · exact KWCPhysFrame007.j_entry0_2
  · exact KWCPhysFrame007.j_entry0_3
  · exact KWCPhysFrame007.j_entry0_4
  · exact KWCPhysFrame007.j_entry0_5
  · exact KWCPhysFrame007.j_entry0_6
  · exact KWCPhysFrame007.j_entry0_7

theorem slot_row_one (k : Fin 24) : (G - L) 1 k = 0 := by
  simp only [G, Matrix.sub_apply, Matrix.add_apply, add_sub_cancel_right]
  change j 0 (slot k) * (1 : Mat3) 1 (fibre k) = 0
  rw [j_zero_row, zero_mul]

theorem slot_square_row_one (k : Fin 24) : ((G - L) ^ 2) 1 k = 0 := by
  rw [pow_two, Matrix.mul_apply]
  simp only [slot_row_one, zero_mul, Finset.sum_const_zero]

/-- Signed observable, rather than a norm, discriminates the orientation. -/
theorem U_entry12 (theta : Real) : U theta 1 2 = -Real.sin theta := by
  rw [U_factor, CPhysRodriguesExponential057.slot_factor_exp,
    CPhysRodriguesExponential057.fibre_factor_exp, Matrix.mul_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    slot_row_one, slot_square_row_one, mul_zero, add_zero]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hL : L 1 2 = -1 := by
    norm_num [L, kr, slot, fibre, adT, Matrix.one_apply]
  have hL2 : (L ^ 2) 1 2 = 0 := by
    rw [pow_two, L, KWCPhysFrame007.kr_mul]
    norm_num [kr, slot, fibre, adT, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.one_apply]
  rw [hL, hL2]
  norm_num [Matrix.one_apply, show (1 : Fin 24) ≠ 2 by decide]

theorem U_quarter_entry : U (Real.pi / 2) 1 2 = -1 := by
  rw [U_entry12, Real.sin_pi_div_two]

theorem U_quarter_ne_one : U (Real.pi / 2) ≠ (1 : Mat24) := by
  intro h
  have he := congrArg (fun A : Mat24 => A 1 2) h
  change U (Real.pi / 2) 1 2 = (1 : Mat24) 1 2 at he
  rw [U_quarter_entry] at he
  norm_num [Matrix.one_apply, show (1 : Fin 24) ≠ 2 by decide] at he

theorem quarter_not_periodic : ¬Function.Periodic U (Real.pi / 2) := by
  intro h
  have he := h 0
  rw [zero_add, U_zero] at he
  exact U_quarter_ne_one he

theorem wrong_sine_refuted : ¬(∀ theta : Real, U theta 1 2 = Real.sin theta) := by
  intro h
  have he := h (Real.pi / 2)
  rw [U_quarter_entry, Real.sin_pi_div_two] at he
  norm_num at he

end CPhysFramePeriodChecks057
