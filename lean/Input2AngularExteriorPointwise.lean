import Input2AngularTables
import Input2ExteriorComplexPSD

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace Input2AngularForm

private theorem act_shift (P B : M) (x : F)
    (entry : ∀ i j, P i j = B i j + (if i=j then 9/16 else 0)) :
    act P x = act B x + (9/16 : ℝ) • x := by
  apply (WithLp.equiv 2 (Fin 4 → ℂ)).injective
  funext i
  change (∑ j, (P i j : ℂ) * x j) = (∑ j, (B i j : ℂ) * x j) + (9/16 : ℝ) • x i
  simp_rw [entry]
  fin_cases i <;> simp [Fin.sum_univ_four,Complex.real_smul] <;> ring

private theorem re_self (x : F) : (⟪x,(9/16 : ℝ) • x⟫_ℂ).re = (9/16 : ℝ) * ‖x‖^2 := by
  calc
    _ = ⟪x,(9/16 : ℝ) • x⟫_ℝ := (real_inner_eq_re_inner ℂ x _).symm
    _ = _ := by rw [real_inner_smul_right, real_inner_self_eq_norm_sq]

theorem gap_from_completion {k b r s : ℝ} (hb : 0 < b) (hr : 0 < r)
    (hr2 : r^2 = 1-b^2) (hs : s^2 = 2) (x y : F)
    (hpos : 0 ≤ (⟪x,act (tabB k b r s) x⟫_ℂ).re) :
    (9/16 : ℝ)*‖x‖^2 + (2*(⟪y,act (tabQ k b r s) x⟫_ℂ).re +
      (⟪x,act (tabQp k b r s) x⟫_ℂ).re) ≤ ‖act (tabA k b r s) y + act (tabV k b r s) x‖^2 := by
  have h := completion k b r s hb hr hr2 hs x y
  rw [act_shift _ _ x (shift_entry k b r s), inner_add_right, Complex.add_re, re_self] at h
  linarith only [h, hpos, sq_nonneg ‖act (tabS k b r s) y + act (tabW k b r s) x‖]

theorem pointwise_exterior (k b : ℝ) (hk : k ≤ -1 ∨ 2 ≤ k) (hb : b ∈ Set.Ioo (0:ℝ) 1)
    (x y : F) :
    let r := Real.sqrt (1-b^2)
    let s := Real.sqrt 2
    (9/16 : ℝ)*‖x‖^2 + (2*(⟪y,act (tabQ k b r s) x⟫_ℂ).re +
      (⟪x,act (tabQp k b r s) x⟫_ℂ).re) ≤ ‖act (tabA k b r s) y + act (tabV k b r s) x‖^2 := by
  apply gap_from_completion hb.1 (Input2B4ShiftEntries601.rho_pos b hb)
    (Input2B4ShiftEntries601.rho_sq b hb) (Real.sq_sqrt (by norm_num))
  exact Input2ExteriorComplexPSD.literal_complex_psd b k hb.1 hb.2 hk _ _ _ rfl rfl rfl x

end Input2AngularForm
