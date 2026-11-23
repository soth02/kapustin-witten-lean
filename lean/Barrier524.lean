import Seam524
set_option autoImplicit false
namespace KWGT231BarB

noncomputable def psi (R M0 M2 : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (M0 / R ^ 2) * (x 0 ^ 2 + x 1 ^ 2 + 3 * R * x 2 - 2 * x 2 ^ 2) +
    (M2 / 2) * x 2 * (R - x 2)

theorem deriv_quad (a b c s : ℝ) :
    deriv (fun t : ℝ => a * t ^ 2 + b * t + c) s = 2 * a * s + b := by
  convert ((((hasDerivAt_id s).pow 2).const_mul a).add
    ((hasDerivAt_id s).const_mul b)).add_const c |>.deriv using 1 <;> simp only [id_eq] <;> ring

theorem deriv_linear (a b s : ℝ) : deriv (fun t : ℝ => a * t + b) s = a := by
  simpa using (((hasDerivAt_id s).const_mul a).add_const b).deriv

theorem d2_of_quad (v : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ)
    (a b c : ℝ) (hv : ∀ t, v (Function.update x i t) = a * t ^ 2 + b * t + c) :
    d2 v i x = 2 * a := by
  unfold d2
  simp only [hv, deriv_quad]
  exact deriv_linear (2*a) b (x i)

theorem d2_psi_zero (R M0 M2 : ℝ) (x : Fin 3 → ℝ) :
    d2 (psi R M0 M2) 0 x = 2 * (M0 / R ^ 2) := by
  apply d2_of_quad _ _ _ _ 0
    ((M0 / R ^ 2) * (x 1 ^ 2 + 3 * R * x 2 - 2 * x 2 ^ 2) + (M2/2)*x 2*(R-x 2))
  intro t; simp [psi]; ring

theorem d2_psi_one (R M0 M2 : ℝ) (x : Fin 3 → ℝ) :
    d2 (psi R M0 M2) 1 x = 2 * (M0 / R ^ 2) := by
  apply d2_of_quad _ _ _ _ 0
    ((M0 / R ^ 2) * (x 0 ^ 2 + 3 * R * x 2 - 2 * x 2 ^ 2) + (M2/2)*x 2*(R-x 2))
  intro t; simp [psi]; ring

theorem d2_psi_two (R M0 M2 : ℝ) (x : Fin 3 → ℝ) :
    d2 (psi R M0 M2) 2 x = 2 * (-2 * (M0 / R ^ 2) - M2/2) := by
  apply d2_of_quad _ _ _ _ (3*R*(M0/R^2)+(M2/2)*R)
    ((M0/R^2)*(x 0^2+x 1^2))
  intro t; simp [psi]; ring

theorem claplace_psi (R M0 M2 : ℝ) (x : Fin 3 → ℝ) :
    claplace (psi R M0 M2) x = -M2 := by
  simp only [claplace, Fin.sum_univ_succ, d2_psi_zero, d2_psi_one, d2_psi_two]
  norm_num [d2_psi_zero, d2_psi_one, d2_psi_two]; ring

theorem hemisphere_identity (R M0 M2 : ℝ) (hR : R ≠ 0) (x : Fin 3 → ℝ)
    (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = R ^ 2) :
    psi R M0 M2 x - M0 = (3 * M0 / R ^ 2 + M2 / 2) * x 2 * (R - x 2) := by
  unfold psi
  field_simp
  linear_combination 2 * M0 * hx

end KWGT231BarB
