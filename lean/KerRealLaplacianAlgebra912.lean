import KerRealStep5RowA6S2Weight776
set_option autoImplicit false
noncomputable section
namespace KerRealLaplacianAlgebra912

/-- Pure scalar algebra: no differential equation or background is encoded here. -/
theorem weighted_potential_bound (Q u M y r : ℝ) (hy : 0 < y) (hr : 0 ≤ r)
    (hQ : Q ≤ r^2) (hl : Real.exp (-M)*y*r ≤ Real.exp u) :
    Q * Real.exp (-2*u) ≤ Real.exp (2*M) / y^2 := by
  have hc : Real.exp u * Real.exp u * Real.exp (-2*u) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hmc : (Real.exp (-M))^2 * Real.exp (2*M) = 1 := by
    rw [pow_two, ← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 1 <;> ring
  have hsq := mul_self_le_mul_self
    (show 0 ≤ Real.exp (-M)*y*r by positivity) hl
  have hsqE : (Real.exp (-M)*y*r)^2 * Real.exp (-2*u) ≤ 1 := by
    calc
      _ ≤ Real.exp u * Real.exp u * Real.exp (-2*u) := by
        simpa only [pow_two] using
          mul_le_mul_of_nonneg_right hsq (le_of_lt (Real.exp_pos (-2*u)))
      _ = 1 := hc
  have hscaled : (y*r)^2 * Real.exp (-2*u) ≤ Real.exp (2*M) := by
    calc
      _ = ((Real.exp (-M)*y*r)^2 * Real.exp (-2*u))*Real.exp (2*M) := by
        calc
          _ = ((y*r)^2 * Real.exp (-2*u))*
              ((Real.exp (-M))^2 * Real.exp (2*M)) := by rw [hmc]; ring
          _ = _ := by ring
      _ ≤ 1 * Real.exp (2*M) :=
        mul_le_mul_of_nonneg_right hsqE (le_of_lt (Real.exp_pos (2*M)))
      _ = _ := one_mul _
  apply (le_div_iff₀ (sq_pos_of_pos hy)).mpr
  calc
    Q * Real.exp (-2*u) * y^2 ≤ r^2 * (y^2 * Real.exp (-2*u)) := by
      convert mul_le_mul_of_nonneg_right hQ
        (show 0 ≤ y^2 * Real.exp (-2*u) by positivity) using 1 <;> ring
    _ = (y*r)^2 * Real.exp (-2*u) := by ring
    _ ≤ Real.exp (2*M) := hscaled

theorem height_rescale (E y s : ℝ) (hE : 0 ≤ E) (hs : 0 < s)
    (hy : s/2 < y) : E/y^2 ≤ 4*E/s^2 := by
  have hy0 : 0 < y := by linarith
  apply (div_le_div_iff₀ (sq_pos_of_pos hy0) (sq_pos_of_pos hs)).mpr
  have hsq : s^2 ≤ 4*y^2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hsq hE]

end KerRealLaplacianAlgebra912
