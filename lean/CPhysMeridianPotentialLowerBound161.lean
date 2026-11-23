import CPhysMeridianQuadraticForms161
import CPhysMeridianDecomposition161
import CPhysMeridianScalarBound161
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysMeridianPotentialLowerBound161
open KWCPhys363

theorem cqform_add (M N : Mat24) (u : C24) :
    cqform (M + N) u = cqform M u + cqform N u := by
  simp only [cqform_split, rqform_add]
  ring
theorem cqform_smul (a : ℝ) (M : Mat24) (u : C24) :
    cqform (a • M) u = a * cqform M u := by
  simp only [cqform_split, rqform_smul]
  ring
theorem square_nonneg (u : C24) : 0 ≤ square u :=
  Finset.sum_nonneg (fun i _ => sq_nonneg ‖u i‖)

theorem numerator_form_lower (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (u : C24) :
    -(8 * p h + 16 * s h * h) * h^2 * square u ≤ cqform (numerator h) u := by
  obtain ⟨hp, hs, hsq, hq⟩ := height_facts h hh0 hh1
  have h4 := mul_nonneg (sq_nonneg (p h)) (P4_complex_lower u)
  have h0 := mul_nonneg (by positivity : (0 : ℝ) ≤ h^4) (P0_complex_lower u)
  have h2 : -8 * square u ≤ cqform P2 u := by linarith [P2_complex_lower u]
  have h1 : -16 * square u ≤ cqform P1 u := by linarith [P1_complex_lower u]
  have hp2 : 0 ≤ p h * h^2 := mul_nonneg hp.le (sq_nonneg h)
  have hs3 : 0 ≤ s h * h^3 := mul_nonneg hs (by positivity)
  have ha := mul_le_mul_of_nonneg_left h2 hp2
  have hb := mul_le_mul_of_nonneg_left h1 hs3
  rw [numerator_decomposition]
  simp only [cqform_add, cqform_smul]
  linear_combination h4 + h0 + ha + hb

theorem numerator_bound (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (u : C24) :
    (-13 : ℝ) * square u ≤ cqform (numerator h) u / (h^2 * (q h)^2) := by
  apply (le_div_iff₀ (denominator_pos h hh0)).2
  have hs := square_nonneg u
  have hm := mul_le_mul_of_nonneg_right (scalar_margin h hh0 hh1)
    (mul_nonneg (sq_nonneg h) hs)
  have hn := numerator_form_lower h hh0 hh1 u
  linear_combination hm + hn

-- Exact frozen statement. The only change is its proof term.
theorem literal_meridian_potential_lower
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (u : C24) :
  let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
  let Tt : Mat24 := kr Kmat2 adT;
  let B0 : Mat24 := p h • Tx + (1 + 3 * h^2) • Tt;
  let N : Mat24 :=
    (-8 * h^2 * q h) • Tt
      + (q h + 8 * h^2 / 3) • B0
      - (16 * s h * h^3 / 3) • (Y * L)
      - (16 * h^4 / 3) • (X * Y * L)
      + X * ((2 * s h * h * q h) • (Tx + Tt) - (2 * s h * h) • B0)
      + Y * ((2 * s h * h * q h) • (L * Tx - Tx * L)
          - (2 * s h * h) • (L * B0 - B0 * L))
      + B0 * B0;
  (-13 : ℝ) * square u ≤
    (∑ i : Fin 24, star (u i) * mv N u i).re / (h^2 * (q h)^2) := by
  dsimp only
  rw [txTable_literal, ttTable_literal, xTable_literal, yTable_literal, lTable_literal]
  exact numerator_bound h hh0 hh1 u
end CPhysMeridianPotentialLowerBound161
