import CPhysMeridianPotentialLowerBound161
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysMeridianLowerBoundCompletion584
open KWCPhys363 CPhysMeridianPotentialLowerBound161

-- The original C24 coordinate vector of the submitted W13 application.
noncomputable def e0 : C24 := fun i => if i = 0 then 1 else 0

theorem e0_nonzero : e0 ≠ 0 := by
  intro he
  have hc := congrFun he (0 : Fin 24)
  norm_num [e0] at hc

theorem e0_norm_zero : ‖e0 0‖ = 1 := by
  simp [e0]

-- Single-index sum: only the coordinate 0 contributes to `square`.
theorem e0_square : square e0 = 1 := by
  unfold square
  rw [Finset.sum_eq_single (0 : Fin 24)]
  · rw [e0_norm_zero]; norm_num
  · intro b _ hb
    simp [e0, hb]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

theorem e0_square_ne_two : square e0 ≠ 2 := by
  rw [e0_square]; norm_num

-- Explicitly typed alias: the entire unchanged telescope of the frozen statement.
theorem literal_application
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
    (∑ i : Fin 24, star (u i) * mv N u i).re / (h^2 * (q h)^2) :=
  literal_meridian_potential_lower h hh0 hh1 u

-- The unchanged theorem applied at h = 3/5 to the nonzero vector e0.
theorem fixture_lower :
  let h : ℝ := 3 / 5;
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
  (-13 : ℝ) ≤
    (∑ i : Fin 24, star (e0 i) * mv N e0 i).re / (h^2 * (q h)^2) := by
  have hl := literal_meridian_potential_lower (3 / 5) (by norm_num) (by norm_num) e0
  rw [e0_square, mul_one] at hl
  exact hl

-- Same-data form through the accepted child `numerator_bound`.
theorem fixture_lower_numerator : (-13 : ℝ) * square e0 ≤
    cqform (numerator (3 / 5)) e0 / ((3 / 5 : ℝ)^2 * (q (3 / 5))^2) :=
  numerator_bound (3 / 5) (by norm_num) (by norm_num) e0

theorem P4_nonzero_entry : P4 0 0 = 2 := by norm_num [P4]
theorem P4_changed_entry_rejected : P4 0 0 ≠ 3 := by norm_num [P4]
theorem signed_entry_positive : txTable 0 23 = 1 := by
  norm_num [txTable, Fin.coe_ofNat_eq_mod]
theorem signed_entry_nonmember : txTable 0 23 ≠ -1 := by
  norm_num [txTable, Fin.coe_ofNat_eq_mod]
end CPhysMeridianLowerBoundCompletion584
