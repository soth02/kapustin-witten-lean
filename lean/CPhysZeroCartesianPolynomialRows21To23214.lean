import ZPN7Factor214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace CPhysZeroCartesianPolynomialRows21To23214
theorem literal_cartesian_delta_factor_rows_21_to_23
    (h r : ℝ) (i j : Fin 24)
    (hlo : 21 ≤ i.val) (hhi : i.val < 24) :
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
    let Tt : Mat24 := kr Kmat2 adT;
    let H : Mat24 := q h • G - (2 * p h) • L;
    let B0 : Mat24 := p h • Tx + (1 + 3 * h ^ 2) • Tt;
    let Ac : Mat24 :=
      h ^ 2 • (Y * H) - (h * r) • (X * Y * H) +
        (h • (1 : Mat24) - r • X) * (r • B0) -
        (h * r * q h / 2) • (1 : Mat24);
    let bs : ℝ := -2 * h ^ 2 * q h - p h * (q h + 2 * h ^ 2 / 3);
    let cs : ℝ := 6 * h ^ 2 * q h -
      (1 + 3 * h ^ 2) * (q h + 2 * h ^ 2 / 3);
    let Jc : Mat24 :=
      (h ^ 2 * r ^ 2 * q h) • (X * Y * H) -
        (h ^ 3 * r * q h) • (Y * H) +
        ((16 / 3 : ℝ) * h ^ 3 * r ^ 2) •
          ((h • (X * Y) + r • Y) * L) -
        (2 * h ^ 2 * r ^ 2 * q h) • B0 +
        (h * r * q h * (1 - 2 * h ^ 2)) • (X * B0) +
        r ^ 2 • ((p h • (1 : Mat24) + (h * r) • X) *
          (bs • Tx + cs • Tt)) +
        (h ^ 3 * r * (q h) ^ 2 / 2) • X;
    let Bbar : Mat24 := r ^ 2 • Tx + (r ^ 2 + 4 * h ^ 2) • Tt;
    let Qbar : ℝ := r ^ 2 + 4 * h ^ 2 / 3;
    let N : Mat24 :=
      (-8 * h ^ 2 * Qbar) • Tt + (Qbar + 8 * h ^ 2 / 3) • Bbar -
        (16 * r * h ^ 3 / 3) • (Y * L) -
        (16 * h ^ 4 / 3) • (X * Y * L) +
        X * ((2 * r * h * Qbar) • (Tx + Tt) - (2 * r * h) • Bbar) +
        Y * ((2 * r * h * Qbar) • (L * Tx - Tx * L) -
          (2 * r * h) • (L * Bbar - Bbar * L)) +
        Bbar * Bbar;
    let Delta : Mat24 := Ac.transpose * Ac - Jc + h ^ 2 • (H * H) -
      (h ^ 2 * r ^ 2 * (q h) ^ 2 / 4) • (1 : Mat24) - r ^ 2 • N;
    let Cof : Mat24 := fun u v =>
      match u.val, v.val with
      | 21, 2 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 21, 4 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 21, 11 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | 21, 19 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r - (7 / 3 : ℝ) * h ^ 5 * r
      | 21, 21 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 + (2 / 3 : ℝ) * h ^ 4 + 2 * h ^ 4 * r ^ 2 + (1 / 9 : ℝ) * h ^ 6
      | 22, 3 => r ^ 2 + 2 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 22, 8 => -r ^ 2 + 2 * h ^ 2 + 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 - h ^ 4 * r ^ 2 - (14 / 9 : ℝ) * h ^ 6
      | 22, 17 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 22, 18 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 22, 22 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | 23, 0 => -r ^ 2 - 2 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 23, 7 => r ^ 2 - 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 + 4 * h ^ 4 + h ^ 4 * r ^ 2 + (14 / 9 : ℝ) * h ^ 6
      | 23, 9 => h * r - (2 / 3 : ℝ) * h ^ 3 * r + (7 / 3 : ℝ) * h ^ 5 * r
      | 23, 16 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 23, 23 => -2 * r ^ 4 + 2 * h ^ 2 - 2 * h ^ 2 * r ^ 2 - 4 * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (50 / 9 : ℝ) * h ^ 6
      | _, _ => 0;
    Delta i j = (r ^ 2 + h ^ 2 - 1) * Cof i j := by
  dsimp only
  change ZPN209.litDelta h r i j = (r^2+h^2-1) * ZPN7214.cof h r i j
  rw [ZPN209.adapter_Delta]
  have hi' : i = 21 ∨ i = 22 ∨ i = 23 := by
    simp only [Fin.ext_iff]
    omega
  rcases hi' with rfl | rfl | rfl
  · exact ZPN7214.factor_row_21 h r j
  · exact ZPN7214.factor_row_22 h r j
  · exact ZPN7214.factor_row_23 h r j
end CPhysZeroCartesianPolynomialRows21To23214
