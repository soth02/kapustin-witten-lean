import ZPN4Factor214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace CPhysZeroCartesianPolynomialRows12To14214
theorem literal_cartesian_delta_factor_rows_12_to_14
    (h r : ℝ) (i j : Fin 24)
    (hlo : 12 ≤ i.val) (hhi : i.val < 15) :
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
      | 12, 2 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 12, 4 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 12, 11 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 12, 12 => -2 * r ^ 4 - 2 * h ^ 2 * r ^ 2 + 2 * h ^ 4 * r ^ 2
      | 12, 19 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 13, 3 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 13, 8 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 13, 13 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 13, 17 => -r ^ 2 - 2 * r ^ 4 + h ^ 4 * r ^ 2
      | 13, 18 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 14, 0 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 14, 7 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | 14, 9 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 14, 14 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 14, 16 => r ^ 2 + 2 * r ^ 4 - h ^ 4 * r ^ 2
      | _, _ => 0;
    Delta i j = (r ^ 2 + h ^ 2 - 1) * Cof i j := by
  dsimp only
  change ZPN209.litDelta h r i j = (r^2+h^2-1) * ZPNRows12To14214.cof h r i j
  rw [ZPN209.adapter_Delta]
  have hi' : i = 12 ∨ i = 13 ∨ i = 14 := by
    simp only [Fin.ext_iff]
    omega
  rcases hi' with rfl | rfl | rfl
  · exact ZPNRows12To14214.factor_row_12 h r j
  · exact ZPNRows12To14214.factor_row_13 h r j
  · exact ZPNRows12To14214.factor_row_14 h r j
end CPhysZeroCartesianPolynomialRows12To14214
