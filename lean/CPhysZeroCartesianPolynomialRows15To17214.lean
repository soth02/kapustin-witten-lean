import ZPN5Factor214
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace CPhysZeroCartesianPolynomialRows15To17214
theorem literal_cartesian_delta_factor_rows_15_to_17
    (h r : ℝ) (i j : Fin 24)
    (hlo : 15 ≤ i.val) (hhi : i.val < 18) :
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
      | 15, 1 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 15, 5 => -h * r + (2 / 3 : ℝ) * h ^ 3 * r + 3 * h ^ 5 * r
      | 15, 10 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 15, 15 => -2 * r ^ 4 - 2 * h ^ 2 * r ^ 2 + 2 * h ^ 4 * r ^ 2
      | 15, 20 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 16, 0 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 16, 9 => r ^ 2 + 2 * r ^ 4 + 4 * h ^ 2 * r ^ 2 + 3 * h ^ 4 * r ^ 2
      | 16, 14 => r ^ 2 + 2 * r ^ 4 - h ^ 4 * r ^ 2
      | 16, 16 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 16, 23 => -h * r - (10 / 3 : ℝ) * h ^ 3 * r - h ^ 5 * r
      | 17, 3 => h * r - (2 / 3 : ℝ) * h ^ 3 * r - 3 * h ^ 5 * r
      | 17, 13 => -r ^ 2 - 2 * r ^ 4 + h ^ 4 * r ^ 2
      | 17, 17 => -2 * r ^ 4 + h ^ 2 - 2 * h ^ 2 * r ^ 2 - (14 / 3 : ℝ) * h ^ 4 + 10 * h ^ 4 * r ^ 2 + (49 / 9 : ℝ) * h ^ 6
      | 17, 18 => -r ^ 2 - 2 * r ^ 4 - 4 * h ^ 2 * r ^ 2 - 3 * h ^ 4 * r ^ 2
      | 17, 22 => h * r + (10 / 3 : ℝ) * h ^ 3 * r + h ^ 5 * r
      | _, _ => 0;
    Delta i j = (r ^ 2 + h ^ 2 - 1) * Cof i j := by
  dsimp only
  change ZPN209.litDelta h r i j = (r^2+h^2-1) * ZPN5214.cof h r i j
  rw [ZPN209.adapter_Delta]
  have hi' : i = 15 ∨ i = 16 ∨ i = 17 := by
    simp only [Fin.ext_iff]
    omega
  rcases hi' with rfl | rfl | rfl
  · exact ZPN5214.factor_row_15 h r j
  · exact ZPN5214.factor_row_16 h r j
  · exact ZPN5214.factor_row_17 h r j
end CPhysZeroCartesianPolynomialRows15To17214
