import ZPNAdapters209
import CPhysFrame007
import Mathlib.Tactic.Module
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysMeridianQuarticNormalForm237

/-- Literal tensor factors, with the accepted flattening and multiplication order. -/
theorem literal_L_Tt_commute :
    L * kr Kmat2 adT = kr Kmat2 adT * L := by
  unfold L
  rw [KWCPhysFrame007.kr_mul, KWCPhysFrame007.kr_mul]
  simp only [Matrix.one_mul, Matrix.mul_one]

theorem literal_meridian_quartic_normal_form
    (h r : ℝ) :
    let Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
    let Tt : Mat24 := kr Kmat2 adT;
    let T : Mat24 := Tx + Tt;
    let C4 : Mat24 := T + T * T;
    let C2 : Mat24 := (4 : ℝ) • Tx + (4 : ℝ) • (T * Tt + Tt * T);
    let C1 : Mat24 := (-(16 / 3 : ℝ)) • (Y * L) +
      (8 / 3 : ℝ) • (X * Tx) - (16 / 3 : ℝ) • (X * Tt) +
      (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L));
    let C0 : Mat24 := (16 / 3 : ℝ) • Tt -
      (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt);
    ZPN209.litN h r =
      r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 +
        (r * h ^ 3) • C1 + h ^ 4 • C0 := by
  dsimp only [ZPN209.litN, ZPN209.litBbar, ZPN209.litQbar,
    ZPN209.litTx, ZPN209.litTt]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc,
    literal_L_Tt_commute]
  module

end CPhysMeridianQuarticNormalForm237
