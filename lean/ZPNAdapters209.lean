import ZPNDefs209
import Mathlib.Tactic.Module
set_option autoImplicit false
open scoped Matrix BigOperators
open KWCPhys363
namespace ZPN209
noncomputable def litTx (h r : ℝ) : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def litTt (h r : ℝ) : Mat24 := kr Kmat2 adT
noncomputable def litH (h r : ℝ) : Mat24 := q h • G - (2 * p h) • L
noncomputable def litB0 (h r : ℝ) : Mat24 := p h • (litTx h r) + (1 + 3 * h ^ 2) • (litTt h r)
noncomputable def litAc (h r : ℝ) : Mat24 := h ^ 2 • (Y * (litH h r)) - (h * r) • (X * Y * (litH h r)) +
        (h • (1 : Mat24) - r • X) * (r • (litB0 h r)) -
        (h * r * q h / 2) • (1 : Mat24)
noncomputable def litbs (h r : ℝ) : ℝ := -2 * h ^ 2 * q h - p h * (q h + 2 * h ^ 2 / 3)
noncomputable def litcs (h r : ℝ) : ℝ := 6 * h ^ 2 * q h -
      (1 + 3 * h ^ 2) * (q h + 2 * h ^ 2 / 3)
noncomputable def litJc (h r : ℝ) : Mat24 := (h ^ 2 * r ^ 2 * q h) • (X * Y * (litH h r)) -
        (h ^ 3 * r * q h) • (Y * (litH h r)) +
        ((16 / 3 : ℝ) * h ^ 3 * r ^ 2) •
          ((h • (X * Y) + r • Y) * L) -
        (2 * h ^ 2 * r ^ 2 * q h) • (litB0 h r) +
        (h * r * q h * (1 - 2 * h ^ 2)) • (X * (litB0 h r)) +
        r ^ 2 • ((p h • (1 : Mat24) + (h * r) • X) *
          ((litbs h r) • (litTx h r) + (litcs h r) • (litTt h r))) +
        (h ^ 3 * r * (q h) ^ 2 / 2) • X
noncomputable def litBbar (h r : ℝ) : Mat24 := r ^ 2 • (litTx h r) + (r ^ 2 + 4 * h ^ 2) • (litTt h r)
noncomputable def litQbar (h r : ℝ) : ℝ := r ^ 2 + 4 * h ^ 2 / 3
noncomputable def litN (h r : ℝ) : Mat24 := (-8 * h ^ 2 * (litQbar h r)) • (litTt h r) + ((litQbar h r) + 8 * h ^ 2 / 3) • (litBbar h r) -
        (16 * r * h ^ 3 / 3) • (Y * L) -
        (16 * h ^ 4 / 3) • (X * Y * L) +
        X * ((2 * r * h * (litQbar h r)) • ((litTx h r) + (litTt h r)) - (2 * r * h) • (litBbar h r)) +
        Y * ((2 * r * h * (litQbar h r)) • (L * (litTx h r) - (litTx h r) * L) -
          (2 * r * h) • (L * (litBbar h r) - (litBbar h r) * L)) +
        (litBbar h r) * (litBbar h r)
noncomputable def litDelta (h r : ℝ) : Mat24 := (litAc h r).transpose * (litAc h r) - (litJc h r) + h ^ 2 • ((litH h r) * (litH h r)) -
      (h ^ 2 * r ^ 2 * (q h) ^ 2 / 4) • (1 : Mat24) - r ^ 2 • (litN h r)
theorem adapter_Ac (h r : ℝ) : litAc h r = aa h r := by
    dsimp only [litAc, litTx, litTt, litH, litB0, ZPN209.aa, ZPN209.yh, ZPN209.xyh,
      ZPN209.xb, ZPN209.hh, ZPN209.bb, ZPN209.xx, ZPN209.yy, ZPN209.gg,
      ZPN209.ll, ZPN209.tx, ZPN209.tt]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    module

theorem adapter_Jc (h r : ℝ) : litJc h r = jj h r := by
    dsimp only [litJc, litTx, litTt, litH, litB0, litbs, litcs, ZPN209.jj, ZPN209.yh, ZPN209.xyh,
      ZPN209.xb, ZPN209.yl, ZPN209.xyl, ZPN209.xtx, ZPN209.xtt,
      ZPN209.hh, ZPN209.bb, ZPN209.xx, ZPN209.yy, ZPN209.gg,
      ZPN209.ll, ZPN209.tx, ZPN209.tt, ZPN209.bs, ZPN209.cs]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    module

theorem adapter_N (h r : ℝ) : litN h r = nn h r := by
    dsimp only [litN, litTx, litTt, litBbar, litQbar, ZPN209.nn, ZPN209.bc, ZPN209.yl,
      ZPN209.xyl, ZPN209.xtx, ZPN209.xtt, ZPN209.xbc, ZPN209.yctx,
      ZPN209.ycbc, ZPN209.comtx, ZPN209.combc, ZPN209.ltx, ZPN209.txl,
      ZPN209.lbc, ZPN209.bcl, ZPN209.bcsq, ZPN209.qb, ZPN209.xx,
      ZPN209.yy, ZPN209.ll, ZPN209.tx, ZPN209.tt]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    module

theorem adapter_Delta (h r : ℝ) : litDelta h r = dd h r := by
  unfold litDelta
  rw [adapter_Ac, adapter_Jc, adapter_N]
  rfl
end ZPN209
