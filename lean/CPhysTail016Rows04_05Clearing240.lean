import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows04_05Clearing240

theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let d := 1 + z ^ 2
    let b := 1 - z ^ 2
    let k := 3 + 10 * z ^ 2 + 3 * z ^ 4
    let h := 2 * z / d
    0 < d ∧ 0 < b ∧ 0 < k ∧ 0 < h ∧ h < 1 ∧
      p h = b ^ 2 / d ^ 2 ∧ s h = b / d ∧ q h = k / (3 * d ^ 2) := by
  dsimp only
  have hd : 0 < 1 + z ^ 2 := by positivity
  have hb : 0 < 1 - z ^ 2 := by nlinarith
  have hk : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4 := by positivity
  have hp : p (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) ^ 2 / (1 + z ^ 2) ^ 2 := by
    unfold p
    field_simp
    ring
  have hs : s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) := by
    unfold s
    rw [hp, ← div_pow, Real.sqrt_sq (le_of_lt (div_pos hb hd))]
  refine ⟨hd, hb, hk, div_pos (by positivity) hd, ?_, hp, hs, ?_⟩
  · apply (div_lt_one hd).2
    nlinarith [sq_nonneg (z - 1)]
  · unfold q
    field_simp
    ring

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT
noncomputable def T : Mat24 := Tx + Tt
noncomputable def C4 : Mat24 := T + T * T
noncomputable def C2 : Mat24 := (4 : ℝ) • Tx + (4 : ℝ) • (T * Tt + Tt * T)
noncomputable def C1 : Mat24 := (-(16 / 3 : ℝ)) • (Y * L) +
  (8 / 3 : ℝ) • (X * Tx) - (16 / 3 : ℝ) • (X * Tt) +
  (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))
noncomputable def C0 : Mat24 := (16 / 3 : ℝ) • Tt -
  (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)

theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 +
    (r * h ^ 3) • C1 + h ^ 4 • C0 :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem sum24 (f : Fin 24 → ℝ) : (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 + f 20 + f 21 + f 22 + f 23 := by
  simp [Fin.sum_univ_succ]
  ring

theorem slot_0 : slot (⟨0, by decide⟩ : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_0 : fibre (⟨0, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_1 : slot (⟨1, by decide⟩ : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_1 : fibre (⟨1, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_2 : slot (⟨2, by decide⟩ : Fin 24) = (0 : Fin 8) := rfl
theorem fibre_2 : fibre (⟨2, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem slot_3 : slot (⟨3, by decide⟩ : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_3 : fibre (⟨3, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_4 : slot (⟨4, by decide⟩ : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_4 : fibre (⟨4, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_5 : slot (⟨5, by decide⟩ : Fin 24) = (1 : Fin 8) := rfl
theorem fibre_5 : fibre (⟨5, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem slot_6 : slot (⟨6, by decide⟩ : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_6 : fibre (⟨6, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_7 : slot (⟨7, by decide⟩ : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_7 : fibre (⟨7, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_8 : slot (⟨8, by decide⟩ : Fin 24) = (2 : Fin 8) := rfl
theorem fibre_8 : fibre (⟨8, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem slot_9 : slot (⟨9, by decide⟩ : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_9 : fibre (⟨9, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_10 : slot (⟨10, by decide⟩ : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_10 : fibre (⟨10, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_11 : slot (⟨11, by decide⟩ : Fin 24) = (3 : Fin 8) := rfl
theorem fibre_11 : fibre (⟨11, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem slot_12 : slot (⟨12, by decide⟩ : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_12 : fibre (⟨12, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_13 : slot (⟨13, by decide⟩ : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_13 : fibre (⟨13, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_14 : slot (⟨14, by decide⟩ : Fin 24) = (4 : Fin 8) := rfl
theorem fibre_14 : fibre (⟨14, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem slot_15 : slot (⟨15, by decide⟩ : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_15 : fibre (⟨15, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_16 : slot (⟨16, by decide⟩ : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_16 : fibre (⟨16, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_17 : slot (⟨17, by decide⟩ : Fin 24) = (5 : Fin 8) := rfl
theorem fibre_17 : fibre (⟨17, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem slot_18 : slot (⟨18, by decide⟩ : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_18 : fibre (⟨18, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_19 : slot (⟨19, by decide⟩ : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_19 : fibre (⟨19, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_20 : slot (⟨20, by decide⟩ : Fin 24) = (6 : Fin 8) := rfl
theorem fibre_20 : fibre (⟨20, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem slot_21 : slot (⟨21, by decide⟩ : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_21 : fibre (⟨21, by decide⟩ : Fin 24) = (0 : Fin 3) := rfl

theorem slot_22 : slot (⟨22, by decide⟩ : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_22 : fibre (⟨22, by decide⟩ : Fin 24) = (1 : Fin 3) := rfl

theorem slot_23 : slot (⟨23, by decide⟩ : Fin 24) = (7 : Fin 8) := rfl
theorem fibre_23 : fibre (⟨23, by decide⟩ : Fin 24) = (2 : Fin 3) := rfl

theorem entries_Tx_4 (j : Fin 24) : Tx 4 j = if j.val = 21 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 1 = 1
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num


theorem entries_Tt_4 (j : Fin 24) : Tt 4 j = if j.val = 2 then 1 else 0 := by
  fin_cases j
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * -1 = 1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num


theorem entries_T_4 (j : Fin 24) : T 4 j = if j.val = 2 then 1 else if j.val = 21 then 1 else 0 := by
  have he : T = Tx + Tt := by
    unfold T
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_4, entries_Tt_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tx_2 (j : Fin 24) : Tx 2 j = if j.val = 21 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 + 0 * 0 = -1
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num


theorem entries_Tt_2 (j : Fin 24) : Tt 2 j = if j.val = 4 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_T_2 (j : Fin 24) : T 2 j = if j.val = 4 then 1 else if j.val = 21 then -1 else 0 := by
  have he : T = Tx + Tt := by
    unfold T
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_2, entries_Tt_2, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tx_21 (j : Fin 24) : Tx 21 j = if j.val = 2 then -1 else if j.val = 4 then 1 else 0 := by
  fin_cases j
  · change (-1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (-1 : ℝ) * 1 + 0 * 0 = -1
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * -1 = 1
    norm_num
  · change (0 : ℝ) * 1 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num


theorem entries_Tt_21 (j : Fin 24) : Tt 21 j = 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_T_21 (j : Fin 24) : T 21 j = if j.val = 2 then -1 else if j.val = 4 then 1 else 0 := by
  have he : T = Tx + Tt := by
    unfold T
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_21, entries_Tt_21, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_TT : Mat24 := T * T

theorem entries_TT_4 (j : Fin 24) : row_TT 4 j = if j.val = 2 then -1 else if j.val = 4 then 2 else if j.val = 21 then -1 else 0 := by
  have he : row_TT = T * T := by
    unfold row_TT
    rfl
  have ha0 : T 4 (0 : Fin 24) = 0 := entries_T_4 _
  have ha1 : T 4 (1 : Fin 24) = 0 := entries_T_4 _
  have ha2 : T 4 (2 : Fin 24) = 1 := entries_T_4 _
  have ha3 : T 4 (3 : Fin 24) = 0 := entries_T_4 _
  have ha4 : T 4 (4 : Fin 24) = 0 := entries_T_4 _
  have ha5 : T 4 (5 : Fin 24) = 0 := entries_T_4 _
  have ha6 : T 4 (6 : Fin 24) = 0 := entries_T_4 _
  have ha7 : T 4 (7 : Fin 24) = 0 := entries_T_4 _
  have ha8 : T 4 (8 : Fin 24) = 0 := entries_T_4 _
  have ha9 : T 4 (9 : Fin 24) = 0 := entries_T_4 _
  have ha10 : T 4 (10 : Fin 24) = 0 := entries_T_4 _
  have ha11 : T 4 (11 : Fin 24) = 0 := entries_T_4 _
  have ha12 : T 4 (12 : Fin 24) = 0 := entries_T_4 _
  have ha13 : T 4 (13 : Fin 24) = 0 := entries_T_4 _
  have ha14 : T 4 (14 : Fin 24) = 0 := entries_T_4 _
  have ha15 : T 4 (15 : Fin 24) = 0 := entries_T_4 _
  have ha16 : T 4 (16 : Fin 24) = 0 := entries_T_4 _
  have ha17 : T 4 (17 : Fin 24) = 0 := entries_T_4 _
  have ha18 : T 4 (18 : Fin 24) = 0 := entries_T_4 _
  have ha19 : T 4 (19 : Fin 24) = 0 := entries_T_4 _
  have ha20 : T 4 (20 : Fin 24) = 0 := entries_T_4 _
  have ha21 : T 4 (21 : Fin 24) = 1 := entries_T_4 _
  have ha22 : T 4 (22 : Fin 24) = 0 := entries_T_4 _
  have ha23 : T 4 (23 : Fin 24) = 0 := entries_T_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_T_2, entries_T_21, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C4_4 (j : Fin 24) : C4 4 j = if j.val = 4 then 2 else 0 := by
  have he : C4 = T + row_TT := by
    unfold C4
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_T_4, entries_TT_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_TTt : Mat24 := T * Tt

theorem entries_TTt_4 (j : Fin 24) : row_TTt 4 j = if j.val = 4 then 1 else 0 := by
  have he : row_TTt = T * Tt := by
    unfold row_TTt
    rfl
  have ha0 : T 4 (0 : Fin 24) = 0 := entries_T_4 _
  have ha1 : T 4 (1 : Fin 24) = 0 := entries_T_4 _
  have ha2 : T 4 (2 : Fin 24) = 1 := entries_T_4 _
  have ha3 : T 4 (3 : Fin 24) = 0 := entries_T_4 _
  have ha4 : T 4 (4 : Fin 24) = 0 := entries_T_4 _
  have ha5 : T 4 (5 : Fin 24) = 0 := entries_T_4 _
  have ha6 : T 4 (6 : Fin 24) = 0 := entries_T_4 _
  have ha7 : T 4 (7 : Fin 24) = 0 := entries_T_4 _
  have ha8 : T 4 (8 : Fin 24) = 0 := entries_T_4 _
  have ha9 : T 4 (9 : Fin 24) = 0 := entries_T_4 _
  have ha10 : T 4 (10 : Fin 24) = 0 := entries_T_4 _
  have ha11 : T 4 (11 : Fin 24) = 0 := entries_T_4 _
  have ha12 : T 4 (12 : Fin 24) = 0 := entries_T_4 _
  have ha13 : T 4 (13 : Fin 24) = 0 := entries_T_4 _
  have ha14 : T 4 (14 : Fin 24) = 0 := entries_T_4 _
  have ha15 : T 4 (15 : Fin 24) = 0 := entries_T_4 _
  have ha16 : T 4 (16 : Fin 24) = 0 := entries_T_4 _
  have ha17 : T 4 (17 : Fin 24) = 0 := entries_T_4 _
  have ha18 : T 4 (18 : Fin 24) = 0 := entries_T_4 _
  have ha19 : T 4 (19 : Fin 24) = 0 := entries_T_4 _
  have ha20 : T 4 (20 : Fin 24) = 0 := entries_T_4 _
  have ha21 : T 4 (21 : Fin 24) = 1 := entries_T_4 _
  have ha22 : T 4 (22 : Fin 24) = 0 := entries_T_4 _
  have ha23 : T 4 (23 : Fin 24) = 0 := entries_T_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tt_2, entries_Tt_21, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_TtT : Mat24 := Tt * T

theorem entries_TtT_4 (j : Fin 24) : row_TtT 4 j = if j.val = 4 then 1 else if j.val = 21 then -1 else 0 := by
  have he : row_TtT = Tt * T := by
    unfold row_TtT
    rfl
  have ha0 : Tt 4 (0 : Fin 24) = 0 := entries_Tt_4 _
  have ha1 : Tt 4 (1 : Fin 24) = 0 := entries_Tt_4 _
  have ha2 : Tt 4 (2 : Fin 24) = 1 := entries_Tt_4 _
  have ha3 : Tt 4 (3 : Fin 24) = 0 := entries_Tt_4 _
  have ha4 : Tt 4 (4 : Fin 24) = 0 := entries_Tt_4 _
  have ha5 : Tt 4 (5 : Fin 24) = 0 := entries_Tt_4 _
  have ha6 : Tt 4 (6 : Fin 24) = 0 := entries_Tt_4 _
  have ha7 : Tt 4 (7 : Fin 24) = 0 := entries_Tt_4 _
  have ha8 : Tt 4 (8 : Fin 24) = 0 := entries_Tt_4 _
  have ha9 : Tt 4 (9 : Fin 24) = 0 := entries_Tt_4 _
  have ha10 : Tt 4 (10 : Fin 24) = 0 := entries_Tt_4 _
  have ha11 : Tt 4 (11 : Fin 24) = 0 := entries_Tt_4 _
  have ha12 : Tt 4 (12 : Fin 24) = 0 := entries_Tt_4 _
  have ha13 : Tt 4 (13 : Fin 24) = 0 := entries_Tt_4 _
  have ha14 : Tt 4 (14 : Fin 24) = 0 := entries_Tt_4 _
  have ha15 : Tt 4 (15 : Fin 24) = 0 := entries_Tt_4 _
  have ha16 : Tt 4 (16 : Fin 24) = 0 := entries_Tt_4 _
  have ha17 : Tt 4 (17 : Fin 24) = 0 := entries_Tt_4 _
  have ha18 : Tt 4 (18 : Fin 24) = 0 := entries_Tt_4 _
  have ha19 : Tt 4 (19 : Fin 24) = 0 := entries_Tt_4 _
  have ha20 : Tt 4 (20 : Fin 24) = 0 := entries_Tt_4 _
  have ha21 : Tt 4 (21 : Fin 24) = 0 := entries_Tt_4 _
  have ha22 : Tt 4 (22 : Fin 24) = 0 := entries_Tt_4 _
  have ha23 : Tt 4 (23 : Fin 24) = 0 := entries_Tt_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_T_2, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_sum2 : Mat24 := row_TTt + row_TtT

theorem entries_sum2_4 (j : Fin 24) : row_sum2 4 j = if j.val = 4 then 2 else if j.val = 21 then -1 else 0 := by
  have he : row_sum2 = row_TTt + row_TtT := by
    unfold row_sum2
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_TTt_4, entries_TtT_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_inside2 : Mat24 := Tx + row_sum2

theorem entries_inside2_4 (j : Fin 24) : row_inside2 4 j = if j.val = 4 then 2 else 0 := by
  have he : row_inside2 = Tx + row_sum2 := by
    unfold row_inside2
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_4, entries_sum2_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C2_4 (j : Fin 24) : C2 4 j = if j.val = 4 then 8 else 0 := by
  have he : C2 = 4 • row_inside2 := by
    unfold C2
    simp only [row_TT, row_TTt, row_TtT, row_inside2, row_sum2]
    module
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_inside2_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Y_4 (j : Fin 24) : Y 4 j = if j.val = 10 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 1 = -1
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_L_10 (j : Fin 24) : L 10 j = if j.val = 11 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 = -1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num


noncomputable def row_YL : Mat24 := Y * L

theorem entries_YL_4 (j : Fin 24) : row_YL 4 j = if j.val = 11 then 1 else 0 := by
  have he : row_YL = Y * L := by
    unfold row_YL
    rfl
  have ha0 : Y 4 (0 : Fin 24) = 0 := entries_Y_4 _
  have ha1 : Y 4 (1 : Fin 24) = 0 := entries_Y_4 _
  have ha2 : Y 4 (2 : Fin 24) = 0 := entries_Y_4 _
  have ha3 : Y 4 (3 : Fin 24) = 0 := entries_Y_4 _
  have ha4 : Y 4 (4 : Fin 24) = 0 := entries_Y_4 _
  have ha5 : Y 4 (5 : Fin 24) = 0 := entries_Y_4 _
  have ha6 : Y 4 (6 : Fin 24) = 0 := entries_Y_4 _
  have ha7 : Y 4 (7 : Fin 24) = 0 := entries_Y_4 _
  have ha8 : Y 4 (8 : Fin 24) = 0 := entries_Y_4 _
  have ha9 : Y 4 (9 : Fin 24) = 0 := entries_Y_4 _
  have ha10 : Y 4 (10 : Fin 24) = -1 := entries_Y_4 _
  have ha11 : Y 4 (11 : Fin 24) = 0 := entries_Y_4 _
  have ha12 : Y 4 (12 : Fin 24) = 0 := entries_Y_4 _
  have ha13 : Y 4 (13 : Fin 24) = 0 := entries_Y_4 _
  have ha14 : Y 4 (14 : Fin 24) = 0 := entries_Y_4 _
  have ha15 : Y 4 (15 : Fin 24) = 0 := entries_Y_4 _
  have ha16 : Y 4 (16 : Fin 24) = 0 := entries_Y_4 _
  have ha17 : Y 4 (17 : Fin 24) = 0 := entries_Y_4 _
  have ha18 : Y 4 (18 : Fin 24) = 0 := entries_Y_4 _
  have ha19 : Y 4 (19 : Fin 24) = 0 := entries_Y_4 _
  have ha20 : Y 4 (20 : Fin 24) = 0 := entries_Y_4 _
  have ha21 : Y 4 (21 : Fin 24) = 0 := entries_Y_4 _
  have ha22 : Y 4 (22 : Fin 24) = 0 := entries_Y_4 _
  have ha23 : Y 4 (23 : Fin 24) = 0 := entries_Y_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_10, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_negYL : Mat24 := (-16 / 3 : ℝ) • row_YL

theorem entries_negYL_4 (j : Fin 24) : row_negYL 4 j = if j.val = 11 then (-16 / 3 : ℝ) else 0 := by
  have he : row_negYL = (-16 / 3 : ℝ) • row_YL := by
    unfold row_negYL
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_YL_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_X_4 (j : Fin 24) : X 4 j = if j.val = 19 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_Tx_19 (j : Fin 24) : Tx 19 j = if j.val = 12 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 1 = -1
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num


noncomputable def row_XTx : Mat24 := X * Tx

theorem entries_XTx_4 (j : Fin 24) : row_XTx 4 j = if j.val = 12 then -1 else 0 := by
  have he : row_XTx = X * Tx := by
    unfold row_XTx
    rfl
  have ha0 : X 4 (0 : Fin 24) = 0 := entries_X_4 _
  have ha1 : X 4 (1 : Fin 24) = 0 := entries_X_4 _
  have ha2 : X 4 (2 : Fin 24) = 0 := entries_X_4 _
  have ha3 : X 4 (3 : Fin 24) = 0 := entries_X_4 _
  have ha4 : X 4 (4 : Fin 24) = 0 := entries_X_4 _
  have ha5 : X 4 (5 : Fin 24) = 0 := entries_X_4 _
  have ha6 : X 4 (6 : Fin 24) = 0 := entries_X_4 _
  have ha7 : X 4 (7 : Fin 24) = 0 := entries_X_4 _
  have ha8 : X 4 (8 : Fin 24) = 0 := entries_X_4 _
  have ha9 : X 4 (9 : Fin 24) = 0 := entries_X_4 _
  have ha10 : X 4 (10 : Fin 24) = 0 := entries_X_4 _
  have ha11 : X 4 (11 : Fin 24) = 0 := entries_X_4 _
  have ha12 : X 4 (12 : Fin 24) = 0 := entries_X_4 _
  have ha13 : X 4 (13 : Fin 24) = 0 := entries_X_4 _
  have ha14 : X 4 (14 : Fin 24) = 0 := entries_X_4 _
  have ha15 : X 4 (15 : Fin 24) = 0 := entries_X_4 _
  have ha16 : X 4 (16 : Fin 24) = 0 := entries_X_4 _
  have ha17 : X 4 (17 : Fin 24) = 0 := entries_X_4 _
  have ha18 : X 4 (18 : Fin 24) = 0 := entries_X_4 _
  have ha19 : X 4 (19 : Fin 24) = 1 := entries_X_4 _
  have ha20 : X 4 (20 : Fin 24) = 0 := entries_X_4 _
  have ha21 : X 4 (21 : Fin 24) = 0 := entries_X_4 _
  have ha22 : X 4 (22 : Fin 24) = 0 := entries_X_4 _
  have ha23 : X 4 (23 : Fin 24) = 0 := entries_X_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tx_19, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_posXTx : Mat24 := (8 / 3 : ℝ) • row_XTx

theorem entries_posXTx_4 (j : Fin 24) : row_posXTx 4 j = if j.val = 12 then (-8 / 3 : ℝ) else 0 := by
  have he : row_posXTx = (8 / 3 : ℝ) • row_XTx := by
    unfold row_posXTx
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_XTx_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_first1 : Mat24 := row_negYL + row_posXTx

theorem entries_first1_4 (j : Fin 24) : row_first1 4 j = if j.val = 11 then (-16 / 3 : ℝ) else if j.val = 12 then (-8 / 3 : ℝ) else 0 := by
  have he : row_first1 = row_negYL + row_posXTx := by
    unfold row_first1
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_negYL_4, entries_posXTx_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tt_19 (j : Fin 24) : Tt 19 j = if j.val = 11 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * -1 = 1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num


noncomputable def row_XTt : Mat24 := X * Tt

theorem entries_XTt_4 (j : Fin 24) : row_XTt 4 j = if j.val = 11 then 1 else 0 := by
  have he : row_XTt = X * Tt := by
    unfold row_XTt
    rfl
  have ha0 : X 4 (0 : Fin 24) = 0 := entries_X_4 _
  have ha1 : X 4 (1 : Fin 24) = 0 := entries_X_4 _
  have ha2 : X 4 (2 : Fin 24) = 0 := entries_X_4 _
  have ha3 : X 4 (3 : Fin 24) = 0 := entries_X_4 _
  have ha4 : X 4 (4 : Fin 24) = 0 := entries_X_4 _
  have ha5 : X 4 (5 : Fin 24) = 0 := entries_X_4 _
  have ha6 : X 4 (6 : Fin 24) = 0 := entries_X_4 _
  have ha7 : X 4 (7 : Fin 24) = 0 := entries_X_4 _
  have ha8 : X 4 (8 : Fin 24) = 0 := entries_X_4 _
  have ha9 : X 4 (9 : Fin 24) = 0 := entries_X_4 _
  have ha10 : X 4 (10 : Fin 24) = 0 := entries_X_4 _
  have ha11 : X 4 (11 : Fin 24) = 0 := entries_X_4 _
  have ha12 : X 4 (12 : Fin 24) = 0 := entries_X_4 _
  have ha13 : X 4 (13 : Fin 24) = 0 := entries_X_4 _
  have ha14 : X 4 (14 : Fin 24) = 0 := entries_X_4 _
  have ha15 : X 4 (15 : Fin 24) = 0 := entries_X_4 _
  have ha16 : X 4 (16 : Fin 24) = 0 := entries_X_4 _
  have ha17 : X 4 (17 : Fin 24) = 0 := entries_X_4 _
  have ha18 : X 4 (18 : Fin 24) = 0 := entries_X_4 _
  have ha19 : X 4 (19 : Fin 24) = 1 := entries_X_4 _
  have ha20 : X 4 (20 : Fin 24) = 0 := entries_X_4 _
  have ha21 : X 4 (21 : Fin 24) = 0 := entries_X_4 _
  have ha22 : X 4 (22 : Fin 24) = 0 := entries_X_4 _
  have ha23 : X 4 (23 : Fin 24) = 0 := entries_X_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tt_19, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_negXTt : Mat24 := (-16 / 3 : ℝ) • row_XTt

theorem entries_negXTt_4 (j : Fin 24) : row_negXTt 4 j = if j.val = 11 then (-16 / 3 : ℝ) else 0 := by
  have he : row_negXTt = (-16 / 3 : ℝ) • row_XTt := by
    unfold row_negXTt
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_XTt_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tx_11 (j : Fin 24) : Tx 11 j = if j.val = 12 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 + 0 * 0 = -1
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num


noncomputable def row_LTx : Mat24 := L * Tx

theorem entries_LTx_10 (j : Fin 24) : row_LTx 10 j = if j.val = 12 then 1 else 0 := by
  have he : row_LTx = L * Tx := by
    unfold row_LTx
    rfl
  have ha0 : L 10 (0 : Fin 24) = 0 := entries_L_10 _
  have ha1 : L 10 (1 : Fin 24) = 0 := entries_L_10 _
  have ha2 : L 10 (2 : Fin 24) = 0 := entries_L_10 _
  have ha3 : L 10 (3 : Fin 24) = 0 := entries_L_10 _
  have ha4 : L 10 (4 : Fin 24) = 0 := entries_L_10 _
  have ha5 : L 10 (5 : Fin 24) = 0 := entries_L_10 _
  have ha6 : L 10 (6 : Fin 24) = 0 := entries_L_10 _
  have ha7 : L 10 (7 : Fin 24) = 0 := entries_L_10 _
  have ha8 : L 10 (8 : Fin 24) = 0 := entries_L_10 _
  have ha9 : L 10 (9 : Fin 24) = 0 := entries_L_10 _
  have ha10 : L 10 (10 : Fin 24) = 0 := entries_L_10 _
  have ha11 : L 10 (11 : Fin 24) = -1 := entries_L_10 _
  have ha12 : L 10 (12 : Fin 24) = 0 := entries_L_10 _
  have ha13 : L 10 (13 : Fin 24) = 0 := entries_L_10 _
  have ha14 : L 10 (14 : Fin 24) = 0 := entries_L_10 _
  have ha15 : L 10 (15 : Fin 24) = 0 := entries_L_10 _
  have ha16 : L 10 (16 : Fin 24) = 0 := entries_L_10 _
  have ha17 : L 10 (17 : Fin 24) = 0 := entries_L_10 _
  have ha18 : L 10 (18 : Fin 24) = 0 := entries_L_10 _
  have ha19 : L 10 (19 : Fin 24) = 0 := entries_L_10 _
  have ha20 : L 10 (20 : Fin 24) = 0 := entries_L_10 _
  have ha21 : L 10 (21 : Fin 24) = 0 := entries_L_10 _
  have ha22 : L 10 (22 : Fin 24) = 0 := entries_L_10 _
  have ha23 : L 10 (23 : Fin 24) = 0 := entries_L_10 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tx_11, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tx_10 (j : Fin 24) : Tx 10 j = if j.val = 15 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 1 = 1
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num


theorem entries_L_15 (j : Fin 24) : L 15 j = 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


noncomputable def row_TxL : Mat24 := Tx * L

theorem entries_TxL_10 (j : Fin 24) : row_TxL 10 j = 0 := by
  have he : row_TxL = Tx * L := by
    unfold row_TxL
    rfl
  have ha0 : Tx 10 (0 : Fin 24) = 0 := entries_Tx_10 _
  have ha1 : Tx 10 (1 : Fin 24) = 0 := entries_Tx_10 _
  have ha2 : Tx 10 (2 : Fin 24) = 0 := entries_Tx_10 _
  have ha3 : Tx 10 (3 : Fin 24) = 0 := entries_Tx_10 _
  have ha4 : Tx 10 (4 : Fin 24) = 0 := entries_Tx_10 _
  have ha5 : Tx 10 (5 : Fin 24) = 0 := entries_Tx_10 _
  have ha6 : Tx 10 (6 : Fin 24) = 0 := entries_Tx_10 _
  have ha7 : Tx 10 (7 : Fin 24) = 0 := entries_Tx_10 _
  have ha8 : Tx 10 (8 : Fin 24) = 0 := entries_Tx_10 _
  have ha9 : Tx 10 (9 : Fin 24) = 0 := entries_Tx_10 _
  have ha10 : Tx 10 (10 : Fin 24) = 0 := entries_Tx_10 _
  have ha11 : Tx 10 (11 : Fin 24) = 0 := entries_Tx_10 _
  have ha12 : Tx 10 (12 : Fin 24) = 0 := entries_Tx_10 _
  have ha13 : Tx 10 (13 : Fin 24) = 0 := entries_Tx_10 _
  have ha14 : Tx 10 (14 : Fin 24) = 0 := entries_Tx_10 _
  have ha15 : Tx 10 (15 : Fin 24) = 1 := entries_Tx_10 _
  have ha16 : Tx 10 (16 : Fin 24) = 0 := entries_Tx_10 _
  have ha17 : Tx 10 (17 : Fin 24) = 0 := entries_Tx_10 _
  have ha18 : Tx 10 (18 : Fin 24) = 0 := entries_Tx_10 _
  have ha19 : Tx 10 (19 : Fin 24) = 0 := entries_Tx_10 _
  have ha20 : Tx 10 (20 : Fin 24) = 0 := entries_Tx_10 _
  have ha21 : Tx 10 (21 : Fin 24) = 0 := entries_Tx_10 _
  have ha22 : Tx 10 (22 : Fin 24) = 0 := entries_Tx_10 _
  have ha23 : Tx 10 (23 : Fin 24) = 0 := entries_Tx_10 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_15, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_comLTx : Mat24 := row_LTx - row_TxL

theorem entries_comLTx_10 (j : Fin 24) : row_comLTx 10 j = if j.val = 12 then 1 else 0 := by
  have he : row_comLTx = row_LTx - row_TxL := by
    unfold row_comLTx
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_LTx_10, entries_TxL_10, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_Ycom : Mat24 := Y * row_comLTx

theorem entries_Ycom_4 (j : Fin 24) : row_Ycom 4 j = if j.val = 12 then -1 else 0 := by
  have he : row_Ycom = Y * row_comLTx := by
    unfold row_Ycom
    rfl
  have ha0 : Y 4 (0 : Fin 24) = 0 := entries_Y_4 _
  have ha1 : Y 4 (1 : Fin 24) = 0 := entries_Y_4 _
  have ha2 : Y 4 (2 : Fin 24) = 0 := entries_Y_4 _
  have ha3 : Y 4 (3 : Fin 24) = 0 := entries_Y_4 _
  have ha4 : Y 4 (4 : Fin 24) = 0 := entries_Y_4 _
  have ha5 : Y 4 (5 : Fin 24) = 0 := entries_Y_4 _
  have ha6 : Y 4 (6 : Fin 24) = 0 := entries_Y_4 _
  have ha7 : Y 4 (7 : Fin 24) = 0 := entries_Y_4 _
  have ha8 : Y 4 (8 : Fin 24) = 0 := entries_Y_4 _
  have ha9 : Y 4 (9 : Fin 24) = 0 := entries_Y_4 _
  have ha10 : Y 4 (10 : Fin 24) = -1 := entries_Y_4 _
  have ha11 : Y 4 (11 : Fin 24) = 0 := entries_Y_4 _
  have ha12 : Y 4 (12 : Fin 24) = 0 := entries_Y_4 _
  have ha13 : Y 4 (13 : Fin 24) = 0 := entries_Y_4 _
  have ha14 : Y 4 (14 : Fin 24) = 0 := entries_Y_4 _
  have ha15 : Y 4 (15 : Fin 24) = 0 := entries_Y_4 _
  have ha16 : Y 4 (16 : Fin 24) = 0 := entries_Y_4 _
  have ha17 : Y 4 (17 : Fin 24) = 0 := entries_Y_4 _
  have ha18 : Y 4 (18 : Fin 24) = 0 := entries_Y_4 _
  have ha19 : Y 4 (19 : Fin 24) = 0 := entries_Y_4 _
  have ha20 : Y 4 (20 : Fin 24) = 0 := entries_Y_4 _
  have ha21 : Y 4 (21 : Fin 24) = 0 := entries_Y_4 _
  have ha22 : Y 4 (22 : Fin 24) = 0 := entries_Y_4 _
  have ha23 : Y 4 (23 : Fin 24) = 0 := entries_Y_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_comLTx_10, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_posYcom : Mat24 := (8 / 3 : ℝ) • row_Ycom

theorem entries_posYcom_4 (j : Fin 24) : row_posYcom 4 j = if j.val = 12 then (-8 / 3 : ℝ) else 0 := by
  have he : row_posYcom = (8 / 3 : ℝ) • row_Ycom := by
    unfold row_posYcom
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Ycom_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_last1 : Mat24 := row_negXTt + row_posYcom

theorem entries_last1_4 (j : Fin 24) : row_last1 4 j = if j.val = 11 then (-16 / 3 : ℝ) else if j.val = 12 then (-8 / 3 : ℝ) else 0 := by
  have he : row_last1 = row_negXTt + row_posYcom := by
    unfold row_last1
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_negXTt_4, entries_posYcom_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C1_4 (j : Fin 24) : C1 4 j = if j.val = 11 then (-32 / 3 : ℝ) else if j.val = 12 then (-16 / 3 : ℝ) else 0 := by
  have he : C1 = row_first1 + row_last1 := by
    unfold C1
    simp only [row_LTx, row_TT, row_TTt, row_TtT, row_TxL, row_XTt, row_XTx, row_YL, row_Ycom, row_comLTx, row_first1, row_inside2, row_last1, row_negXTt, row_negYL, row_posXTx, row_posYcom, row_sum2]
    module
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_first1_4, entries_last1_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_posTt : Mat24 := (16 / 3 : ℝ) • Tt

theorem entries_posTt_4 (j : Fin 24) : row_posTt 4 j = if j.val = 2 then (16 / 3 : ℝ) else 0 := by
  have he : row_posTt = (16 / 3 : ℝ) • Tt := by
    unfold row_posTt
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tt_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Y_19 (j : Fin 24) : Y 19 j = if j.val = 1 then 1 else 0 := by
  fin_cases j
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


noncomputable def row_XY : Mat24 := X * Y

theorem entries_XY_4 (j : Fin 24) : row_XY 4 j = if j.val = 1 then 1 else 0 := by
  have he : row_XY = X * Y := by
    unfold row_XY
    rfl
  have ha0 : X 4 (0 : Fin 24) = 0 := entries_X_4 _
  have ha1 : X 4 (1 : Fin 24) = 0 := entries_X_4 _
  have ha2 : X 4 (2 : Fin 24) = 0 := entries_X_4 _
  have ha3 : X 4 (3 : Fin 24) = 0 := entries_X_4 _
  have ha4 : X 4 (4 : Fin 24) = 0 := entries_X_4 _
  have ha5 : X 4 (5 : Fin 24) = 0 := entries_X_4 _
  have ha6 : X 4 (6 : Fin 24) = 0 := entries_X_4 _
  have ha7 : X 4 (7 : Fin 24) = 0 := entries_X_4 _
  have ha8 : X 4 (8 : Fin 24) = 0 := entries_X_4 _
  have ha9 : X 4 (9 : Fin 24) = 0 := entries_X_4 _
  have ha10 : X 4 (10 : Fin 24) = 0 := entries_X_4 _
  have ha11 : X 4 (11 : Fin 24) = 0 := entries_X_4 _
  have ha12 : X 4 (12 : Fin 24) = 0 := entries_X_4 _
  have ha13 : X 4 (13 : Fin 24) = 0 := entries_X_4 _
  have ha14 : X 4 (14 : Fin 24) = 0 := entries_X_4 _
  have ha15 : X 4 (15 : Fin 24) = 0 := entries_X_4 _
  have ha16 : X 4 (16 : Fin 24) = 0 := entries_X_4 _
  have ha17 : X 4 (17 : Fin 24) = 0 := entries_X_4 _
  have ha18 : X 4 (18 : Fin 24) = 0 := entries_X_4 _
  have ha19 : X 4 (19 : Fin 24) = 1 := entries_X_4 _
  have ha20 : X 4 (20 : Fin 24) = 0 := entries_X_4 _
  have ha21 : X 4 (21 : Fin 24) = 0 := entries_X_4 _
  have ha22 : X 4 (22 : Fin 24) = 0 := entries_X_4 _
  have ha23 : X 4 (23 : Fin 24) = 0 := entries_X_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Y_19, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_L_1 (j : Fin 24) : L 1 j = if j.val = 2 then -1 else 0 := by
  fin_cases j
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 = -1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num


noncomputable def row_XYL : Mat24 := row_XY * L

theorem entries_XYL_4 (j : Fin 24) : row_XYL 4 j = if j.val = 2 then -1 else 0 := by
  have he : row_XYL = row_XY * L := by
    unfold row_XYL
    rfl
  have ha0 : row_XY 4 (0 : Fin 24) = 0 := entries_XY_4 _
  have ha1 : row_XY 4 (1 : Fin 24) = 1 := entries_XY_4 _
  have ha2 : row_XY 4 (2 : Fin 24) = 0 := entries_XY_4 _
  have ha3 : row_XY 4 (3 : Fin 24) = 0 := entries_XY_4 _
  have ha4 : row_XY 4 (4 : Fin 24) = 0 := entries_XY_4 _
  have ha5 : row_XY 4 (5 : Fin 24) = 0 := entries_XY_4 _
  have ha6 : row_XY 4 (6 : Fin 24) = 0 := entries_XY_4 _
  have ha7 : row_XY 4 (7 : Fin 24) = 0 := entries_XY_4 _
  have ha8 : row_XY 4 (8 : Fin 24) = 0 := entries_XY_4 _
  have ha9 : row_XY 4 (9 : Fin 24) = 0 := entries_XY_4 _
  have ha10 : row_XY 4 (10 : Fin 24) = 0 := entries_XY_4 _
  have ha11 : row_XY 4 (11 : Fin 24) = 0 := entries_XY_4 _
  have ha12 : row_XY 4 (12 : Fin 24) = 0 := entries_XY_4 _
  have ha13 : row_XY 4 (13 : Fin 24) = 0 := entries_XY_4 _
  have ha14 : row_XY 4 (14 : Fin 24) = 0 := entries_XY_4 _
  have ha15 : row_XY 4 (15 : Fin 24) = 0 := entries_XY_4 _
  have ha16 : row_XY 4 (16 : Fin 24) = 0 := entries_XY_4 _
  have ha17 : row_XY 4 (17 : Fin 24) = 0 := entries_XY_4 _
  have ha18 : row_XY 4 (18 : Fin 24) = 0 := entries_XY_4 _
  have ha19 : row_XY 4 (19 : Fin 24) = 0 := entries_XY_4 _
  have ha20 : row_XY 4 (20 : Fin 24) = 0 := entries_XY_4 _
  have ha21 : row_XY 4 (21 : Fin 24) = 0 := entries_XY_4 _
  have ha22 : row_XY 4 (22 : Fin 24) = 0 := entries_XY_4 _
  have ha23 : row_XY 4 (23 : Fin 24) = 0 := entries_XY_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_1, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_negXYL : Mat24 := (-16 / 3 : ℝ) • row_XYL

theorem entries_negXYL_4 (j : Fin 24) : row_negXYL 4 j = if j.val = 2 then (16 / 3 : ℝ) else 0 := by
  have he : row_negXYL = (-16 / 3 : ℝ) • row_XYL := by
    unfold row_negXYL
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_XYL_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_first0 : Mat24 := row_posTt + row_negXYL

theorem entries_first0_4 (j : Fin 24) : row_first0 4 j = if j.val = 2 then (32 / 3 : ℝ) else 0 := by
  have he : row_first0 = row_posTt + row_negXYL := by
    unfold row_first0
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_posTt_4, entries_negXYL_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_TtTt : Mat24 := Tt * Tt

theorem entries_TtTt_4 (j : Fin 24) : row_TtTt 4 j = if j.val = 4 then 1 else 0 := by
  have he : row_TtTt = Tt * Tt := by
    unfold row_TtTt
    rfl
  have ha0 : Tt 4 (0 : Fin 24) = 0 := entries_Tt_4 _
  have ha1 : Tt 4 (1 : Fin 24) = 0 := entries_Tt_4 _
  have ha2 : Tt 4 (2 : Fin 24) = 1 := entries_Tt_4 _
  have ha3 : Tt 4 (3 : Fin 24) = 0 := entries_Tt_4 _
  have ha4 : Tt 4 (4 : Fin 24) = 0 := entries_Tt_4 _
  have ha5 : Tt 4 (5 : Fin 24) = 0 := entries_Tt_4 _
  have ha6 : Tt 4 (6 : Fin 24) = 0 := entries_Tt_4 _
  have ha7 : Tt 4 (7 : Fin 24) = 0 := entries_Tt_4 _
  have ha8 : Tt 4 (8 : Fin 24) = 0 := entries_Tt_4 _
  have ha9 : Tt 4 (9 : Fin 24) = 0 := entries_Tt_4 _
  have ha10 : Tt 4 (10 : Fin 24) = 0 := entries_Tt_4 _
  have ha11 : Tt 4 (11 : Fin 24) = 0 := entries_Tt_4 _
  have ha12 : Tt 4 (12 : Fin 24) = 0 := entries_Tt_4 _
  have ha13 : Tt 4 (13 : Fin 24) = 0 := entries_Tt_4 _
  have ha14 : Tt 4 (14 : Fin 24) = 0 := entries_Tt_4 _
  have ha15 : Tt 4 (15 : Fin 24) = 0 := entries_Tt_4 _
  have ha16 : Tt 4 (16 : Fin 24) = 0 := entries_Tt_4 _
  have ha17 : Tt 4 (17 : Fin 24) = 0 := entries_Tt_4 _
  have ha18 : Tt 4 (18 : Fin 24) = 0 := entries_Tt_4 _
  have ha19 : Tt 4 (19 : Fin 24) = 0 := entries_Tt_4 _
  have ha20 : Tt 4 (20 : Fin 24) = 0 := entries_Tt_4 _
  have ha21 : Tt 4 (21 : Fin 24) = 0 := entries_Tt_4 _
  have ha22 : Tt 4 (22 : Fin 24) = 0 := entries_Tt_4 _
  have ha23 : Tt 4 (23 : Fin 24) = 0 := entries_Tt_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tt_2, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

noncomputable def row_posTtTt : Mat24 := 16 • row_TtTt

theorem entries_posTtTt_4 (j : Fin 24) : row_posTtTt 4 j = if j.val = 4 then 16 else 0 := by
  have he : row_posTtTt = 16 • row_TtTt := by
    unfold row_posTtTt
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_TtTt_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C0_4 (j : Fin 24) : C0 4 j = if j.val = 2 then (32 / 3 : ℝ) else if j.val = 4 then 16 else 0 := by
  have he : C0 = row_first0 + row_posTtTt := by
    unfold C0
    simp only [row_LTx, row_TT, row_TTt, row_TtT, row_TtTt, row_TxL, row_XTt, row_XTx, row_XY, row_XYL, row_YL, row_Ycom, row_comLTx, row_first0, row_first1, row_inside2, row_last1, row_negXTt, row_negXYL, row_negYL, row_posTt, row_posTtTt, row_posXTx, row_posYcom, row_sum2]
    module
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_first0_4, entries_posTtTt_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_G_4 (j : Fin 24) : G 4 j = if j.val = 5 then -1 else 0 := by
  fin_cases j
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (1 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * -1 = -1
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * -1 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num


theorem entries_G_5 (j : Fin 24) : G 5 j = if j.val = 4 then 1 else 0 := by
  fin_cases j
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 0 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_0]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (0 : ℝ) + 1 * 1 = 1
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 1 * (1 : ℝ) + 1 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_1]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 2 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_2]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 3 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_3]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 4 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_4]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 5 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_5]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 6 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_6]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (0 : ℝ) + 0 * 1 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num
  · change KWCPhys363.j 1 7 * (1 : ℝ) + 0 * 0 = 0
    rw [KWCPhysFrame007.j_entry1_7]
    norm_num


noncomputable def row_GG : Mat24 := G * G

theorem entries_GG_4 (j : Fin 24) : row_GG 4 j = if j.val = 4 then -1 else 0 := by
  have he : row_GG = G * G := by
    unfold row_GG
    rfl
  have ha0 : G 4 (0 : Fin 24) = 0 := entries_G_4 _
  have ha1 : G 4 (1 : Fin 24) = 0 := entries_G_4 _
  have ha2 : G 4 (2 : Fin 24) = 0 := entries_G_4 _
  have ha3 : G 4 (3 : Fin 24) = 0 := entries_G_4 _
  have ha4 : G 4 (4 : Fin 24) = 0 := entries_G_4 _
  have ha5 : G 4 (5 : Fin 24) = -1 := entries_G_4 _
  have ha6 : G 4 (6 : Fin 24) = 0 := entries_G_4 _
  have ha7 : G 4 (7 : Fin 24) = 0 := entries_G_4 _
  have ha8 : G 4 (8 : Fin 24) = 0 := entries_G_4 _
  have ha9 : G 4 (9 : Fin 24) = 0 := entries_G_4 _
  have ha10 : G 4 (10 : Fin 24) = 0 := entries_G_4 _
  have ha11 : G 4 (11 : Fin 24) = 0 := entries_G_4 _
  have ha12 : G 4 (12 : Fin 24) = 0 := entries_G_4 _
  have ha13 : G 4 (13 : Fin 24) = 0 := entries_G_4 _
  have ha14 : G 4 (14 : Fin 24) = 0 := entries_G_4 _
  have ha15 : G 4 (15 : Fin 24) = 0 := entries_G_4 _
  have ha16 : G 4 (16 : Fin 24) = 0 := entries_G_4 _
  have ha17 : G 4 (17 : Fin 24) = 0 := entries_G_4 _
  have ha18 : G 4 (18 : Fin 24) = 0 := entries_G_4 _
  have ha19 : G 4 (19 : Fin 24) = 0 := entries_G_4 _
  have ha20 : G 4 (20 : Fin 24) = 0 := entries_G_4 _
  have ha21 : G 4 (21 : Fin 24) = 0 := entries_G_4 _
  have ha22 : G 4 (22 : Fin 24) = 0 := entries_G_4 _
  have ha23 : G 4 (23 : Fin 24) = 0 := entries_G_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_G_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_L_5 (j : Fin 24) : L 5 j = if j.val = 4 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


noncomputable def row_GL : Mat24 := G * L

theorem entries_GL_4 (j : Fin 24) : row_GL 4 j = if j.val = 4 then -1 else 0 := by
  have he : row_GL = G * L := by
    unfold row_GL
    rfl
  have ha0 : G 4 (0 : Fin 24) = 0 := entries_G_4 _
  have ha1 : G 4 (1 : Fin 24) = 0 := entries_G_4 _
  have ha2 : G 4 (2 : Fin 24) = 0 := entries_G_4 _
  have ha3 : G 4 (3 : Fin 24) = 0 := entries_G_4 _
  have ha4 : G 4 (4 : Fin 24) = 0 := entries_G_4 _
  have ha5 : G 4 (5 : Fin 24) = -1 := entries_G_4 _
  have ha6 : G 4 (6 : Fin 24) = 0 := entries_G_4 _
  have ha7 : G 4 (7 : Fin 24) = 0 := entries_G_4 _
  have ha8 : G 4 (8 : Fin 24) = 0 := entries_G_4 _
  have ha9 : G 4 (9 : Fin 24) = 0 := entries_G_4 _
  have ha10 : G 4 (10 : Fin 24) = 0 := entries_G_4 _
  have ha11 : G 4 (11 : Fin 24) = 0 := entries_G_4 _
  have ha12 : G 4 (12 : Fin 24) = 0 := entries_G_4 _
  have ha13 : G 4 (13 : Fin 24) = 0 := entries_G_4 _
  have ha14 : G 4 (14 : Fin 24) = 0 := entries_G_4 _
  have ha15 : G 4 (15 : Fin 24) = 0 := entries_G_4 _
  have ha16 : G 4 (16 : Fin 24) = 0 := entries_G_4 _
  have ha17 : G 4 (17 : Fin 24) = 0 := entries_G_4 _
  have ha18 : G 4 (18 : Fin 24) = 0 := entries_G_4 _
  have ha19 : G 4 (19 : Fin 24) = 0 := entries_G_4 _
  have ha20 : G 4 (20 : Fin 24) = 0 := entries_G_4 _
  have ha21 : G 4 (21 : Fin 24) = 0 := entries_G_4 _
  have ha22 : G 4 (22 : Fin 24) = 0 := entries_G_4 _
  have ha23 : G 4 (23 : Fin 24) = 0 := entries_G_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_L_4 (j : Fin 24) : L 4 j = if j.val = 5 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 = -1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num


noncomputable def row_LL : Mat24 := L * L

theorem entries_LL_4 (j : Fin 24) : row_LL 4 j = if j.val = 4 then -1 else 0 := by
  have he : row_LL = L * L := by
    unfold row_LL
    rfl
  have ha0 : L 4 (0 : Fin 24) = 0 := entries_L_4 _
  have ha1 : L 4 (1 : Fin 24) = 0 := entries_L_4 _
  have ha2 : L 4 (2 : Fin 24) = 0 := entries_L_4 _
  have ha3 : L 4 (3 : Fin 24) = 0 := entries_L_4 _
  have ha4 : L 4 (4 : Fin 24) = 0 := entries_L_4 _
  have ha5 : L 4 (5 : Fin 24) = -1 := entries_L_4 _
  have ha6 : L 4 (6 : Fin 24) = 0 := entries_L_4 _
  have ha7 : L 4 (7 : Fin 24) = 0 := entries_L_4 _
  have ha8 : L 4 (8 : Fin 24) = 0 := entries_L_4 _
  have ha9 : L 4 (9 : Fin 24) = 0 := entries_L_4 _
  have ha10 : L 4 (10 : Fin 24) = 0 := entries_L_4 _
  have ha11 : L 4 (11 : Fin 24) = 0 := entries_L_4 _
  have ha12 : L 4 (12 : Fin 24) = 0 := entries_L_4 _
  have ha13 : L 4 (13 : Fin 24) = 0 := entries_L_4 _
  have ha14 : L 4 (14 : Fin 24) = 0 := entries_L_4 _
  have ha15 : L 4 (15 : Fin 24) = 0 := entries_L_4 _
  have ha16 : L 4 (16 : Fin 24) = 0 := entries_L_4 _
  have ha17 : L 4 (17 : Fin 24) = 0 := entries_L_4 _
  have ha18 : L 4 (18 : Fin 24) = 0 := entries_L_4 _
  have ha19 : L 4 (19 : Fin 24) = 0 := entries_L_4 _
  have ha20 : L 4 (20 : Fin 24) = 0 := entries_L_4 _
  have ha21 : L 4 (21 : Fin 24) = 0 := entries_L_4 _
  have ha22 : L 4 (22 : Fin 24) = 0 := entries_L_4 _
  have ha23 : L 4 (23 : Fin 24) = 0 := entries_L_4 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tx_5 (j : Fin 24) : Tx 5 j = if j.val = 6 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 + 0 * 0 = -1
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num


theorem entries_Tt_5 (j : Fin 24) : Tt 5 j = if j.val = 1 then -1 else 0 := by
  fin_cases j
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 1 = -1
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_T_5 (j : Fin 24) : T 5 j = if j.val = 1 then -1 else if j.val = 6 then -1 else 0 := by
  have he : T = Tx + Tt := by
    unfold T
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_5, entries_Tt_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tx_1 (j : Fin 24) : Tx 1 j = if j.val = 6 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 1 = -1
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 1 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num


theorem entries_Tt_1 (j : Fin 24) : Tt 1 j = if j.val = 5 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 = -1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 = 0
    norm_num


theorem entries_T_1 (j : Fin 24) : T 1 j = if j.val = 5 then -1 else if j.val = 6 then -1 else 0 := by
  have he : T = Tx + Tt := by
    unfold T
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_1, entries_Tt_1, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tx_6 (j : Fin 24) : Tx 6 j = if j.val = 1 then -1 else if j.val = 5 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 + 1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 1 * -1 = -1
    norm_num
  · change (0 : ℝ) * 1 + 1 * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (-1 : ℝ) * 1 + 0 * 0 = -1
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * -1 = 0
    norm_num
  · change (0 : ℝ) * 1 + 0 * 0 = 0
    norm_num


theorem entries_Tt_6 (j : Fin 24) : Tt 6 j = 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num


theorem entries_T_6 (j : Fin 24) : T 6 j = if j.val = 1 then -1 else if j.val = 5 then -1 else 0 := by
  have he : T = Tx + Tt := by
    unfold T
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_6, entries_Tt_6, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_TT_5 (j : Fin 24) : row_TT 5 j = if j.val = 1 then 1 else if j.val = 5 then 2 else if j.val = 6 then 1 else 0 := by
  have he : row_TT = T * T := by
    unfold row_TT
    rfl
  have ha0 : T 5 (0 : Fin 24) = 0 := entries_T_5 _
  have ha1 : T 5 (1 : Fin 24) = -1 := entries_T_5 _
  have ha2 : T 5 (2 : Fin 24) = 0 := entries_T_5 _
  have ha3 : T 5 (3 : Fin 24) = 0 := entries_T_5 _
  have ha4 : T 5 (4 : Fin 24) = 0 := entries_T_5 _
  have ha5 : T 5 (5 : Fin 24) = 0 := entries_T_5 _
  have ha6 : T 5 (6 : Fin 24) = -1 := entries_T_5 _
  have ha7 : T 5 (7 : Fin 24) = 0 := entries_T_5 _
  have ha8 : T 5 (8 : Fin 24) = 0 := entries_T_5 _
  have ha9 : T 5 (9 : Fin 24) = 0 := entries_T_5 _
  have ha10 : T 5 (10 : Fin 24) = 0 := entries_T_5 _
  have ha11 : T 5 (11 : Fin 24) = 0 := entries_T_5 _
  have ha12 : T 5 (12 : Fin 24) = 0 := entries_T_5 _
  have ha13 : T 5 (13 : Fin 24) = 0 := entries_T_5 _
  have ha14 : T 5 (14 : Fin 24) = 0 := entries_T_5 _
  have ha15 : T 5 (15 : Fin 24) = 0 := entries_T_5 _
  have ha16 : T 5 (16 : Fin 24) = 0 := entries_T_5 _
  have ha17 : T 5 (17 : Fin 24) = 0 := entries_T_5 _
  have ha18 : T 5 (18 : Fin 24) = 0 := entries_T_5 _
  have ha19 : T 5 (19 : Fin 24) = 0 := entries_T_5 _
  have ha20 : T 5 (20 : Fin 24) = 0 := entries_T_5 _
  have ha21 : T 5 (21 : Fin 24) = 0 := entries_T_5 _
  have ha22 : T 5 (22 : Fin 24) = 0 := entries_T_5 _
  have ha23 : T 5 (23 : Fin 24) = 0 := entries_T_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_T_1, entries_T_6, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C4_5 (j : Fin 24) : C4 5 j = if j.val = 5 then 2 else 0 := by
  have he : C4 = T + row_TT := by
    unfold C4
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_T_5, entries_TT_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_TTt_5 (j : Fin 24) : row_TTt 5 j = if j.val = 5 then 1 else 0 := by
  have he : row_TTt = T * Tt := by
    unfold row_TTt
    rfl
  have ha0 : T 5 (0 : Fin 24) = 0 := entries_T_5 _
  have ha1 : T 5 (1 : Fin 24) = -1 := entries_T_5 _
  have ha2 : T 5 (2 : Fin 24) = 0 := entries_T_5 _
  have ha3 : T 5 (3 : Fin 24) = 0 := entries_T_5 _
  have ha4 : T 5 (4 : Fin 24) = 0 := entries_T_5 _
  have ha5 : T 5 (5 : Fin 24) = 0 := entries_T_5 _
  have ha6 : T 5 (6 : Fin 24) = -1 := entries_T_5 _
  have ha7 : T 5 (7 : Fin 24) = 0 := entries_T_5 _
  have ha8 : T 5 (8 : Fin 24) = 0 := entries_T_5 _
  have ha9 : T 5 (9 : Fin 24) = 0 := entries_T_5 _
  have ha10 : T 5 (10 : Fin 24) = 0 := entries_T_5 _
  have ha11 : T 5 (11 : Fin 24) = 0 := entries_T_5 _
  have ha12 : T 5 (12 : Fin 24) = 0 := entries_T_5 _
  have ha13 : T 5 (13 : Fin 24) = 0 := entries_T_5 _
  have ha14 : T 5 (14 : Fin 24) = 0 := entries_T_5 _
  have ha15 : T 5 (15 : Fin 24) = 0 := entries_T_5 _
  have ha16 : T 5 (16 : Fin 24) = 0 := entries_T_5 _
  have ha17 : T 5 (17 : Fin 24) = 0 := entries_T_5 _
  have ha18 : T 5 (18 : Fin 24) = 0 := entries_T_5 _
  have ha19 : T 5 (19 : Fin 24) = 0 := entries_T_5 _
  have ha20 : T 5 (20 : Fin 24) = 0 := entries_T_5 _
  have ha21 : T 5 (21 : Fin 24) = 0 := entries_T_5 _
  have ha22 : T 5 (22 : Fin 24) = 0 := entries_T_5 _
  have ha23 : T 5 (23 : Fin 24) = 0 := entries_T_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tt_1, entries_Tt_6, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_TtT_5 (j : Fin 24) : row_TtT 5 j = if j.val = 5 then 1 else if j.val = 6 then 1 else 0 := by
  have he : row_TtT = Tt * T := by
    unfold row_TtT
    rfl
  have ha0 : Tt 5 (0 : Fin 24) = 0 := entries_Tt_5 _
  have ha1 : Tt 5 (1 : Fin 24) = -1 := entries_Tt_5 _
  have ha2 : Tt 5 (2 : Fin 24) = 0 := entries_Tt_5 _
  have ha3 : Tt 5 (3 : Fin 24) = 0 := entries_Tt_5 _
  have ha4 : Tt 5 (4 : Fin 24) = 0 := entries_Tt_5 _
  have ha5 : Tt 5 (5 : Fin 24) = 0 := entries_Tt_5 _
  have ha6 : Tt 5 (6 : Fin 24) = 0 := entries_Tt_5 _
  have ha7 : Tt 5 (7 : Fin 24) = 0 := entries_Tt_5 _
  have ha8 : Tt 5 (8 : Fin 24) = 0 := entries_Tt_5 _
  have ha9 : Tt 5 (9 : Fin 24) = 0 := entries_Tt_5 _
  have ha10 : Tt 5 (10 : Fin 24) = 0 := entries_Tt_5 _
  have ha11 : Tt 5 (11 : Fin 24) = 0 := entries_Tt_5 _
  have ha12 : Tt 5 (12 : Fin 24) = 0 := entries_Tt_5 _
  have ha13 : Tt 5 (13 : Fin 24) = 0 := entries_Tt_5 _
  have ha14 : Tt 5 (14 : Fin 24) = 0 := entries_Tt_5 _
  have ha15 : Tt 5 (15 : Fin 24) = 0 := entries_Tt_5 _
  have ha16 : Tt 5 (16 : Fin 24) = 0 := entries_Tt_5 _
  have ha17 : Tt 5 (17 : Fin 24) = 0 := entries_Tt_5 _
  have ha18 : Tt 5 (18 : Fin 24) = 0 := entries_Tt_5 _
  have ha19 : Tt 5 (19 : Fin 24) = 0 := entries_Tt_5 _
  have ha20 : Tt 5 (20 : Fin 24) = 0 := entries_Tt_5 _
  have ha21 : Tt 5 (21 : Fin 24) = 0 := entries_Tt_5 _
  have ha22 : Tt 5 (22 : Fin 24) = 0 := entries_Tt_5 _
  have ha23 : Tt 5 (23 : Fin 24) = 0 := entries_Tt_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_T_1, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_sum2_5 (j : Fin 24) : row_sum2 5 j = if j.val = 5 then 2 else if j.val = 6 then 1 else 0 := by
  have he : row_sum2 = row_TTt + row_TtT := by
    unfold row_sum2
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_TTt_5, entries_TtT_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_inside2_5 (j : Fin 24) : row_inside2 5 j = if j.val = 5 then 2 else 0 := by
  have he : row_inside2 = Tx + row_sum2 := by
    unfold row_inside2
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tx_5, entries_sum2_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C2_5 (j : Fin 24) : C2 5 j = if j.val = 5 then 8 else 0 := by
  have he : C2 = 4 • row_inside2 := by
    unfold C2
    simp only [row_GG, row_GL, row_LL, row_LTx, row_TT, row_TTt, row_TtT, row_TtTt, row_TxL, row_XTt, row_XTx, row_XY, row_XYL, row_YL, row_Ycom, row_comLTx, row_first0, row_first1, row_inside2, row_last1, row_negXTt, row_negXYL, row_negYL, row_posTt, row_posTtTt, row_posXTx, row_posYcom, row_sum2]
    module
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_inside2_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Y_5 (j : Fin 24) : Y 5 j = if j.val = 11 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 1 = -1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num


theorem entries_L_11 (j : Fin 24) : L 11 j = if j.val = 10 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_YL_5 (j : Fin 24) : row_YL 5 j = if j.val = 10 then -1 else 0 := by
  have he : row_YL = Y * L := by
    unfold row_YL
    rfl
  have ha0 : Y 5 (0 : Fin 24) = 0 := entries_Y_5 _
  have ha1 : Y 5 (1 : Fin 24) = 0 := entries_Y_5 _
  have ha2 : Y 5 (2 : Fin 24) = 0 := entries_Y_5 _
  have ha3 : Y 5 (3 : Fin 24) = 0 := entries_Y_5 _
  have ha4 : Y 5 (4 : Fin 24) = 0 := entries_Y_5 _
  have ha5 : Y 5 (5 : Fin 24) = 0 := entries_Y_5 _
  have ha6 : Y 5 (6 : Fin 24) = 0 := entries_Y_5 _
  have ha7 : Y 5 (7 : Fin 24) = 0 := entries_Y_5 _
  have ha8 : Y 5 (8 : Fin 24) = 0 := entries_Y_5 _
  have ha9 : Y 5 (9 : Fin 24) = 0 := entries_Y_5 _
  have ha10 : Y 5 (10 : Fin 24) = 0 := entries_Y_5 _
  have ha11 : Y 5 (11 : Fin 24) = -1 := entries_Y_5 _
  have ha12 : Y 5 (12 : Fin 24) = 0 := entries_Y_5 _
  have ha13 : Y 5 (13 : Fin 24) = 0 := entries_Y_5 _
  have ha14 : Y 5 (14 : Fin 24) = 0 := entries_Y_5 _
  have ha15 : Y 5 (15 : Fin 24) = 0 := entries_Y_5 _
  have ha16 : Y 5 (16 : Fin 24) = 0 := entries_Y_5 _
  have ha17 : Y 5 (17 : Fin 24) = 0 := entries_Y_5 _
  have ha18 : Y 5 (18 : Fin 24) = 0 := entries_Y_5 _
  have ha19 : Y 5 (19 : Fin 24) = 0 := entries_Y_5 _
  have ha20 : Y 5 (20 : Fin 24) = 0 := entries_Y_5 _
  have ha21 : Y 5 (21 : Fin 24) = 0 := entries_Y_5 _
  have ha22 : Y 5 (22 : Fin 24) = 0 := entries_Y_5 _
  have ha23 : Y 5 (23 : Fin 24) = 0 := entries_Y_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_11, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_negYL_5 (j : Fin 24) : row_negYL 5 j = if j.val = 10 then (16 / 3 : ℝ) else 0 := by
  have he : row_negYL = (-16 / 3 : ℝ) • row_YL := by
    unfold row_negYL
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_YL_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_X_5 (j : Fin 24) : X 5 j = if j.val = 20 then 1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num


theorem entries_Tx_20 (j : Fin 24) : Tx 20 j = if j.val = 15 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + -1 * 0 = 0
    norm_num
  · change (1 : ℝ) * -1 + 0 * 0 = -1
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * -1 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 + 0 * 0 = 0
    norm_num


theorem entries_XTx_5 (j : Fin 24) : row_XTx 5 j = if j.val = 15 then -1 else 0 := by
  have he : row_XTx = X * Tx := by
    unfold row_XTx
    rfl
  have ha0 : X 5 (0 : Fin 24) = 0 := entries_X_5 _
  have ha1 : X 5 (1 : Fin 24) = 0 := entries_X_5 _
  have ha2 : X 5 (2 : Fin 24) = 0 := entries_X_5 _
  have ha3 : X 5 (3 : Fin 24) = 0 := entries_X_5 _
  have ha4 : X 5 (4 : Fin 24) = 0 := entries_X_5 _
  have ha5 : X 5 (5 : Fin 24) = 0 := entries_X_5 _
  have ha6 : X 5 (6 : Fin 24) = 0 := entries_X_5 _
  have ha7 : X 5 (7 : Fin 24) = 0 := entries_X_5 _
  have ha8 : X 5 (8 : Fin 24) = 0 := entries_X_5 _
  have ha9 : X 5 (9 : Fin 24) = 0 := entries_X_5 _
  have ha10 : X 5 (10 : Fin 24) = 0 := entries_X_5 _
  have ha11 : X 5 (11 : Fin 24) = 0 := entries_X_5 _
  have ha12 : X 5 (12 : Fin 24) = 0 := entries_X_5 _
  have ha13 : X 5 (13 : Fin 24) = 0 := entries_X_5 _
  have ha14 : X 5 (14 : Fin 24) = 0 := entries_X_5 _
  have ha15 : X 5 (15 : Fin 24) = 0 := entries_X_5 _
  have ha16 : X 5 (16 : Fin 24) = 0 := entries_X_5 _
  have ha17 : X 5 (17 : Fin 24) = 0 := entries_X_5 _
  have ha18 : X 5 (18 : Fin 24) = 0 := entries_X_5 _
  have ha19 : X 5 (19 : Fin 24) = 0 := entries_X_5 _
  have ha20 : X 5 (20 : Fin 24) = 1 := entries_X_5 _
  have ha21 : X 5 (21 : Fin 24) = 0 := entries_X_5 _
  have ha22 : X 5 (22 : Fin 24) = 0 := entries_X_5 _
  have ha23 : X 5 (23 : Fin 24) = 0 := entries_X_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tx_20, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_posXTx_5 (j : Fin 24) : row_posXTx 5 j = if j.val = 15 then (-8 / 3 : ℝ) else 0 := by
  have he : row_posXTx = (8 / 3 : ℝ) • row_XTx := by
    unfold row_posXTx
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_XTx_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_first1_5 (j : Fin 24) : row_first1 5 j = if j.val = 10 then (16 / 3 : ℝ) else if j.val = 15 then (-8 / 3 : ℝ) else 0 := by
  have he : row_first1 = row_negYL + row_posXTx := by
    unfold row_first1
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_negYL_5, entries_posXTx_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Tt_20 (j : Fin 24) : Tt 20 j = if j.val = 10 then -1 else 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (-1 : ℝ) * 1 = -1
    norm_num
  · change (-1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_XTt_5 (j : Fin 24) : row_XTt 5 j = if j.val = 10 then -1 else 0 := by
  have he : row_XTt = X * Tt := by
    unfold row_XTt
    rfl
  have ha0 : X 5 (0 : Fin 24) = 0 := entries_X_5 _
  have ha1 : X 5 (1 : Fin 24) = 0 := entries_X_5 _
  have ha2 : X 5 (2 : Fin 24) = 0 := entries_X_5 _
  have ha3 : X 5 (3 : Fin 24) = 0 := entries_X_5 _
  have ha4 : X 5 (4 : Fin 24) = 0 := entries_X_5 _
  have ha5 : X 5 (5 : Fin 24) = 0 := entries_X_5 _
  have ha6 : X 5 (6 : Fin 24) = 0 := entries_X_5 _
  have ha7 : X 5 (7 : Fin 24) = 0 := entries_X_5 _
  have ha8 : X 5 (8 : Fin 24) = 0 := entries_X_5 _
  have ha9 : X 5 (9 : Fin 24) = 0 := entries_X_5 _
  have ha10 : X 5 (10 : Fin 24) = 0 := entries_X_5 _
  have ha11 : X 5 (11 : Fin 24) = 0 := entries_X_5 _
  have ha12 : X 5 (12 : Fin 24) = 0 := entries_X_5 _
  have ha13 : X 5 (13 : Fin 24) = 0 := entries_X_5 _
  have ha14 : X 5 (14 : Fin 24) = 0 := entries_X_5 _
  have ha15 : X 5 (15 : Fin 24) = 0 := entries_X_5 _
  have ha16 : X 5 (16 : Fin 24) = 0 := entries_X_5 _
  have ha17 : X 5 (17 : Fin 24) = 0 := entries_X_5 _
  have ha18 : X 5 (18 : Fin 24) = 0 := entries_X_5 _
  have ha19 : X 5 (19 : Fin 24) = 0 := entries_X_5 _
  have ha20 : X 5 (20 : Fin 24) = 1 := entries_X_5 _
  have ha21 : X 5 (21 : Fin 24) = 0 := entries_X_5 _
  have ha22 : X 5 (22 : Fin 24) = 0 := entries_X_5 _
  have ha23 : X 5 (23 : Fin 24) = 0 := entries_X_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tt_20, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_negXTt_5 (j : Fin 24) : row_negXTt 5 j = if j.val = 10 then (16 / 3 : ℝ) else 0 := by
  have he : row_negXTt = (-16 / 3 : ℝ) • row_XTt := by
    unfold row_negXTt
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_XTt_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_LTx_11 (j : Fin 24) : row_LTx 11 j = if j.val = 15 then 1 else 0 := by
  have he : row_LTx = L * Tx := by
    unfold row_LTx
    rfl
  have ha0 : L 11 (0 : Fin 24) = 0 := entries_L_11 _
  have ha1 : L 11 (1 : Fin 24) = 0 := entries_L_11 _
  have ha2 : L 11 (2 : Fin 24) = 0 := entries_L_11 _
  have ha3 : L 11 (3 : Fin 24) = 0 := entries_L_11 _
  have ha4 : L 11 (4 : Fin 24) = 0 := entries_L_11 _
  have ha5 : L 11 (5 : Fin 24) = 0 := entries_L_11 _
  have ha6 : L 11 (6 : Fin 24) = 0 := entries_L_11 _
  have ha7 : L 11 (7 : Fin 24) = 0 := entries_L_11 _
  have ha8 : L 11 (8 : Fin 24) = 0 := entries_L_11 _
  have ha9 : L 11 (9 : Fin 24) = 0 := entries_L_11 _
  have ha10 : L 11 (10 : Fin 24) = 1 := entries_L_11 _
  have ha11 : L 11 (11 : Fin 24) = 0 := entries_L_11 _
  have ha12 : L 11 (12 : Fin 24) = 0 := entries_L_11 _
  have ha13 : L 11 (13 : Fin 24) = 0 := entries_L_11 _
  have ha14 : L 11 (14 : Fin 24) = 0 := entries_L_11 _
  have ha15 : L 11 (15 : Fin 24) = 0 := entries_L_11 _
  have ha16 : L 11 (16 : Fin 24) = 0 := entries_L_11 _
  have ha17 : L 11 (17 : Fin 24) = 0 := entries_L_11 _
  have ha18 : L 11 (18 : Fin 24) = 0 := entries_L_11 _
  have ha19 : L 11 (19 : Fin 24) = 0 := entries_L_11 _
  have ha20 : L 11 (20 : Fin 24) = 0 := entries_L_11 _
  have ha21 : L 11 (21 : Fin 24) = 0 := entries_L_11 _
  have ha22 : L 11 (22 : Fin 24) = 0 := entries_L_11 _
  have ha23 : L 11 (23 : Fin 24) = 0 := entries_L_11 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tx_10, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_L_12 (j : Fin 24) : L 12 j = 0 := by
  fin_cases j
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_TxL_11 (j : Fin 24) : row_TxL 11 j = 0 := by
  have he : row_TxL = Tx * L := by
    unfold row_TxL
    rfl
  have ha0 : Tx 11 (0 : Fin 24) = 0 := entries_Tx_11 _
  have ha1 : Tx 11 (1 : Fin 24) = 0 := entries_Tx_11 _
  have ha2 : Tx 11 (2 : Fin 24) = 0 := entries_Tx_11 _
  have ha3 : Tx 11 (3 : Fin 24) = 0 := entries_Tx_11 _
  have ha4 : Tx 11 (4 : Fin 24) = 0 := entries_Tx_11 _
  have ha5 : Tx 11 (5 : Fin 24) = 0 := entries_Tx_11 _
  have ha6 : Tx 11 (6 : Fin 24) = 0 := entries_Tx_11 _
  have ha7 : Tx 11 (7 : Fin 24) = 0 := entries_Tx_11 _
  have ha8 : Tx 11 (8 : Fin 24) = 0 := entries_Tx_11 _
  have ha9 : Tx 11 (9 : Fin 24) = 0 := entries_Tx_11 _
  have ha10 : Tx 11 (10 : Fin 24) = 0 := entries_Tx_11 _
  have ha11 : Tx 11 (11 : Fin 24) = 0 := entries_Tx_11 _
  have ha12 : Tx 11 (12 : Fin 24) = -1 := entries_Tx_11 _
  have ha13 : Tx 11 (13 : Fin 24) = 0 := entries_Tx_11 _
  have ha14 : Tx 11 (14 : Fin 24) = 0 := entries_Tx_11 _
  have ha15 : Tx 11 (15 : Fin 24) = 0 := entries_Tx_11 _
  have ha16 : Tx 11 (16 : Fin 24) = 0 := entries_Tx_11 _
  have ha17 : Tx 11 (17 : Fin 24) = 0 := entries_Tx_11 _
  have ha18 : Tx 11 (18 : Fin 24) = 0 := entries_Tx_11 _
  have ha19 : Tx 11 (19 : Fin 24) = 0 := entries_Tx_11 _
  have ha20 : Tx 11 (20 : Fin 24) = 0 := entries_Tx_11 _
  have ha21 : Tx 11 (21 : Fin 24) = 0 := entries_Tx_11 _
  have ha22 : Tx 11 (22 : Fin 24) = 0 := entries_Tx_11 _
  have ha23 : Tx 11 (23 : Fin 24) = 0 := entries_Tx_11 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_12, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_comLTx_11 (j : Fin 24) : row_comLTx 11 j = if j.val = 15 then 1 else 0 := by
  have he : row_comLTx = row_LTx - row_TxL := by
    unfold row_comLTx
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_LTx_11, entries_TxL_11, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Ycom_5 (j : Fin 24) : row_Ycom 5 j = if j.val = 15 then -1 else 0 := by
  have he : row_Ycom = Y * row_comLTx := by
    unfold row_Ycom
    rfl
  have ha0 : Y 5 (0 : Fin 24) = 0 := entries_Y_5 _
  have ha1 : Y 5 (1 : Fin 24) = 0 := entries_Y_5 _
  have ha2 : Y 5 (2 : Fin 24) = 0 := entries_Y_5 _
  have ha3 : Y 5 (3 : Fin 24) = 0 := entries_Y_5 _
  have ha4 : Y 5 (4 : Fin 24) = 0 := entries_Y_5 _
  have ha5 : Y 5 (5 : Fin 24) = 0 := entries_Y_5 _
  have ha6 : Y 5 (6 : Fin 24) = 0 := entries_Y_5 _
  have ha7 : Y 5 (7 : Fin 24) = 0 := entries_Y_5 _
  have ha8 : Y 5 (8 : Fin 24) = 0 := entries_Y_5 _
  have ha9 : Y 5 (9 : Fin 24) = 0 := entries_Y_5 _
  have ha10 : Y 5 (10 : Fin 24) = 0 := entries_Y_5 _
  have ha11 : Y 5 (11 : Fin 24) = -1 := entries_Y_5 _
  have ha12 : Y 5 (12 : Fin 24) = 0 := entries_Y_5 _
  have ha13 : Y 5 (13 : Fin 24) = 0 := entries_Y_5 _
  have ha14 : Y 5 (14 : Fin 24) = 0 := entries_Y_5 _
  have ha15 : Y 5 (15 : Fin 24) = 0 := entries_Y_5 _
  have ha16 : Y 5 (16 : Fin 24) = 0 := entries_Y_5 _
  have ha17 : Y 5 (17 : Fin 24) = 0 := entries_Y_5 _
  have ha18 : Y 5 (18 : Fin 24) = 0 := entries_Y_5 _
  have ha19 : Y 5 (19 : Fin 24) = 0 := entries_Y_5 _
  have ha20 : Y 5 (20 : Fin 24) = 0 := entries_Y_5 _
  have ha21 : Y 5 (21 : Fin 24) = 0 := entries_Y_5 _
  have ha22 : Y 5 (22 : Fin 24) = 0 := entries_Y_5 _
  have ha23 : Y 5 (23 : Fin 24) = 0 := entries_Y_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_comLTx_11, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_posYcom_5 (j : Fin 24) : row_posYcom 5 j = if j.val = 15 then (-8 / 3 : ℝ) else 0 := by
  have he : row_posYcom = (8 / 3 : ℝ) • row_Ycom := by
    unfold row_posYcom
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Ycom_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_last1_5 (j : Fin 24) : row_last1 5 j = if j.val = 10 then (16 / 3 : ℝ) else if j.val = 15 then (-8 / 3 : ℝ) else 0 := by
  have he : row_last1 = row_negXTt + row_posYcom := by
    unfold row_last1
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_negXTt_5, entries_posYcom_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C1_5 (j : Fin 24) : C1 5 j = if j.val = 10 then (32 / 3 : ℝ) else if j.val = 15 then (-16 / 3 : ℝ) else 0 := by
  have he : C1 = row_first1 + row_last1 := by
    unfold C1
    simp only [row_GG, row_GL, row_LL, row_LTx, row_TT, row_TTt, row_TtT, row_TtTt, row_TxL, row_XTt, row_XTx, row_XY, row_XYL, row_YL, row_Ycom, row_comLTx, row_first0, row_first1, row_inside2, row_last1, row_negXTt, row_negXYL, row_negYL, row_posTt, row_posTtTt, row_posXTx, row_posYcom, row_sum2]
    module
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_first1_5, entries_last1_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_posTt_5 (j : Fin 24) : row_posTt 5 j = if j.val = 1 then (-16 / 3 : ℝ) else 0 := by
  have he : row_posTt = (16 / 3 : ℝ) • Tt := by
    unfold row_posTt
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_Tt_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_Y_20 (j : Fin 24) : Y 20 j = if j.val = 2 then 1 else 0 := by
  fin_cases j
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num


theorem entries_XY_5 (j : Fin 24) : row_XY 5 j = if j.val = 2 then 1 else 0 := by
  have he : row_XY = X * Y := by
    unfold row_XY
    rfl
  have ha0 : X 5 (0 : Fin 24) = 0 := entries_X_5 _
  have ha1 : X 5 (1 : Fin 24) = 0 := entries_X_5 _
  have ha2 : X 5 (2 : Fin 24) = 0 := entries_X_5 _
  have ha3 : X 5 (3 : Fin 24) = 0 := entries_X_5 _
  have ha4 : X 5 (4 : Fin 24) = 0 := entries_X_5 _
  have ha5 : X 5 (5 : Fin 24) = 0 := entries_X_5 _
  have ha6 : X 5 (6 : Fin 24) = 0 := entries_X_5 _
  have ha7 : X 5 (7 : Fin 24) = 0 := entries_X_5 _
  have ha8 : X 5 (8 : Fin 24) = 0 := entries_X_5 _
  have ha9 : X 5 (9 : Fin 24) = 0 := entries_X_5 _
  have ha10 : X 5 (10 : Fin 24) = 0 := entries_X_5 _
  have ha11 : X 5 (11 : Fin 24) = 0 := entries_X_5 _
  have ha12 : X 5 (12 : Fin 24) = 0 := entries_X_5 _
  have ha13 : X 5 (13 : Fin 24) = 0 := entries_X_5 _
  have ha14 : X 5 (14 : Fin 24) = 0 := entries_X_5 _
  have ha15 : X 5 (15 : Fin 24) = 0 := entries_X_5 _
  have ha16 : X 5 (16 : Fin 24) = 0 := entries_X_5 _
  have ha17 : X 5 (17 : Fin 24) = 0 := entries_X_5 _
  have ha18 : X 5 (18 : Fin 24) = 0 := entries_X_5 _
  have ha19 : X 5 (19 : Fin 24) = 0 := entries_X_5 _
  have ha20 : X 5 (20 : Fin 24) = 1 := entries_X_5 _
  have ha21 : X 5 (21 : Fin 24) = 0 := entries_X_5 _
  have ha22 : X 5 (22 : Fin 24) = 0 := entries_X_5 _
  have ha23 : X 5 (23 : Fin 24) = 0 := entries_X_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Y_20, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_L_2 (j : Fin 24) : L 2 j = if j.val = 1 then 1 else 0 := by
  fin_cases j
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (1 : ℝ) * 1 = 1
    norm_num
  · change (1 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num
  · change (0 : ℝ) * 1 = 0
    norm_num
  · change (0 : ℝ) * 0 = 0
    norm_num


theorem entries_XYL_5 (j : Fin 24) : row_XYL 5 j = if j.val = 1 then 1 else 0 := by
  have he : row_XYL = row_XY * L := by
    unfold row_XYL
    rfl
  have ha0 : row_XY 5 (0 : Fin 24) = 0 := entries_XY_5 _
  have ha1 : row_XY 5 (1 : Fin 24) = 0 := entries_XY_5 _
  have ha2 : row_XY 5 (2 : Fin 24) = 1 := entries_XY_5 _
  have ha3 : row_XY 5 (3 : Fin 24) = 0 := entries_XY_5 _
  have ha4 : row_XY 5 (4 : Fin 24) = 0 := entries_XY_5 _
  have ha5 : row_XY 5 (5 : Fin 24) = 0 := entries_XY_5 _
  have ha6 : row_XY 5 (6 : Fin 24) = 0 := entries_XY_5 _
  have ha7 : row_XY 5 (7 : Fin 24) = 0 := entries_XY_5 _
  have ha8 : row_XY 5 (8 : Fin 24) = 0 := entries_XY_5 _
  have ha9 : row_XY 5 (9 : Fin 24) = 0 := entries_XY_5 _
  have ha10 : row_XY 5 (10 : Fin 24) = 0 := entries_XY_5 _
  have ha11 : row_XY 5 (11 : Fin 24) = 0 := entries_XY_5 _
  have ha12 : row_XY 5 (12 : Fin 24) = 0 := entries_XY_5 _
  have ha13 : row_XY 5 (13 : Fin 24) = 0 := entries_XY_5 _
  have ha14 : row_XY 5 (14 : Fin 24) = 0 := entries_XY_5 _
  have ha15 : row_XY 5 (15 : Fin 24) = 0 := entries_XY_5 _
  have ha16 : row_XY 5 (16 : Fin 24) = 0 := entries_XY_5 _
  have ha17 : row_XY 5 (17 : Fin 24) = 0 := entries_XY_5 _
  have ha18 : row_XY 5 (18 : Fin 24) = 0 := entries_XY_5 _
  have ha19 : row_XY 5 (19 : Fin 24) = 0 := entries_XY_5 _
  have ha20 : row_XY 5 (20 : Fin 24) = 0 := entries_XY_5 _
  have ha21 : row_XY 5 (21 : Fin 24) = 0 := entries_XY_5 _
  have ha22 : row_XY 5 (22 : Fin 24) = 0 := entries_XY_5 _
  have ha23 : row_XY 5 (23 : Fin 24) = 0 := entries_XY_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_2, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_negXYL_5 (j : Fin 24) : row_negXYL 5 j = if j.val = 1 then (-16 / 3 : ℝ) else 0 := by
  have he : row_negXYL = (-16 / 3 : ℝ) • row_XYL := by
    unfold row_negXYL
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_XYL_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_first0_5 (j : Fin 24) : row_first0 5 j = if j.val = 1 then (-32 / 3 : ℝ) else 0 := by
  have he : row_first0 = row_posTt + row_negXYL := by
    unfold row_first0
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_posTt_5, entries_negXYL_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_TtTt_5 (j : Fin 24) : row_TtTt 5 j = if j.val = 5 then 1 else 0 := by
  have he : row_TtTt = Tt * Tt := by
    unfold row_TtTt
    rfl
  have ha0 : Tt 5 (0 : Fin 24) = 0 := entries_Tt_5 _
  have ha1 : Tt 5 (1 : Fin 24) = -1 := entries_Tt_5 _
  have ha2 : Tt 5 (2 : Fin 24) = 0 := entries_Tt_5 _
  have ha3 : Tt 5 (3 : Fin 24) = 0 := entries_Tt_5 _
  have ha4 : Tt 5 (4 : Fin 24) = 0 := entries_Tt_5 _
  have ha5 : Tt 5 (5 : Fin 24) = 0 := entries_Tt_5 _
  have ha6 : Tt 5 (6 : Fin 24) = 0 := entries_Tt_5 _
  have ha7 : Tt 5 (7 : Fin 24) = 0 := entries_Tt_5 _
  have ha8 : Tt 5 (8 : Fin 24) = 0 := entries_Tt_5 _
  have ha9 : Tt 5 (9 : Fin 24) = 0 := entries_Tt_5 _
  have ha10 : Tt 5 (10 : Fin 24) = 0 := entries_Tt_5 _
  have ha11 : Tt 5 (11 : Fin 24) = 0 := entries_Tt_5 _
  have ha12 : Tt 5 (12 : Fin 24) = 0 := entries_Tt_5 _
  have ha13 : Tt 5 (13 : Fin 24) = 0 := entries_Tt_5 _
  have ha14 : Tt 5 (14 : Fin 24) = 0 := entries_Tt_5 _
  have ha15 : Tt 5 (15 : Fin 24) = 0 := entries_Tt_5 _
  have ha16 : Tt 5 (16 : Fin 24) = 0 := entries_Tt_5 _
  have ha17 : Tt 5 (17 : Fin 24) = 0 := entries_Tt_5 _
  have ha18 : Tt 5 (18 : Fin 24) = 0 := entries_Tt_5 _
  have ha19 : Tt 5 (19 : Fin 24) = 0 := entries_Tt_5 _
  have ha20 : Tt 5 (20 : Fin 24) = 0 := entries_Tt_5 _
  have ha21 : Tt 5 (21 : Fin 24) = 0 := entries_Tt_5 _
  have ha22 : Tt 5 (22 : Fin 24) = 0 := entries_Tt_5 _
  have ha23 : Tt 5 (23 : Fin 24) = 0 := entries_Tt_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_Tt_1, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_posTtTt_5 (j : Fin 24) : row_posTtTt 5 j = if j.val = 5 then 16 else 0 := by
  have he : row_posTtTt = 16 • row_TtTt := by
    unfold row_posTtTt
    rfl
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_TtTt_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_C0_5 (j : Fin 24) : C0 5 j = if j.val = 1 then (-32 / 3 : ℝ) else if j.val = 5 then 16 else 0 := by
  have he : C0 = row_first0 + row_posTtTt := by
    unfold C0
    simp only [row_GG, row_GL, row_LL, row_LTx, row_TT, row_TTt, row_TtT, row_TtTt, row_TxL, row_XTt, row_XTx, row_XY, row_XYL, row_YL, row_Ycom, row_comLTx, row_first0, row_first1, row_inside2, row_last1, row_negXTt, row_negXYL, row_negYL, row_posTt, row_posTtTt, row_posXTx, row_posYcom, row_sum2]
    module
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, entries_first0_5, entries_posTtTt_5, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_GG_5 (j : Fin 24) : row_GG 5 j = if j.val = 5 then -1 else 0 := by
  have he : row_GG = G * G := by
    unfold row_GG
    rfl
  have ha0 : G 5 (0 : Fin 24) = 0 := entries_G_5 _
  have ha1 : G 5 (1 : Fin 24) = 0 := entries_G_5 _
  have ha2 : G 5 (2 : Fin 24) = 0 := entries_G_5 _
  have ha3 : G 5 (3 : Fin 24) = 0 := entries_G_5 _
  have ha4 : G 5 (4 : Fin 24) = 1 := entries_G_5 _
  have ha5 : G 5 (5 : Fin 24) = 0 := entries_G_5 _
  have ha6 : G 5 (6 : Fin 24) = 0 := entries_G_5 _
  have ha7 : G 5 (7 : Fin 24) = 0 := entries_G_5 _
  have ha8 : G 5 (8 : Fin 24) = 0 := entries_G_5 _
  have ha9 : G 5 (9 : Fin 24) = 0 := entries_G_5 _
  have ha10 : G 5 (10 : Fin 24) = 0 := entries_G_5 _
  have ha11 : G 5 (11 : Fin 24) = 0 := entries_G_5 _
  have ha12 : G 5 (12 : Fin 24) = 0 := entries_G_5 _
  have ha13 : G 5 (13 : Fin 24) = 0 := entries_G_5 _
  have ha14 : G 5 (14 : Fin 24) = 0 := entries_G_5 _
  have ha15 : G 5 (15 : Fin 24) = 0 := entries_G_5 _
  have ha16 : G 5 (16 : Fin 24) = 0 := entries_G_5 _
  have ha17 : G 5 (17 : Fin 24) = 0 := entries_G_5 _
  have ha18 : G 5 (18 : Fin 24) = 0 := entries_G_5 _
  have ha19 : G 5 (19 : Fin 24) = 0 := entries_G_5 _
  have ha20 : G 5 (20 : Fin 24) = 0 := entries_G_5 _
  have ha21 : G 5 (21 : Fin 24) = 0 := entries_G_5 _
  have ha22 : G 5 (22 : Fin 24) = 0 := entries_G_5 _
  have ha23 : G 5 (23 : Fin 24) = 0 := entries_G_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_G_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_GL_5 (j : Fin 24) : row_GL 5 j = if j.val = 5 then -1 else 0 := by
  have he : row_GL = G * L := by
    unfold row_GL
    rfl
  have ha0 : G 5 (0 : Fin 24) = 0 := entries_G_5 _
  have ha1 : G 5 (1 : Fin 24) = 0 := entries_G_5 _
  have ha2 : G 5 (2 : Fin 24) = 0 := entries_G_5 _
  have ha3 : G 5 (3 : Fin 24) = 0 := entries_G_5 _
  have ha4 : G 5 (4 : Fin 24) = 1 := entries_G_5 _
  have ha5 : G 5 (5 : Fin 24) = 0 := entries_G_5 _
  have ha6 : G 5 (6 : Fin 24) = 0 := entries_G_5 _
  have ha7 : G 5 (7 : Fin 24) = 0 := entries_G_5 _
  have ha8 : G 5 (8 : Fin 24) = 0 := entries_G_5 _
  have ha9 : G 5 (9 : Fin 24) = 0 := entries_G_5 _
  have ha10 : G 5 (10 : Fin 24) = 0 := entries_G_5 _
  have ha11 : G 5 (11 : Fin 24) = 0 := entries_G_5 _
  have ha12 : G 5 (12 : Fin 24) = 0 := entries_G_5 _
  have ha13 : G 5 (13 : Fin 24) = 0 := entries_G_5 _
  have ha14 : G 5 (14 : Fin 24) = 0 := entries_G_5 _
  have ha15 : G 5 (15 : Fin 24) = 0 := entries_G_5 _
  have ha16 : G 5 (16 : Fin 24) = 0 := entries_G_5 _
  have ha17 : G 5 (17 : Fin 24) = 0 := entries_G_5 _
  have ha18 : G 5 (18 : Fin 24) = 0 := entries_G_5 _
  have ha19 : G 5 (19 : Fin 24) = 0 := entries_G_5 _
  have ha20 : G 5 (20 : Fin 24) = 0 := entries_G_5 _
  have ha21 : G 5 (21 : Fin 24) = 0 := entries_G_5 _
  have ha22 : G 5 (22 : Fin 24) = 0 := entries_G_5 _
  have ha23 : G 5 (23 : Fin 24) = 0 := entries_G_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num

theorem entries_LL_5 (j : Fin 24) : row_LL 5 j = if j.val = 5 then -1 else 0 := by
  have he : row_LL = L * L := by
    unfold row_LL
    rfl
  have ha0 : L 5 (0 : Fin 24) = 0 := entries_L_5 _
  have ha1 : L 5 (1 : Fin 24) = 0 := entries_L_5 _
  have ha2 : L 5 (2 : Fin 24) = 0 := entries_L_5 _
  have ha3 : L 5 (3 : Fin 24) = 0 := entries_L_5 _
  have ha4 : L 5 (4 : Fin 24) = 1 := entries_L_5 _
  have ha5 : L 5 (5 : Fin 24) = 0 := entries_L_5 _
  have ha6 : L 5 (6 : Fin 24) = 0 := entries_L_5 _
  have ha7 : L 5 (7 : Fin 24) = 0 := entries_L_5 _
  have ha8 : L 5 (8 : Fin 24) = 0 := entries_L_5 _
  have ha9 : L 5 (9 : Fin 24) = 0 := entries_L_5 _
  have ha10 : L 5 (10 : Fin 24) = 0 := entries_L_5 _
  have ha11 : L 5 (11 : Fin 24) = 0 := entries_L_5 _
  have ha12 : L 5 (12 : Fin 24) = 0 := entries_L_5 _
  have ha13 : L 5 (13 : Fin 24) = 0 := entries_L_5 _
  have ha14 : L 5 (14 : Fin 24) = 0 := entries_L_5 _
  have ha15 : L 5 (15 : Fin 24) = 0 := entries_L_5 _
  have ha16 : L 5 (16 : Fin 24) = 0 := entries_L_5 _
  have ha17 : L 5 (17 : Fin 24) = 0 := entries_L_5 _
  have ha18 : L 5 (18 : Fin 24) = 0 := entries_L_5 _
  have ha19 : L 5 (19 : Fin 24) = 0 := entries_L_5 _
  have ha20 : L 5 (20 : Fin 24) = 0 := entries_L_5 _
  have ha21 : L 5 (21 : Fin 24) = 0 := entries_L_5 _
  have ha22 : L 5 (22 : Fin 24) = 0 := entries_L_5 _
  have ha23 : L 5 (23 : Fin 24) = 0 := entries_L_5 _
  rw [he]
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum24, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14, ha15, ha16, ha17, ha18, ha19, ha20, ha21, ha22, ha23, entries_L_4, zero_mul, add_zero, zero_add]
  all_goals fin_cases j <;> norm_num


noncomputable def mode (t : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
    CPhysOutputHermitianSymmetries134.lift (G + t • L)

theorem gram (t : ℝ) :
    (mode t).conjTranspose * mode t =
      (16 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
      ((8 : ℂ) * Complex.I) • CPhysOutputHermitianSymmetries134.lift (G + t • L) -
      CPhysOutputHermitianSymmetries134.lift
        (G * G + (2 * t) • (G * L) + t ^ 2 • (L * L)) := by
  have hsk : (G + t • L).transpose = -(G + t • L) := by
    rw [Matrix.transpose_add, Matrix.transpose_smul,
      KWCPhysFrame007.G_skew, KWCPhysFrame007.L_skew]
    module
  have hstar : star ((4 : ℂ) * Complex.I) = -((4 : ℂ) * Complex.I) := by
    simp
  have hs : (mode t).conjTranspose = -mode t := by
    simp only [mode, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hstar,
      CPhysOutputHermitianSymmetries134.lift_conjTranspose, hsk,
      CPhysOutputHermitianSymmetries134.lift_neg, neg_smul]
    module
  have hsq : (G + t • L) * (G + t • L) =
      G * G + (2 * t) • (G * L) + t ^ 2 • (L * L) := by
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, KWCPhysFrame007.G_L_commute]
    module
  rw [hs, neg_mul]
  simp only [mode, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul,
    ← CPhysOutputHermitianSymmetries134.lift_mul, hsq]
  have hc : ((4 : ℂ) * Complex.I) * ((4 : ℂ) * Complex.I) = -16 := by
    calc _ = 16 * (Complex.I * Complex.I) := by ring
         _ = -16 := by rw [Complex.I_mul_I]; ring
  rw [hc]
  module

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
    CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
    (1 : Matrix (Fin 24) (Fin 24) ℂ)

theorem complex_one_row (j : Fin 24) :
    (1 : Matrix (Fin 24) (Fin 24) ℂ) 4 j =
      ((if j.val = 4 then 1 else 0 : ℝ) : ℂ) := by
  fin_cases j <;> rfl

theorem residual_parts (h : ℝ) (j : Fin 24) :
    (residual h 4 j).re =
      (p h)⁻¹ * (15 * (if j.val = 4 then 1 else 0) -
        (15 / 16 : ℝ) * row_GG 4 j - 2 * a h * row_GL 4 j -
        (a h) ^ 2 * row_LL 4 j) +
      (h ^ 2 * (q h) ^ 2)⁻¹ *
        ((s h) ^ 4 * C4 4 j + ((s h) ^ 2 * h ^ 2) * C2 4 j +
          (s h * h ^ 3) * C1 4 j + h ^ 4 * C0 4 j) +
      (1 / (16 * h ^ 2) + 39 / 64) * (if j.val = 4 then 1 else 0) ∧
    (residual h 4 j).im =
      (p h)⁻¹ * (-8 * ((15 / 16 : ℝ) * G 4 j + a h * L 4 j)) := by
  unfold residual
  rw [gram, gram, nwf]
  simp only [CPhysOutputHermitianSymmetries134.lift_add,
    CPhysOutputHermitianSymmetries134.lift_smul]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, complex_one_row, row_GG, row_GL, row_LL]
  have hfrac : (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) := by push_cast; rfl
  rw [hfrac]
  norm_num only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_zero, Complex.zero_re,
    Complex.zero_im]
  have h16r : Complex.re (16 : ℂ) = 16 := rfl
  have h16i : Complex.im (16 : ℂ) = 0 := rfl
  have h8r : Complex.re (8 : ℂ) = 8 := rfl
  have h8i : Complex.im (8 : ℂ) = 0 := rfl
  simp only [h16r, h16i, h8r, h8i]
  constructor <;> ring

theorem complex_one_row5 (j : Fin 24) :
    (1 : Matrix (Fin 24) (Fin 24) ℂ) 5 j =
      ((if j.val = 5 then 1 else 0 : ℝ) : ℂ) := by
  fin_cases j <;> rfl

theorem residual_parts5 (h : ℝ) (j : Fin 24) :
    (residual h 5 j).re =
      (p h)⁻¹ * (15 * (if j.val = 5 then 1 else 0) -
        (15 / 16 : ℝ) * row_GG 5 j - 2 * a h * row_GL 5 j -
        (a h) ^ 2 * row_LL 5 j) +
      (h ^ 2 * (q h) ^ 2)⁻¹ *
        ((s h) ^ 4 * C4 5 j + ((s h) ^ 2 * h ^ 2) * C2 5 j +
          (s h * h ^ 3) * C1 5 j + h ^ 4 * C0 5 j) +
      (1 / (16 * h ^ 2) + 39 / 64) * (if j.val = 5 then 1 else 0) ∧
    (residual h 5 j).im =
      (p h)⁻¹ * (-8 * ((15 / 16 : ℝ) * G 5 j + a h * L 5 j)) := by
  unfold residual
  rw [gram, gram, nwf]
  simp only [CPhysOutputHermitianSymmetries134.lift_add,
    CPhysOutputHermitianSymmetries134.lift_smul]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply,
    Complex.ofRealHom_eq_coe, complex_one_row5, row_GG, row_GL, row_LL]
  have hfrac : (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) := by push_cast; rfl
  rw [hfrac]
  norm_num only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.add_im,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_zero, Complex.zero_re,
    Complex.zero_im]
  have h16r : Complex.re (16 : ℂ) = 16 := rfl
  have h16i : Complex.im (16 : ℂ) = 0 := rfl
  have h8r : Complex.re (8 : ℂ) = 8 := rfl
  have h8i : Complex.im (8 : ℂ) = 0 := rfl
  simp only [h16r, h16i, h8r, h8i]
  constructor <;> ring

noncomputable def scale (z : ℝ) : ℝ :=
  64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2


theorem data_4_0 : B557.pget B016.Q016 4 0 = [] := rfl

theorem data_4_1 : B557.pget B016.Q016 4 1 = [] := rfl

theorem data_4_2 : B557.pget B016.Q016 4 2 = [0, 0, 0, 0, 24576, 0, 0, 0, -49152, 0, 0, 0, 24576, 0, 0, 0, 0] := rfl

theorem data_4_3 : B557.pget B016.Q016 4 3 = [] := rfl

theorem data_4_4 : B557.pget B016.Q016 4 4 = [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] := rfl

theorem data_4_5 : B557.pget B016.Q016 4 5 = [] := rfl

theorem data_4_6 : B557.pget B016.Q016 4 6 = [] := rfl

theorem data_4_7 : B557.pget B016.Q016 4 7 = [] := rfl

theorem data_4_8 : B557.pget B016.Q016 4 8 = [] := rfl

theorem data_4_9 : B557.pget B016.Q016 4 9 = [] := rfl

theorem data_4_10 : B557.pget B016.Q016 4 10 = [] := rfl

theorem data_4_11 : B557.pget B016.Q016 4 11 = [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] := rfl

theorem data_4_12 : B557.pget B016.Q016 4 12 = [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] := rfl

theorem data_4_13 : B557.pget B016.Q016 4 13 = [] := rfl

theorem data_4_14 : B557.pget B016.Q016 4 14 = [] := rfl

theorem data_4_15 : B557.pget B016.Q016 4 15 = [] := rfl

theorem data_4_16 : B557.pget B016.Q016 4 16 = [] := rfl

theorem data_4_17 : B557.pget B016.Q016 4 17 = [] := rfl

theorem data_4_18 : B557.pget B016.Q016 4 18 = [] := rfl

theorem data_4_19 : B557.pget B016.Q016 4 19 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_4_20 : B557.pget B016.Q016 4 20 = [] := rfl

theorem data_4_21 : B557.pget B016.Q016 4 21 = [] := rfl

theorem data_4_22 : B557.pget B016.Q016 4 22 = [] := rfl

theorem data_4_23 : B557.pget B016.Q016 4 23 = [] := rfl

theorem data_4_24 : B557.pget B016.Q016 4 24 = [] := rfl

theorem data_4_25 : B557.pget B016.Q016 4 25 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_4_26 : B557.pget B016.Q016 4 26 = [] := rfl

theorem data_4_27 : B557.pget B016.Q016 4 27 = [] := rfl

theorem data_4_28 : B557.pget B016.Q016 4 28 = [] := rfl

theorem data_4_29 : B557.pget B016.Q016 4 29 = [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] := rfl

theorem data_4_30 : B557.pget B016.Q016 4 30 = [] := rfl

theorem data_4_31 : B557.pget B016.Q016 4 31 = [] := rfl

theorem data_4_32 : B557.pget B016.Q016 4 32 = [] := rfl

theorem data_4_33 : B557.pget B016.Q016 4 33 = [] := rfl

theorem data_4_34 : B557.pget B016.Q016 4 34 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_4_35 : B557.pget B016.Q016 4 35 = [] := rfl

theorem data_4_36 : B557.pget B016.Q016 4 36 = [] := rfl

theorem data_4_37 : B557.pget B016.Q016 4 37 = [] := rfl

theorem data_4_38 : B557.pget B016.Q016 4 38 = [] := rfl

theorem data_4_39 : B557.pget B016.Q016 4 39 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_4_40 : B557.pget B016.Q016 4 40 = [] := rfl

theorem data_4_41 : B557.pget B016.Q016 4 41 = [] := rfl

theorem data_4_42 : B557.pget B016.Q016 4 42 = [] := rfl

theorem data_4_43 : B557.pget B016.Q016 4 43 = [] := rfl

theorem data_4_44 : B557.pget B016.Q016 4 44 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_4_45 : B557.pget B016.Q016 4 45 = [] := rfl

theorem data_4_46 : B557.pget B016.Q016 4 46 = [] := rfl

theorem data_4_47 : B557.pget B016.Q016 4 47 = [] := rfl

theorem data_28_0 : B557.pget B016.Q016 28 0 = [] := rfl

theorem data_28_1 : B557.pget B016.Q016 28 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_28_2 : B557.pget B016.Q016 28 2 = [] := rfl

theorem data_28_3 : B557.pget B016.Q016 28 3 = [] := rfl

theorem data_28_4 : B557.pget B016.Q016 28 4 = [] := rfl

theorem data_28_5 : B557.pget B016.Q016 28 5 = [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] := rfl

theorem data_28_6 : B557.pget B016.Q016 28 6 = [] := rfl

theorem data_28_7 : B557.pget B016.Q016 28 7 = [] := rfl

theorem data_28_8 : B557.pget B016.Q016 28 8 = [] := rfl

theorem data_28_9 : B557.pget B016.Q016 28 9 = [] := rfl

theorem data_28_10 : B557.pget B016.Q016 28 10 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_28_11 : B557.pget B016.Q016 28 11 = [] := rfl

theorem data_28_12 : B557.pget B016.Q016 28 12 = [] := rfl

theorem data_28_13 : B557.pget B016.Q016 28 13 = [] := rfl

theorem data_28_14 : B557.pget B016.Q016 28 14 = [] := rfl

theorem data_28_15 : B557.pget B016.Q016 28 15 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_28_16 : B557.pget B016.Q016 28 16 = [] := rfl

theorem data_28_17 : B557.pget B016.Q016 28 17 = [] := rfl

theorem data_28_18 : B557.pget B016.Q016 28 18 = [] := rfl

theorem data_28_19 : B557.pget B016.Q016 28 19 = [] := rfl

theorem data_28_20 : B557.pget B016.Q016 28 20 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_28_21 : B557.pget B016.Q016 28 21 = [] := rfl

theorem data_28_22 : B557.pget B016.Q016 28 22 = [] := rfl

theorem data_28_23 : B557.pget B016.Q016 28 23 = [] := rfl

theorem data_28_24 : B557.pget B016.Q016 28 24 = [] := rfl

theorem data_28_25 : B557.pget B016.Q016 28 25 = [] := rfl

theorem data_28_26 : B557.pget B016.Q016 28 26 = [0, 0, 0, 0, 24576, 0, 0, 0, -49152, 0, 0, 0, 24576, 0, 0, 0, 0] := rfl

theorem data_28_27 : B557.pget B016.Q016 28 27 = [] := rfl

theorem data_28_28 : B557.pget B016.Q016 28 28 = [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] := rfl

theorem data_28_29 : B557.pget B016.Q016 28 29 = [] := rfl

theorem data_28_30 : B557.pget B016.Q016 28 30 = [] := rfl

theorem data_28_31 : B557.pget B016.Q016 28 31 = [] := rfl

theorem data_28_32 : B557.pget B016.Q016 28 32 = [] := rfl

theorem data_28_33 : B557.pget B016.Q016 28 33 = [] := rfl

theorem data_28_34 : B557.pget B016.Q016 28 34 = [] := rfl

theorem data_28_35 : B557.pget B016.Q016 28 35 = [0, 0, 0, -12288, 0, 12288, 0, 24576, 0, -24576, 0, -12288, 0, 12288, 0, 0, 0] := rfl

theorem data_28_36 : B557.pget B016.Q016 28 36 = [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] := rfl

theorem data_28_37 : B557.pget B016.Q016 28 37 = [] := rfl

theorem data_28_38 : B557.pget B016.Q016 28 38 = [] := rfl

theorem data_28_39 : B557.pget B016.Q016 28 39 = [] := rfl

theorem data_28_40 : B557.pget B016.Q016 28 40 = [] := rfl

theorem data_28_41 : B557.pget B016.Q016 28 41 = [] := rfl

theorem data_28_42 : B557.pget B016.Q016 28 42 = [] := rfl

theorem data_28_43 : B557.pget B016.Q016 28 43 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_28_44 : B557.pget B016.Q016 28 44 = [] := rfl

theorem data_28_45 : B557.pget B016.Q016 28 45 = [] := rfl

theorem data_28_46 : B557.pget B016.Q016 28 46 = [] := rfl

theorem data_28_47 : B557.pget B016.Q016 28 47 = [] := rfl

theorem clear_4_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 0) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 0).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_4_0, hn.1]
  have hvC4 : C4 4 (0 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (0 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (0 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (0 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (0 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (0 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (0 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (0 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (0 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (0 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 1) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 1).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_4_1, hn.1]
  have hvC4 : C4 4 (1 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (1 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (1 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (1 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (1 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (1 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (1 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (1 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (1 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (1 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 2) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 2).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_4_2, hn.1]
  have hvC4 : C4 4 (2 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (2 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (2 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (2 : Fin 24) = (32 / 3 : ℝ) := entries_C0_4 _
  have hvGG : row_GG 4 (2 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (2 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (2 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (2 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (2 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (2 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_4_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 3) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 3).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_4_3, hn.1]
  have hvC4 : C4 4 (3 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (3 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (3 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (3 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (3 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (3 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (3 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (3 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (3 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (3 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 4) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 4).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_4_4, hn.1]
  have hvC4 : C4 4 (4 : Fin 24) = 2 := entries_C4_4 _
  have hvC2 : C2 4 (4 : Fin 24) = 8 := entries_C2_4 _
  have hvC1 : C1 4 (4 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (4 : Fin 24) = 16 := entries_C0_4 _
  have hvGG : row_GG 4 (4 : Fin 24) = -1 := entries_GG_4 _
  have hvGL : row_GL 4 (4 : Fin 24) = -1 := entries_GL_4 _
  have hvLL : row_LL 4 (4 : Fin 24) = -1 := entries_LL_4 _
  have hvG : G 4 (4 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (4 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (4 : Fin 24).val = 4 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_4_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 5) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 5).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_4_5, hn.1]
  have hvC4 : C4 4 (5 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (5 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (5 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (5 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (5 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (5 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (5 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (5 : Fin 24) = -1 := entries_G_4 _
  have hvL : L 4 (5 : Fin 24) = -1 := entries_L_4 _
  have hvdelta : (if (5 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 6) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 6).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_4_6, hn.1]
  have hvC4 : C4 4 (6 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (6 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (6 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (6 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (6 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (6 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (6 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (6 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (6 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (6 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 7) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 7).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_4_7, hn.1]
  have hvC4 : C4 4 (7 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (7 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (7 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (7 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (7 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (7 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (7 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (7 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (7 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (7 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 8) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 8).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_4_8, hn.1]
  have hvC4 : C4 4 (8 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (8 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (8 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (8 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (8 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (8 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (8 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (8 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (8 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (8 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 9) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 9).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_4_9, hn.1]
  have hvC4 : C4 4 (9 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (9 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (9 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (9 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (9 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (9 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (9 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (9 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (9 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (9 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 10) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 10).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_4_10, hn.1]
  have hvC4 : C4 4 (10 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (10 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (10 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (10 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (10 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (10 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (10 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (10 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (10 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (10 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 11) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 11).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_4_11, hn.1]
  have hvC4 : C4 4 (11 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (11 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (11 : Fin 24) = (-32 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (11 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (11 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (11 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (11 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (11 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (11 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (11 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_4_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 12) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 12).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_4_12, hn.1]
  have hvC4 : C4 4 (12 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (12 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (12 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (12 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (12 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (12 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (12 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (12 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (12 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (12 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_4_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 13) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 13).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_4_13, hn.1]
  have hvC4 : C4 4 (13 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (13 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (13 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (13 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (13 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (13 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (13 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (13 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (13 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (13 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 14) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 14).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_4_14, hn.1]
  have hvC4 : C4 4 (14 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (14 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (14 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (14 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (14 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (14 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (14 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (14 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (14 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (14 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 15) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 15).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_4_15, hn.1]
  have hvC4 : C4 4 (15 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (15 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (15 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (15 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (15 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (15 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (15 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (15 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (15 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (15 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 16) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 16).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_4_16, hn.1]
  have hvC4 : C4 4 (16 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (16 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (16 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (16 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (16 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (16 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (16 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (16 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (16 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (16 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 17) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 17).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_4_17, hn.1]
  have hvC4 : C4 4 (17 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (17 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (17 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (17 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (17 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (17 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (17 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (17 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (17 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (17 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 18) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 18).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_4_18, hn.1]
  have hvC4 : C4 4 (18 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (18 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (18 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (18 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (18 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (18 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (18 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (18 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (18 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (18 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 19) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 19).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_4_19, hn.1]
  have hvC4 : C4 4 (19 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (19 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (19 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (19 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (19 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (19 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (19 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (19 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (19 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (19 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 20) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 20).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_4_20, hn.1]
  have hvC4 : C4 4 (20 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (20 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (20 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (20 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (20 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (20 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (20 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (20 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (20 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (20 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 21) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 21).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_4_21, hn.1]
  have hvC4 : C4 4 (21 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (21 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (21 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (21 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (21 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (21 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (21 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (21 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (21 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (21 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 22) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 22).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_4_22, hn.1]
  have hvC4 : C4 4 (22 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (22 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (22 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (22 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (22 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (22 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (22 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (22 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (22 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (22 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 23) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 23).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_4_23, hn.1]
  have hvC4 : C4 4 (23 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (23 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (23 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (23 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (23 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (23 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (23 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (23 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (23 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (23 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 24) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 0).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_4_24, hn.2]
  have hvC4 : C4 4 (0 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (0 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (0 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (0 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (0 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (0 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (0 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (0 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (0 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (0 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 25) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 1).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_4_25, hn.2]
  have hvC4 : C4 4 (1 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (1 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (1 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (1 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (1 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (1 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (1 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (1 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (1 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (1 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 26) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 2).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_4_26, hn.2]
  have hvC4 : C4 4 (2 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (2 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (2 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (2 : Fin 24) = (32 / 3 : ℝ) := entries_C0_4 _
  have hvGG : row_GG 4 (2 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (2 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (2 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (2 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (2 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (2 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 27) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 3).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_4_27, hn.2]
  have hvC4 : C4 4 (3 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (3 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (3 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (3 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (3 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (3 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (3 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (3 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (3 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (3 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 28) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 4).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_4_28, hn.2]
  have hvC4 : C4 4 (4 : Fin 24) = 2 := entries_C4_4 _
  have hvC2 : C2 4 (4 : Fin 24) = 8 := entries_C2_4 _
  have hvC1 : C1 4 (4 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (4 : Fin 24) = 16 := entries_C0_4 _
  have hvGG : row_GG 4 (4 : Fin 24) = -1 := entries_GG_4 _
  have hvGL : row_GL 4 (4 : Fin 24) = -1 := entries_GL_4 _
  have hvLL : row_LL 4 (4 : Fin 24) = -1 := entries_LL_4 _
  have hvG : G 4 (4 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (4 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (4 : Fin 24).val = 4 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 29) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 5).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_4_29, hn.2]
  have hvC4 : C4 4 (5 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (5 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (5 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (5 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (5 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (5 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (5 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (5 : Fin 24) = -1 := entries_G_4 _
  have hvL : L 4 (5 : Fin 24) = -1 := entries_L_4 _
  have hvdelta : (if (5 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_4_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 30) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 6).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_4_30, hn.2]
  have hvC4 : C4 4 (6 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (6 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (6 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (6 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (6 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (6 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (6 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (6 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (6 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (6 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 31) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 7).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_4_31, hn.2]
  have hvC4 : C4 4 (7 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (7 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (7 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (7 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (7 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (7 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (7 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (7 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (7 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (7 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 32) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 8).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_4_32, hn.2]
  have hvC4 : C4 4 (8 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (8 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (8 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (8 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (8 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (8 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (8 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (8 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (8 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (8 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 33) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 9).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_4_33, hn.2]
  have hvC4 : C4 4 (9 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (9 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (9 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (9 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (9 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (9 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (9 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (9 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (9 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (9 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 34) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 10).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_4_34, hn.2]
  have hvC4 : C4 4 (10 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (10 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (10 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (10 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (10 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (10 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (10 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (10 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (10 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (10 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 35) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 11).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_4_35, hn.2]
  have hvC4 : C4 4 (11 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (11 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (11 : Fin 24) = (-32 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (11 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (11 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (11 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (11 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (11 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (11 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (11 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 36) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 12).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_4_36, hn.2]
  have hvC4 : C4 4 (12 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (12 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (12 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (12 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (12 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (12 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (12 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (12 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (12 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (12 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 37) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 13).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_4_37, hn.2]
  have hvC4 : C4 4 (13 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (13 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (13 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (13 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (13 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (13 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (13 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (13 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (13 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (13 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 38) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 14).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_4_38, hn.2]
  have hvC4 : C4 4 (14 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (14 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (14 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (14 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (14 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (14 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (14 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (14 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (14 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (14 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 39) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 15).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_4_39, hn.2]
  have hvC4 : C4 4 (15 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (15 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (15 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (15 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (15 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (15 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (15 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (15 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (15 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (15 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 40) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 16).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_4_40, hn.2]
  have hvC4 : C4 4 (16 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (16 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (16 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (16 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (16 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (16 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (16 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (16 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (16 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (16 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 41) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 17).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_4_41, hn.2]
  have hvC4 : C4 4 (17 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (17 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (17 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (17 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (17 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (17 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (17 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (17 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (17 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (17 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 42) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 18).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_4_42, hn.2]
  have hvC4 : C4 4 (18 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (18 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (18 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (18 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (18 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (18 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (18 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (18 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (18 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (18 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 43) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 19).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_4_43, hn.2]
  have hvC4 : C4 4 (19 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (19 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (19 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (19 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (19 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (19 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (19 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (19 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (19 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (19 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 44) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 20).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_4_44, hn.2]
  have hvC4 : C4 4 (20 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (20 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (20 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (20 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (20 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (20 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (20 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (20 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (20 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (20 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 45) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 21).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_4_45, hn.2]
  have hvC4 : C4 4 (21 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (21 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (21 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (21 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (21 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (21 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (21 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (21 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (21 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (21 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 46) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 22).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_4_46, hn.2]
  have hvC4 : C4 4 (22 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (22 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (22 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (22 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (22 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (22 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (22 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (22 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (22 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (22 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_4_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 4 47) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 23).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_4_47, hn.2]
  have hvC4 : C4 4 (23 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (23 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (23 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (23 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (23 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (23 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (23 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (23 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (23 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (23 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 0) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 0).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_28_0, hn.2]
  have hvC4 : C4 4 (0 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (0 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (0 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (0 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (0 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (0 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (0 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (0 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (0 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (0 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 1) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 1).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_28_1, hn.2]
  have hvC4 : C4 4 (1 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (1 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (1 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (1 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (1 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (1 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (1 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (1 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (1 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (1 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 2) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 2).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_28_2, hn.2]
  have hvC4 : C4 4 (2 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (2 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (2 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (2 : Fin 24) = (32 / 3 : ℝ) := entries_C0_4 _
  have hvGG : row_GG 4 (2 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (2 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (2 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (2 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (2 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (2 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 3) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 3).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_28_3, hn.2]
  have hvC4 : C4 4 (3 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (3 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (3 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (3 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (3 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (3 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (3 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (3 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (3 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (3 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 4) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 4).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_28_4, hn.2]
  have hvC4 : C4 4 (4 : Fin 24) = 2 := entries_C4_4 _
  have hvC2 : C2 4 (4 : Fin 24) = 8 := entries_C2_4 _
  have hvC1 : C1 4 (4 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (4 : Fin 24) = 16 := entries_C0_4 _
  have hvGG : row_GG 4 (4 : Fin 24) = -1 := entries_GG_4 _
  have hvGL : row_GL 4 (4 : Fin 24) = -1 := entries_GL_4 _
  have hvLL : row_LL 4 (4 : Fin 24) = -1 := entries_LL_4 _
  have hvG : G 4 (4 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (4 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (4 : Fin 24).val = 4 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 5) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 5).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_28_5, hn.2]
  have hvC4 : C4 4 (5 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (5 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (5 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (5 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (5 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (5 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (5 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (5 : Fin 24) = -1 := entries_G_4 _
  have hvL : L 4 (5 : Fin 24) = -1 := entries_L_4 _
  have hvdelta : (if (5 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_28_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 6) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 6).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_28_6, hn.2]
  have hvC4 : C4 4 (6 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (6 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (6 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (6 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (6 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (6 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (6 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (6 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (6 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (6 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 7) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 7).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_28_7, hn.2]
  have hvC4 : C4 4 (7 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (7 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (7 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (7 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (7 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (7 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (7 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (7 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (7 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (7 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 8) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 8).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_28_8, hn.2]
  have hvC4 : C4 4 (8 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (8 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (8 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (8 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (8 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (8 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (8 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (8 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (8 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (8 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 9) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 9).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_28_9, hn.2]
  have hvC4 : C4 4 (9 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (9 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (9 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (9 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (9 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (9 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (9 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (9 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (9 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (9 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 10) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 10).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_28_10, hn.2]
  have hvC4 : C4 4 (10 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (10 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (10 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (10 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (10 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (10 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (10 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (10 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (10 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (10 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 11) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 11).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_28_11, hn.2]
  have hvC4 : C4 4 (11 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (11 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (11 : Fin 24) = (-32 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (11 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (11 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (11 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (11 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (11 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (11 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (11 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 12) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 12).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_28_12, hn.2]
  have hvC4 : C4 4 (12 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (12 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (12 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (12 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (12 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (12 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (12 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (12 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (12 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (12 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 13) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 13).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_28_13, hn.2]
  have hvC4 : C4 4 (13 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (13 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (13 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (13 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (13 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (13 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (13 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (13 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (13 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (13 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 14) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 14).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_28_14, hn.2]
  have hvC4 : C4 4 (14 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (14 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (14 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (14 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (14 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (14 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (14 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (14 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (14 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (14 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 15) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 15).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_28_15, hn.2]
  have hvC4 : C4 4 (15 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (15 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (15 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (15 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (15 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (15 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (15 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (15 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (15 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (15 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 16) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 16).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_28_16, hn.2]
  have hvC4 : C4 4 (16 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (16 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (16 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (16 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (16 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (16 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (16 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (16 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (16 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (16 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 17) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 17).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_28_17, hn.2]
  have hvC4 : C4 4 (17 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (17 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (17 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (17 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (17 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (17 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (17 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (17 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (17 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (17 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 18) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 18).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_28_18, hn.2]
  have hvC4 : C4 4 (18 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (18 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (18 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (18 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (18 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (18 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (18 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (18 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (18 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (18 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 19) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 19).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_28_19, hn.2]
  have hvC4 : C4 4 (19 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (19 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (19 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (19 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (19 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (19 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (19 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (19 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (19 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (19 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 20) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 20).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_28_20, hn.2]
  have hvC4 : C4 4 (20 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (20 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (20 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (20 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (20 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (20 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (20 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (20 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (20 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (20 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 21) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 21).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_28_21, hn.2]
  have hvC4 : C4 4 (21 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (21 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (21 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (21 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (21 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (21 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (21 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (21 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (21 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (21 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 22) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 22).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_28_22, hn.2]
  have hvC4 : C4 4 (22 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (22 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (22 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (22 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (22 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (22 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (22 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (22 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (22 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (22 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 23) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 23).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_28_23, hn.2]
  have hvC4 : C4 4 (23 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (23 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (23 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (23 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (23 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (23 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (23 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (23 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (23 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (23 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 24) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 0).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_28_24, hn.1]
  have hvC4 : C4 4 (0 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (0 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (0 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (0 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (0 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (0 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (0 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (0 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (0 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (0 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 25) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 1).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_28_25, hn.1]
  have hvC4 : C4 4 (1 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (1 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (1 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (1 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (1 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (1 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (1 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (1 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (1 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (1 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 26) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 2).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_28_26, hn.1]
  have hvC4 : C4 4 (2 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (2 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (2 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (2 : Fin 24) = (32 / 3 : ℝ) := entries_C0_4 _
  have hvGG : row_GG 4 (2 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (2 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (2 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (2 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (2 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (2 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_28_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 27) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 3).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_28_27, hn.1]
  have hvC4 : C4 4 (3 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (3 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (3 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (3 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (3 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (3 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (3 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (3 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (3 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (3 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 28) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 4).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_28_28, hn.1]
  have hvC4 : C4 4 (4 : Fin 24) = 2 := entries_C4_4 _
  have hvC2 : C2 4 (4 : Fin 24) = 8 := entries_C2_4 _
  have hvC1 : C1 4 (4 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (4 : Fin 24) = 16 := entries_C0_4 _
  have hvGG : row_GG 4 (4 : Fin 24) = -1 := entries_GG_4 _
  have hvGL : row_GL 4 (4 : Fin 24) = -1 := entries_GL_4 _
  have hvLL : row_LL 4 (4 : Fin 24) = -1 := entries_LL_4 _
  have hvG : G 4 (4 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (4 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (4 : Fin 24).val = 4 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_28_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 29) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 5).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_28_29, hn.1]
  have hvC4 : C4 4 (5 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (5 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (5 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (5 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (5 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (5 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (5 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (5 : Fin 24) = -1 := entries_G_4 _
  have hvL : L 4 (5 : Fin 24) = -1 := entries_L_4 _
  have hvdelta : (if (5 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 30) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 6).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_28_30, hn.1]
  have hvC4 : C4 4 (6 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (6 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (6 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (6 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (6 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (6 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (6 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (6 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (6 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (6 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 31) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 7).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_28_31, hn.1]
  have hvC4 : C4 4 (7 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (7 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (7 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (7 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (7 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (7 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (7 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (7 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (7 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (7 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 32) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 8).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_28_32, hn.1]
  have hvC4 : C4 4 (8 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (8 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (8 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (8 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (8 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (8 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (8 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (8 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (8 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (8 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 33) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 9).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_28_33, hn.1]
  have hvC4 : C4 4 (9 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (9 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (9 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (9 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (9 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (9 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (9 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (9 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (9 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (9 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 34) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 10).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_28_34, hn.1]
  have hvC4 : C4 4 (10 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (10 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (10 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (10 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (10 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (10 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (10 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (10 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (10 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (10 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 35) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 11).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_28_35, hn.1]
  have hvC4 : C4 4 (11 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (11 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (11 : Fin 24) = (-32 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (11 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (11 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (11 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (11 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (11 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (11 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (11 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_28_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 36) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 12).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_28_36, hn.1]
  have hvC4 : C4 4 (12 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (12 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (12 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_4 _
  have hvC0 : C0 4 (12 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (12 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (12 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (12 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (12 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (12 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (12 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_28_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 37) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 13).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_28_37, hn.1]
  have hvC4 : C4 4 (13 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (13 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (13 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (13 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (13 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (13 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (13 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (13 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (13 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (13 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 38) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 14).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_28_38, hn.1]
  have hvC4 : C4 4 (14 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (14 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (14 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (14 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (14 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (14 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (14 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (14 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (14 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (14 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 39) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 15).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_28_39, hn.1]
  have hvC4 : C4 4 (15 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (15 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (15 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (15 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (15 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (15 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (15 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (15 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (15 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (15 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 40) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 16).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_28_40, hn.1]
  have hvC4 : C4 4 (16 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (16 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (16 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (16 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (16 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (16 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (16 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (16 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (16 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (16 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 41) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 17).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_28_41, hn.1]
  have hvC4 : C4 4 (17 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (17 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (17 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (17 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (17 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (17 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (17 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (17 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (17 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (17 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 42) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 18).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_28_42, hn.1]
  have hvC4 : C4 4 (18 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (18 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (18 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (18 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (18 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (18 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (18 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (18 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (18 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (18 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 43) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 19).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_28_43, hn.1]
  have hvC4 : C4 4 (19 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (19 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (19 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (19 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (19 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (19 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (19 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (19 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (19 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (19 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 44) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 20).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_28_44, hn.1]
  have hvC4 : C4 4 (20 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (20 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (20 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (20 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (20 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (20 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (20 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (20 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (20 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (20 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 45) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 21).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_28_45, hn.1]
  have hvC4 : C4 4 (21 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (21 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (21 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (21 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (21 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (21 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (21 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (21 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (21 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (21 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 46) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 22).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_28_46, hn.1]
  have hvC4 : C4 4 (22 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (22 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (22 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (22 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (22 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (22 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (22 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (22 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (22 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (22 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_28_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 28 47) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 4 23).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_28_47, hn.1]
  have hvC4 : C4 4 (23 : Fin 24) = 0 := entries_C4_4 _
  have hvC2 : C2 4 (23 : Fin 24) = 0 := entries_C2_4 _
  have hvC1 : C1 4 (23 : Fin 24) = 0 := entries_C1_4 _
  have hvC0 : C0 4 (23 : Fin 24) = 0 := entries_C0_4 _
  have hvGG : row_GG 4 (23 : Fin 24) = 0 := entries_GG_4 _
  have hvGL : row_GL 4 (23 : Fin 24) = 0 := entries_GL_4 _
  have hvLL : row_LL 4 (23 : Fin 24) = 0 := entries_LL_4 _
  have hvG : G 4 (23 : Fin 24) = 0 := entries_G_4 _
  have hvL : L 4 (23 : Fin 24) = 0 := entries_L_4 _
  have hvdelta : (if (23 : Fin 24).val = 4 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem quadrant_4_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 4 (j.val + 0)) z =
      scale z * ((residual (2 * z / (1 + z ^ 2)) 4 j).re) := by
  fin_cases j
  · exact clear_4_0 z hz0 hz1
  · exact clear_4_1 z hz0 hz1
  · exact clear_4_2 z hz0 hz1
  · exact clear_4_3 z hz0 hz1
  · exact clear_4_4 z hz0 hz1
  · exact clear_4_5 z hz0 hz1
  · exact clear_4_6 z hz0 hz1
  · exact clear_4_7 z hz0 hz1
  · exact clear_4_8 z hz0 hz1
  · exact clear_4_9 z hz0 hz1
  · exact clear_4_10 z hz0 hz1
  · exact clear_4_11 z hz0 hz1
  · exact clear_4_12 z hz0 hz1
  · exact clear_4_13 z hz0 hz1
  · exact clear_4_14 z hz0 hz1
  · exact clear_4_15 z hz0 hz1
  · exact clear_4_16 z hz0 hz1
  · exact clear_4_17 z hz0 hz1
  · exact clear_4_18 z hz0 hz1
  · exact clear_4_19 z hz0 hz1
  · exact clear_4_20 z hz0 hz1
  · exact clear_4_21 z hz0 hz1
  · exact clear_4_22 z hz0 hz1
  · exact clear_4_23 z hz0 hz1

theorem quadrant_4_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 4 (j.val + 24)) z =
      scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 j).im) := by
  fin_cases j
  · exact clear_4_24 z hz0 hz1
  · exact clear_4_25 z hz0 hz1
  · exact clear_4_26 z hz0 hz1
  · exact clear_4_27 z hz0 hz1
  · exact clear_4_28 z hz0 hz1
  · exact clear_4_29 z hz0 hz1
  · exact clear_4_30 z hz0 hz1
  · exact clear_4_31 z hz0 hz1
  · exact clear_4_32 z hz0 hz1
  · exact clear_4_33 z hz0 hz1
  · exact clear_4_34 z hz0 hz1
  · exact clear_4_35 z hz0 hz1
  · exact clear_4_36 z hz0 hz1
  · exact clear_4_37 z hz0 hz1
  · exact clear_4_38 z hz0 hz1
  · exact clear_4_39 z hz0 hz1
  · exact clear_4_40 z hz0 hz1
  · exact clear_4_41 z hz0 hz1
  · exact clear_4_42 z hz0 hz1
  · exact clear_4_43 z hz0 hz1
  · exact clear_4_44 z hz0 hz1
  · exact clear_4_45 z hz0 hz1
  · exact clear_4_46 z hz0 hz1
  · exact clear_4_47 z hz0 hz1

theorem quadrant_28_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 28 (j.val + 0)) z =
      scale z * ((residual (2 * z / (1 + z ^ 2)) 4 j).im) := by
  fin_cases j
  · exact clear_28_0 z hz0 hz1
  · exact clear_28_1 z hz0 hz1
  · exact clear_28_2 z hz0 hz1
  · exact clear_28_3 z hz0 hz1
  · exact clear_28_4 z hz0 hz1
  · exact clear_28_5 z hz0 hz1
  · exact clear_28_6 z hz0 hz1
  · exact clear_28_7 z hz0 hz1
  · exact clear_28_8 z hz0 hz1
  · exact clear_28_9 z hz0 hz1
  · exact clear_28_10 z hz0 hz1
  · exact clear_28_11 z hz0 hz1
  · exact clear_28_12 z hz0 hz1
  · exact clear_28_13 z hz0 hz1
  · exact clear_28_14 z hz0 hz1
  · exact clear_28_15 z hz0 hz1
  · exact clear_28_16 z hz0 hz1
  · exact clear_28_17 z hz0 hz1
  · exact clear_28_18 z hz0 hz1
  · exact clear_28_19 z hz0 hz1
  · exact clear_28_20 z hz0 hz1
  · exact clear_28_21 z hz0 hz1
  · exact clear_28_22 z hz0 hz1
  · exact clear_28_23 z hz0 hz1

theorem quadrant_28_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 28 (j.val + 24)) z =
      scale z * ((residual (2 * z / (1 + z ^ 2)) 4 j).re) := by
  fin_cases j
  · exact clear_28_24 z hz0 hz1
  · exact clear_28_25 z hz0 hz1
  · exact clear_28_26 z hz0 hz1
  · exact clear_28_27 z hz0 hz1
  · exact clear_28_28 z hz0 hz1
  · exact clear_28_29 z hz0 hz1
  · exact clear_28_30 z hz0 hz1
  · exact clear_28_31 z hz0 hz1
  · exact clear_28_32 z hz0 hz1
  · exact clear_28_33 z hz0 hz1
  · exact clear_28_34 z hz0 hz1
  · exact clear_28_35 z hz0 hz1
  · exact clear_28_36 z hz0 hz1
  · exact clear_28_37 z hz0 hz1
  · exact clear_28_38 z hz0 hz1
  · exact clear_28_39 z hz0 hz1
  · exact clear_28_40 z hz0 hz1
  · exact clear_28_41 z hz0 hz1
  · exact clear_28_42 z hz0 hz1
  · exact clear_28_43 z hz0 hz1
  · exact clear_28_44 z hz0 hz1
  · exact clear_28_45 z hz0 hz1
  · exact clear_28_46 z hz0 hz1
  · exact clear_28_47 z hz0 hz1

theorem literal_tail016_row_04
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 4 ∨ i.val = 28) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hF : F4 = mode (a h) := rfl
  have hJ : J4 = mode 0 := by simp only [J4, mode, zero_smul, add_zero]
  have hR : R4 = residual h := by simp only [R4, residual, hF, hJ]
  rcases hi with hi | hi
  · have hie : i = (4 : Fin 24).castAdd 24 := Fin.ext hi
    subst i
    induction j using Fin.addCases with
    | left j =>
      simp only [Ar, Fin.addCases_left, hR]
      change B557.pev (B557.pget B016.Q016 4 j.val) z =
        scale z * (residual (2 * z / (1 + z ^ 2)) 4 j).re
      simpa only [Nat.add_zero] using quadrant_4_0 z hz0 hz1 j
    | right j =>
      simp only [Ar, Fin.addCases_left, Fin.addCases_right, hR]
      change B557.pev (B557.pget B016.Q016 4 (24 + j.val)) z =
        scale z * (-(residual (2 * z / (1 + z ^ 2)) 4 j).im)
      simpa only [Nat.add_comm] using quadrant_4_24 z hz0 hz1 j
  · have hie : i = (4 : Fin 24).natAdd 24 := Fin.ext hi
    subst i
    induction j using Fin.addCases with
    | left j =>
      simp only [Ar, Fin.addCases_left, Fin.addCases_right, hR]
      change B557.pev (B557.pget B016.Q016 28 j.val) z =
        scale z * (residual (2 * z / (1 + z ^ 2)) 4 j).im
      simpa only [Nat.add_zero] using quadrant_28_0 z hz0 hz1 j
    | right j =>
      simp only [Ar, Fin.addCases_right, hR]
      change B557.pev (B557.pget B016.Q016 28 (24 + j.val)) z =
        scale z * (residual (2 * z / (1 + z ^ 2)) 4 j).re
      simpa only [Nat.add_comm] using quadrant_28_24 z hz0 hz1 j


theorem data_5_0 : B557.pget B016.Q016 5 0 = [] := rfl

theorem data_5_1 : B557.pget B016.Q016 5 1 = [0, 0, 0, 0, -24576, 0, 0, 0, 49152, 0, 0, 0, -24576, 0, 0, 0, 0] := rfl

theorem data_5_2 : B557.pget B016.Q016 5 2 = [] := rfl

theorem data_5_3 : B557.pget B016.Q016 5 3 = [] := rfl

theorem data_5_4 : B557.pget B016.Q016 5 4 = [] := rfl

theorem data_5_5 : B557.pget B016.Q016 5 5 = [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] := rfl

theorem data_5_6 : B557.pget B016.Q016 5 6 = [] := rfl

theorem data_5_7 : B557.pget B016.Q016 5 7 = [] := rfl

theorem data_5_8 : B557.pget B016.Q016 5 8 = [] := rfl

theorem data_5_9 : B557.pget B016.Q016 5 9 = [] := rfl

theorem data_5_10 : B557.pget B016.Q016 5 10 = [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] := rfl

theorem data_5_11 : B557.pget B016.Q016 5 11 = [] := rfl

theorem data_5_12 : B557.pget B016.Q016 5 12 = [] := rfl

theorem data_5_13 : B557.pget B016.Q016 5 13 = [] := rfl

theorem data_5_14 : B557.pget B016.Q016 5 14 = [] := rfl

theorem data_5_15 : B557.pget B016.Q016 5 15 = [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] := rfl

theorem data_5_16 : B557.pget B016.Q016 5 16 = [] := rfl

theorem data_5_17 : B557.pget B016.Q016 5 17 = [] := rfl

theorem data_5_18 : B557.pget B016.Q016 5 18 = [] := rfl

theorem data_5_19 : B557.pget B016.Q016 5 19 = [] := rfl

theorem data_5_20 : B557.pget B016.Q016 5 20 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_5_21 : B557.pget B016.Q016 5 21 = [] := rfl

theorem data_5_22 : B557.pget B016.Q016 5 22 = [] := rfl

theorem data_5_23 : B557.pget B016.Q016 5 23 = [] := rfl

theorem data_5_24 : B557.pget B016.Q016 5 24 = [] := rfl

theorem data_5_25 : B557.pget B016.Q016 5 25 = [] := rfl

theorem data_5_26 : B557.pget B016.Q016 5 26 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_5_27 : B557.pget B016.Q016 5 27 = [] := rfl

theorem data_5_28 : B557.pget B016.Q016 5 28 = [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] := rfl

theorem data_5_29 : B557.pget B016.Q016 5 29 = [] := rfl

theorem data_5_30 : B557.pget B016.Q016 5 30 = [] := rfl

theorem data_5_31 : B557.pget B016.Q016 5 31 = [] := rfl

theorem data_5_32 : B557.pget B016.Q016 5 32 = [] := rfl

theorem data_5_33 : B557.pget B016.Q016 5 33 = [] := rfl

theorem data_5_34 : B557.pget B016.Q016 5 34 = [] := rfl

theorem data_5_35 : B557.pget B016.Q016 5 35 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_5_36 : B557.pget B016.Q016 5 36 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_5_37 : B557.pget B016.Q016 5 37 = [] := rfl

theorem data_5_38 : B557.pget B016.Q016 5 38 = [] := rfl

theorem data_5_39 : B557.pget B016.Q016 5 39 = [] := rfl

theorem data_5_40 : B557.pget B016.Q016 5 40 = [] := rfl

theorem data_5_41 : B557.pget B016.Q016 5 41 = [] := rfl

theorem data_5_42 : B557.pget B016.Q016 5 42 = [] := rfl

theorem data_5_43 : B557.pget B016.Q016 5 43 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_5_44 : B557.pget B016.Q016 5 44 = [] := rfl

theorem data_5_45 : B557.pget B016.Q016 5 45 = [] := rfl

theorem data_5_46 : B557.pget B016.Q016 5 46 = [] := rfl

theorem data_5_47 : B557.pget B016.Q016 5 47 = [] := rfl

theorem data_29_0 : B557.pget B016.Q016 29 0 = [] := rfl

theorem data_29_1 : B557.pget B016.Q016 29 1 = [] := rfl

theorem data_29_2 : B557.pget B016.Q016 29 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_29_3 : B557.pget B016.Q016 29 3 = [] := rfl

theorem data_29_4 : B557.pget B016.Q016 29 4 = [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] := rfl

theorem data_29_5 : B557.pget B016.Q016 29 5 = [] := rfl

theorem data_29_6 : B557.pget B016.Q016 29 6 = [] := rfl

theorem data_29_7 : B557.pget B016.Q016 29 7 = [] := rfl

theorem data_29_8 : B557.pget B016.Q016 29 8 = [] := rfl

theorem data_29_9 : B557.pget B016.Q016 29 9 = [] := rfl

theorem data_29_10 : B557.pget B016.Q016 29 10 = [] := rfl

theorem data_29_11 : B557.pget B016.Q016 29 11 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_29_12 : B557.pget B016.Q016 29 12 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_29_13 : B557.pget B016.Q016 29 13 = [] := rfl

theorem data_29_14 : B557.pget B016.Q016 29 14 = [] := rfl

theorem data_29_15 : B557.pget B016.Q016 29 15 = [] := rfl

theorem data_29_16 : B557.pget B016.Q016 29 16 = [] := rfl

theorem data_29_17 : B557.pget B016.Q016 29 17 = [] := rfl

theorem data_29_18 : B557.pget B016.Q016 29 18 = [] := rfl

theorem data_29_19 : B557.pget B016.Q016 29 19 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_29_20 : B557.pget B016.Q016 29 20 = [] := rfl

theorem data_29_21 : B557.pget B016.Q016 29 21 = [] := rfl

theorem data_29_22 : B557.pget B016.Q016 29 22 = [] := rfl

theorem data_29_23 : B557.pget B016.Q016 29 23 = [] := rfl

theorem data_29_24 : B557.pget B016.Q016 29 24 = [] := rfl

theorem data_29_25 : B557.pget B016.Q016 29 25 = [0, 0, 0, 0, -24576, 0, 0, 0, 49152, 0, 0, 0, -24576, 0, 0, 0, 0] := rfl

theorem data_29_26 : B557.pget B016.Q016 29 26 = [] := rfl

theorem data_29_27 : B557.pget B016.Q016 29 27 = [] := rfl

theorem data_29_28 : B557.pget B016.Q016 29 28 = [] := rfl

theorem data_29_29 : B557.pget B016.Q016 29 29 = [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] := rfl

theorem data_29_30 : B557.pget B016.Q016 29 30 = [] := rfl

theorem data_29_31 : B557.pget B016.Q016 29 31 = [] := rfl

theorem data_29_32 : B557.pget B016.Q016 29 32 = [] := rfl

theorem data_29_33 : B557.pget B016.Q016 29 33 = [] := rfl

theorem data_29_34 : B557.pget B016.Q016 29 34 = [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] := rfl

theorem data_29_35 : B557.pget B016.Q016 29 35 = [] := rfl

theorem data_29_36 : B557.pget B016.Q016 29 36 = [] := rfl

theorem data_29_37 : B557.pget B016.Q016 29 37 = [] := rfl

theorem data_29_38 : B557.pget B016.Q016 29 38 = [] := rfl

theorem data_29_39 : B557.pget B016.Q016 29 39 = [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] := rfl

theorem data_29_40 : B557.pget B016.Q016 29 40 = [] := rfl

theorem data_29_41 : B557.pget B016.Q016 29 41 = [] := rfl

theorem data_29_42 : B557.pget B016.Q016 29 42 = [] := rfl

theorem data_29_43 : B557.pget B016.Q016 29 43 = [] := rfl

theorem data_29_44 : B557.pget B016.Q016 29 44 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

theorem data_29_45 : B557.pget B016.Q016 29 45 = [] := rfl

theorem data_29_46 : B557.pget B016.Q016 29 46 = [] := rfl

theorem data_29_47 : B557.pget B016.Q016 29 47 = [] := rfl

theorem clear_5_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 0) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 0).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_5_0, hn.1]
  have hvC4 : C4 5 (0 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (0 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (0 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (0 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (0 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (0 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (0 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (0 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (0 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (0 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 1) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 1).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_5_1, hn.1]
  have hvC4 : C4 5 (1 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (1 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (1 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (1 : Fin 24) = (-32 / 3 : ℝ) := entries_C0_5 _
  have hvGG : row_GG 5 (1 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (1 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (1 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (1 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (1 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (1 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_5_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 2) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 2).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_5_2, hn.1]
  have hvC4 : C4 5 (2 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (2 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (2 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (2 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (2 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (2 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (2 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (2 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (2 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (2 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 3) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 3).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_5_3, hn.1]
  have hvC4 : C4 5 (3 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (3 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (3 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (3 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (3 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (3 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (3 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (3 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (3 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (3 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 4) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 4).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_5_4, hn.1]
  have hvC4 : C4 5 (4 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (4 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (4 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (4 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (4 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (4 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (4 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (4 : Fin 24) = 1 := entries_G_5 _
  have hvL : L 5 (4 : Fin 24) = 1 := entries_L_5 _
  have hvdelta : (if (4 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 5) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 5).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_5_5, hn.1]
  have hvC4 : C4 5 (5 : Fin 24) = 2 := entries_C4_5 _
  have hvC2 : C2 5 (5 : Fin 24) = 8 := entries_C2_5 _
  have hvC1 : C1 5 (5 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (5 : Fin 24) = 16 := entries_C0_5 _
  have hvGG : row_GG 5 (5 : Fin 24) = -1 := entries_GG_5 _
  have hvGL : row_GL 5 (5 : Fin 24) = -1 := entries_GL_5 _
  have hvLL : row_LL 5 (5 : Fin 24) = -1 := entries_LL_5 _
  have hvG : G 5 (5 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (5 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (5 : Fin 24).val = 5 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_5_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 6) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 6).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_5_6, hn.1]
  have hvC4 : C4 5 (6 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (6 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (6 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (6 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (6 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (6 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (6 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (6 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (6 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (6 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 7) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 7).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_5_7, hn.1]
  have hvC4 : C4 5 (7 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (7 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (7 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (7 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (7 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (7 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (7 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (7 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (7 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (7 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 8) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 8).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_5_8, hn.1]
  have hvC4 : C4 5 (8 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (8 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (8 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (8 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (8 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (8 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (8 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (8 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (8 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (8 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 9) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 9).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_5_9, hn.1]
  have hvC4 : C4 5 (9 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (9 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (9 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (9 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (9 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (9 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (9 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (9 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (9 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (9 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 10) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 10).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_5_10, hn.1]
  have hvC4 : C4 5 (10 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (10 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (10 : Fin 24) = (32 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (10 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (10 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (10 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (10 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (10 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (10 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (10 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_5_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 11) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 11).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_5_11, hn.1]
  have hvC4 : C4 5 (11 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (11 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (11 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (11 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (11 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (11 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (11 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (11 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (11 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (11 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 12) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 12).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_5_12, hn.1]
  have hvC4 : C4 5 (12 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (12 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (12 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (12 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (12 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (12 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (12 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (12 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (12 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (12 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 13) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 13).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_5_13, hn.1]
  have hvC4 : C4 5 (13 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (13 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (13 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (13 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (13 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (13 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (13 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (13 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (13 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (13 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 14) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 14).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_5_14, hn.1]
  have hvC4 : C4 5 (14 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (14 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (14 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (14 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (14 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (14 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (14 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (14 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (14 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (14 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 15) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 15).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_5_15, hn.1]
  have hvC4 : C4 5 (15 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (15 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (15 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (15 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (15 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (15 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (15 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (15 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (15 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (15 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_5_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 16) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 16).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_5_16, hn.1]
  have hvC4 : C4 5 (16 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (16 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (16 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (16 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (16 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (16 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (16 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (16 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (16 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (16 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 17) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 17).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_5_17, hn.1]
  have hvC4 : C4 5 (17 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (17 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (17 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (17 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (17 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (17 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (17 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (17 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (17 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (17 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 18) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 18).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_5_18, hn.1]
  have hvC4 : C4 5 (18 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (18 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (18 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (18 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (18 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (18 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (18 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (18 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (18 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (18 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 19) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 19).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_5_19, hn.1]
  have hvC4 : C4 5 (19 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (19 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (19 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (19 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (19 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (19 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (19 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (19 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (19 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (19 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 20) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 20).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_5_20, hn.1]
  have hvC4 : C4 5 (20 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (20 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (20 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (20 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (20 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (20 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (20 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (20 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (20 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (20 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 21) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 21).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_5_21, hn.1]
  have hvC4 : C4 5 (21 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (21 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (21 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (21 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (21 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (21 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (21 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (21 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (21 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (21 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 22) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 22).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_5_22, hn.1]
  have hvC4 : C4 5 (22 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (22 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (22 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (22 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (22 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (22 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (22 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (22 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (22 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (22 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 23) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 23).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_5_23, hn.1]
  have hvC4 : C4 5 (23 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (23 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (23 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (23 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (23 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (23 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (23 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (23 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (23 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (23 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 24) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 0).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_5_24, hn.2]
  have hvC4 : C4 5 (0 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (0 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (0 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (0 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (0 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (0 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (0 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (0 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (0 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (0 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 25) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 1).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_5_25, hn.2]
  have hvC4 : C4 5 (1 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (1 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (1 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (1 : Fin 24) = (-32 / 3 : ℝ) := entries_C0_5 _
  have hvGG : row_GG 5 (1 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (1 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (1 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (1 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (1 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (1 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 26) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 2).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_5_26, hn.2]
  have hvC4 : C4 5 (2 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (2 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (2 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (2 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (2 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (2 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (2 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (2 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (2 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (2 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 27) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 3).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_5_27, hn.2]
  have hvC4 : C4 5 (3 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (3 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (3 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (3 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (3 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (3 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (3 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (3 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (3 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (3 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 28) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 4).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_5_28, hn.2]
  have hvC4 : C4 5 (4 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (4 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (4 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (4 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (4 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (4 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (4 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (4 : Fin 24) = 1 := entries_G_5 _
  have hvL : L 5 (4 : Fin 24) = 1 := entries_L_5 _
  have hvdelta : (if (4 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_5_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 29) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 5).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_5_29, hn.2]
  have hvC4 : C4 5 (5 : Fin 24) = 2 := entries_C4_5 _
  have hvC2 : C2 5 (5 : Fin 24) = 8 := entries_C2_5 _
  have hvC1 : C1 5 (5 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (5 : Fin 24) = 16 := entries_C0_5 _
  have hvGG : row_GG 5 (5 : Fin 24) = -1 := entries_GG_5 _
  have hvGL : row_GL 5 (5 : Fin 24) = -1 := entries_GL_5 _
  have hvLL : row_LL 5 (5 : Fin 24) = -1 := entries_LL_5 _
  have hvG : G 5 (5 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (5 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (5 : Fin 24).val = 5 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 30) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 6).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_5_30, hn.2]
  have hvC4 : C4 5 (6 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (6 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (6 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (6 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (6 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (6 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (6 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (6 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (6 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (6 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 31) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 7).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_5_31, hn.2]
  have hvC4 : C4 5 (7 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (7 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (7 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (7 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (7 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (7 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (7 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (7 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (7 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (7 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 32) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 8).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_5_32, hn.2]
  have hvC4 : C4 5 (8 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (8 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (8 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (8 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (8 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (8 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (8 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (8 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (8 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (8 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 33) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 9).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_5_33, hn.2]
  have hvC4 : C4 5 (9 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (9 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (9 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (9 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (9 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (9 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (9 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (9 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (9 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (9 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 34) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 10).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_5_34, hn.2]
  have hvC4 : C4 5 (10 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (10 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (10 : Fin 24) = (32 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (10 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (10 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (10 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (10 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (10 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (10 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (10 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 35) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 11).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_5_35, hn.2]
  have hvC4 : C4 5 (11 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (11 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (11 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (11 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (11 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (11 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (11 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (11 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (11 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (11 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 36) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 12).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_5_36, hn.2]
  have hvC4 : C4 5 (12 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (12 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (12 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (12 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (12 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (12 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (12 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (12 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (12 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (12 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 37) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 13).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_5_37, hn.2]
  have hvC4 : C4 5 (13 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (13 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (13 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (13 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (13 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (13 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (13 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (13 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (13 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (13 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 38) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 14).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_5_38, hn.2]
  have hvC4 : C4 5 (14 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (14 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (14 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (14 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (14 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (14 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (14 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (14 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (14 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (14 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 39) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 15).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_5_39, hn.2]
  have hvC4 : C4 5 (15 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (15 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (15 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (15 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (15 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (15 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (15 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (15 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (15 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (15 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 40) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 16).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_5_40, hn.2]
  have hvC4 : C4 5 (16 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (16 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (16 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (16 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (16 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (16 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (16 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (16 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (16 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (16 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 41) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 17).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_5_41, hn.2]
  have hvC4 : C4 5 (17 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (17 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (17 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (17 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (17 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (17 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (17 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (17 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (17 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (17 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 42) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 18).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_5_42, hn.2]
  have hvC4 : C4 5 (18 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (18 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (18 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (18 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (18 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (18 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (18 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (18 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (18 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (18 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 43) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 19).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_5_43, hn.2]
  have hvC4 : C4 5 (19 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (19 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (19 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (19 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (19 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (19 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (19 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (19 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (19 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (19 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 44) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 20).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_5_44, hn.2]
  have hvC4 : C4 5 (20 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (20 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (20 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (20 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (20 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (20 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (20 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (20 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (20 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (20 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 45) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 21).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_5_45, hn.2]
  have hvC4 : C4 5 (21 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (21 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (21 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (21 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (21 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (21 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (21 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (21 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (21 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (21 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 46) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 22).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_5_46, hn.2]
  have hvC4 : C4 5 (22 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (22 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (22 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (22 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (22 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (22 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (22 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (22 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (22 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (22 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_5_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 5 47) z = scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 23).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_5_47, hn.2]
  have hvC4 : C4 5 (23 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (23 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (23 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (23 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (23 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (23 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (23 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (23 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (23 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (23 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 0) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 0).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_29_0, hn.2]
  have hvC4 : C4 5 (0 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (0 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (0 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (0 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (0 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (0 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (0 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (0 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (0 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (0 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 1) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 1).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_29_1, hn.2]
  have hvC4 : C4 5 (1 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (1 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (1 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (1 : Fin 24) = (-32 / 3 : ℝ) := entries_C0_5 _
  have hvGG : row_GG 5 (1 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (1 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (1 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (1 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (1 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (1 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_2 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 2) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 2).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_29_2, hn.2]
  have hvC4 : C4 5 (2 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (2 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (2 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (2 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (2 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (2 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (2 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (2 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (2 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (2 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_3 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 3) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 3).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_29_3, hn.2]
  have hvC4 : C4 5 (3 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (3 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (3 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (3 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (3 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (3 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (3 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (3 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (3 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (3 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_4 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 4) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 4).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_29_4, hn.2]
  have hvC4 : C4 5 (4 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (4 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (4 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (4 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (4 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (4 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (4 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (4 : Fin 24) = 1 := entries_G_5 _
  have hvL : L 5 (4 : Fin 24) = 1 := entries_L_5 _
  have hvdelta : (if (4 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_29_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 5) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 5).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_29_5, hn.2]
  have hvC4 : C4 5 (5 : Fin 24) = 2 := entries_C4_5 _
  have hvC2 : C2 5 (5 : Fin 24) = 8 := entries_C2_5 _
  have hvC1 : C1 5 (5 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (5 : Fin 24) = 16 := entries_C0_5 _
  have hvGG : row_GG 5 (5 : Fin 24) = -1 := entries_GG_5 _
  have hvGL : row_GL 5 (5 : Fin 24) = -1 := entries_GL_5 _
  have hvLL : row_LL 5 (5 : Fin 24) = -1 := entries_LL_5 _
  have hvG : G 5 (5 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (5 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (5 : Fin 24).val = 5 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_6 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 6) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 6).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_29_6, hn.2]
  have hvC4 : C4 5 (6 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (6 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (6 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (6 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (6 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (6 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (6 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (6 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (6 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (6 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_7 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 7) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 7).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_29_7, hn.2]
  have hvC4 : C4 5 (7 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (7 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (7 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (7 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (7 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (7 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (7 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (7 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (7 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (7 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_8 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 8) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 8).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_29_8, hn.2]
  have hvC4 : C4 5 (8 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (8 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (8 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (8 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (8 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (8 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (8 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (8 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (8 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (8 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 9) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 9).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_29_9, hn.2]
  have hvC4 : C4 5 (9 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (9 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (9 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (9 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (9 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (9 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (9 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (9 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (9 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (9 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 10) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 10).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_29_10, hn.2]
  have hvC4 : C4 5 (10 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (10 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (10 : Fin 24) = (32 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (10 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (10 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (10 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (10 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (10 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (10 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (10 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 11) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 11).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_29_11, hn.2]
  have hvC4 : C4 5 (11 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (11 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (11 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (11 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (11 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (11 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (11 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (11 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (11 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (11 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 12) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 12).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_29_12, hn.2]
  have hvC4 : C4 5 (12 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (12 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (12 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (12 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (12 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (12 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (12 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (12 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (12 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (12 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 13) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 13).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_29_13, hn.2]
  have hvC4 : C4 5 (13 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (13 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (13 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (13 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (13 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (13 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (13 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (13 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (13 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (13 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 14) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 14).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_29_14, hn.2]
  have hvC4 : C4 5 (14 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (14 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (14 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (14 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (14 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (14 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (14 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (14 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (14 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (14 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 15) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 15).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_29_15, hn.2]
  have hvC4 : C4 5 (15 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (15 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (15 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (15 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (15 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (15 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (15 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (15 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (15 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (15 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 16) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 16).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_29_16, hn.2]
  have hvC4 : C4 5 (16 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (16 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (16 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (16 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (16 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (16 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (16 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (16 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (16 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (16 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 17) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 17).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_29_17, hn.2]
  have hvC4 : C4 5 (17 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (17 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (17 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (17 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (17 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (17 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (17 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (17 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (17 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (17 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 18) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 18).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_29_18, hn.2]
  have hvC4 : C4 5 (18 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (18 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (18 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (18 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (18 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (18 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (18 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (18 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (18 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (18 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 19) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 19).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_29_19, hn.2]
  have hvC4 : C4 5 (19 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (19 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (19 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (19 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (19 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (19 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (19 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (19 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (19 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (19 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 20) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 20).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_29_20, hn.2]
  have hvC4 : C4 5 (20 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (20 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (20 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (20 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (20 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (20 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (20 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (20 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (20 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (20 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 21) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 21).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_29_21, hn.2]
  have hvC4 : C4 5 (21 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (21 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (21 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (21 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (21 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (21 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (21 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (21 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (21 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (21 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 22) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 22).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_29_22, hn.2]
  have hvC4 : C4 5 (22 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (22 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (22 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (22 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (22 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (22 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (22 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (22 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (22 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (22 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 23) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 23).im) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_29_23, hn.2]
  have hvC4 : C4 5 (23 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (23 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (23 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (23 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (23 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (23 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (23 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (23 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (23 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (23 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 24) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 0).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (0 : Fin 24)
  rw [data_29_24, hn.1]
  have hvC4 : C4 5 (0 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (0 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (0 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (0 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (0 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (0 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (0 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (0 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (0 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (0 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_25 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 25) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 1).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (1 : Fin 24)
  rw [data_29_25, hn.1]
  have hvC4 : C4 5 (1 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (1 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (1 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (1 : Fin 24) = (-32 / 3 : ℝ) := entries_C0_5 _
  have hvGG : row_GG 5 (1 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (1 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (1 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (1 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (1 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (1 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_29_26 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 26) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 2).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (2 : Fin 24)
  rw [data_29_26, hn.1]
  have hvC4 : C4 5 (2 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (2 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (2 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (2 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (2 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (2 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (2 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (2 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (2 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (2 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_27 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 27) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 3).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (3 : Fin 24)
  rw [data_29_27, hn.1]
  have hvC4 : C4 5 (3 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (3 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (3 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (3 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (3 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (3 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (3 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (3 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (3 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (3 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_28 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 28) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 4).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (4 : Fin 24)
  rw [data_29_28, hn.1]
  have hvC4 : C4 5 (4 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (4 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (4 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (4 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (4 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (4 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (4 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (4 : Fin 24) = 1 := entries_G_5 _
  have hvL : L 5 (4 : Fin 24) = 1 := entries_L_5 _
  have hvdelta : (if (4 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 29) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 5).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (5 : Fin 24)
  rw [data_29_29, hn.1]
  have hvC4 : C4 5 (5 : Fin 24) = 2 := entries_C4_5 _
  have hvC2 : C2 5 (5 : Fin 24) = 8 := entries_C2_5 _
  have hvC1 : C1 5 (5 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (5 : Fin 24) = 16 := entries_C0_5 _
  have hvGG : row_GG 5 (5 : Fin 24) = -1 := entries_GG_5 _
  have hvGL : row_GL 5 (5 : Fin 24) = -1 := entries_GL_5 _
  have hvLL : row_LL 5 (5 : Fin 24) = -1 := entries_LL_5 _
  have hvG : G 5 (5 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (5 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (5 : Fin 24).val = 5 then (1 : ℝ) else 0) = 1 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_29_30 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 30) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 6).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (6 : Fin 24)
  rw [data_29_30, hn.1]
  have hvC4 : C4 5 (6 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (6 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (6 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (6 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (6 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (6 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (6 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (6 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (6 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (6 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_31 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 31) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 7).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (7 : Fin 24)
  rw [data_29_31, hn.1]
  have hvC4 : C4 5 (7 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (7 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (7 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (7 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (7 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (7 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (7 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (7 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (7 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (7 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_32 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 32) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 8).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (8 : Fin 24)
  rw [data_29_32, hn.1]
  have hvC4 : C4 5 (8 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (8 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (8 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (8 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (8 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (8 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (8 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (8 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (8 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (8 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_33 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 33) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 9).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (9 : Fin 24)
  rw [data_29_33, hn.1]
  have hvC4 : C4 5 (9 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (9 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (9 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (9 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (9 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (9 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (9 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (9 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (9 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (9 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 34) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 10).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (10 : Fin 24)
  rw [data_29_34, hn.1]
  have hvC4 : C4 5 (10 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (10 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (10 : Fin 24) = (32 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (10 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (10 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (10 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (10 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (10 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (10 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (10 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_29_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 35) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 11).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (11 : Fin 24)
  rw [data_29_35, hn.1]
  have hvC4 : C4 5 (11 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (11 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (11 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (11 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (11 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (11 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (11 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (11 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (11 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (11 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_36 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 36) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 12).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (12 : Fin 24)
  rw [data_29_36, hn.1]
  have hvC4 : C4 5 (12 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (12 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (12 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (12 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (12 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (12 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (12 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (12 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (12 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (12 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_37 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 37) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 13).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (13 : Fin 24)
  rw [data_29_37, hn.1]
  have hvC4 : C4 5 (13 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (13 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (13 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (13 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (13 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (13 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (13 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (13 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (13 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (13 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_38 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 38) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 14).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (14 : Fin 24)
  rw [data_29_38, hn.1]
  have hvC4 : C4 5 (14 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (14 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (14 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (14 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (14 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (14 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (14 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (14 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (14 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (14 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 39) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 15).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (15 : Fin 24)
  rw [data_29_39, hn.1]
  have hvC4 : C4 5 (15 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (15 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (15 : Fin 24) = (-16 / 3 : ℝ) := entries_C1_5 _
  have hvC0 : C0 5 (15 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (15 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (15 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (15 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (15 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (15 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (15 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]
  field_simp [ne_of_gt hd, ne_of_gt hb, ne_of_gt hk, ne_of_gt hz0]
  ring

theorem clear_29_40 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 40) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 16).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (16 : Fin 24)
  rw [data_29_40, hn.1]
  have hvC4 : C4 5 (16 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (16 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (16 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (16 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (16 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (16 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (16 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (16 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (16 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (16 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_41 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 41) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 17).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (17 : Fin 24)
  rw [data_29_41, hn.1]
  have hvC4 : C4 5 (17 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (17 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (17 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (17 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (17 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (17 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (17 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (17 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (17 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (17 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_42 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 42) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 18).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (18 : Fin 24)
  rw [data_29_42, hn.1]
  have hvC4 : C4 5 (18 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (18 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (18 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (18 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (18 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (18 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (18 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (18 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (18 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (18 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 43) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 19).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (19 : Fin 24)
  rw [data_29_43, hn.1]
  have hvC4 : C4 5 (19 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (19 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (19 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (19 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (19 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (19 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (19 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (19 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (19 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (19 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 44) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 20).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (20 : Fin 24)
  rw [data_29_44, hn.1]
  have hvC4 : C4 5 (20 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (20 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (20 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (20 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (20 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (20 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (20 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (20 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (20 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (20 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_45 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 45) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 21).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (21 : Fin 24)
  rw [data_29_45, hn.1]
  have hvC4 : C4 5 (21 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (21 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (21 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (21 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (21 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (21 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (21 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (21 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (21 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (21 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_46 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 46) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 22).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (22 : Fin 24)
  rw [data_29_46, hn.1]
  have hvC4 : C4 5 (22 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (22 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (22 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (22 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (22 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (22 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (22 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (22 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (22 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (22 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem clear_29_47 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    B557.pev (B557.pget B016.Q016 29 47) z = scale z * ((residual (2 * z / (1 + z ^ 2)) 5 23).re) := by
  have hc := chart z hz0 hz1
  dsimp only at hc
  obtain ⟨hd, hb, hk, _, _, hp, hs, hq⟩ := hc
  have hn := residual_parts5 (2 * z / (1 + z ^ 2)) (23 : Fin 24)
  rw [data_29_47, hn.1]
  have hvC4 : C4 5 (23 : Fin 24) = 0 := entries_C4_5 _
  have hvC2 : C2 5 (23 : Fin 24) = 0 := entries_C2_5 _
  have hvC1 : C1 5 (23 : Fin 24) = 0 := entries_C1_5 _
  have hvC0 : C0 5 (23 : Fin 24) = 0 := entries_C0_5 _
  have hvGG : row_GG 5 (23 : Fin 24) = 0 := entries_GG_5 _
  have hvGL : row_GL 5 (23 : Fin 24) = 0 := entries_GL_5 _
  have hvLL : row_LL 5 (23 : Fin 24) = 0 := entries_LL_5 _
  have hvG : G 5 (23 : Fin 24) = 0 := entries_G_5 _
  have hvL : L 5 (23 : Fin 24) = 0 := entries_L_5 _
  have hvdelta : (if (23 : Fin 24).val = 5 then (1 : ℝ) else 0) = 0 := rfl
  norm_num [B557.pev, scale, hvC4, hvC2, hvC1, hvC0, hvGG, hvGL, hvLL, hvG, hvL, hvdelta, a, hp, hs, hq]

theorem quadrant_5_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 5 (j.val + 0)) z =
      scale z * ((residual (2 * z / (1 + z ^ 2)) 5 j).re) := by
  fin_cases j
  · exact clear_5_0 z hz0 hz1
  · exact clear_5_1 z hz0 hz1
  · exact clear_5_2 z hz0 hz1
  · exact clear_5_3 z hz0 hz1
  · exact clear_5_4 z hz0 hz1
  · exact clear_5_5 z hz0 hz1
  · exact clear_5_6 z hz0 hz1
  · exact clear_5_7 z hz0 hz1
  · exact clear_5_8 z hz0 hz1
  · exact clear_5_9 z hz0 hz1
  · exact clear_5_10 z hz0 hz1
  · exact clear_5_11 z hz0 hz1
  · exact clear_5_12 z hz0 hz1
  · exact clear_5_13 z hz0 hz1
  · exact clear_5_14 z hz0 hz1
  · exact clear_5_15 z hz0 hz1
  · exact clear_5_16 z hz0 hz1
  · exact clear_5_17 z hz0 hz1
  · exact clear_5_18 z hz0 hz1
  · exact clear_5_19 z hz0 hz1
  · exact clear_5_20 z hz0 hz1
  · exact clear_5_21 z hz0 hz1
  · exact clear_5_22 z hz0 hz1
  · exact clear_5_23 z hz0 hz1

theorem quadrant_5_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 5 (j.val + 24)) z =
      scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 j).im) := by
  fin_cases j
  · exact clear_5_24 z hz0 hz1
  · exact clear_5_25 z hz0 hz1
  · exact clear_5_26 z hz0 hz1
  · exact clear_5_27 z hz0 hz1
  · exact clear_5_28 z hz0 hz1
  · exact clear_5_29 z hz0 hz1
  · exact clear_5_30 z hz0 hz1
  · exact clear_5_31 z hz0 hz1
  · exact clear_5_32 z hz0 hz1
  · exact clear_5_33 z hz0 hz1
  · exact clear_5_34 z hz0 hz1
  · exact clear_5_35 z hz0 hz1
  · exact clear_5_36 z hz0 hz1
  · exact clear_5_37 z hz0 hz1
  · exact clear_5_38 z hz0 hz1
  · exact clear_5_39 z hz0 hz1
  · exact clear_5_40 z hz0 hz1
  · exact clear_5_41 z hz0 hz1
  · exact clear_5_42 z hz0 hz1
  · exact clear_5_43 z hz0 hz1
  · exact clear_5_44 z hz0 hz1
  · exact clear_5_45 z hz0 hz1
  · exact clear_5_46 z hz0 hz1
  · exact clear_5_47 z hz0 hz1

theorem quadrant_29_0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 29 (j.val + 0)) z =
      scale z * ((residual (2 * z / (1 + z ^ 2)) 5 j).im) := by
  fin_cases j
  · exact clear_29_0 z hz0 hz1
  · exact clear_29_1 z hz0 hz1
  · exact clear_29_2 z hz0 hz1
  · exact clear_29_3 z hz0 hz1
  · exact clear_29_4 z hz0 hz1
  · exact clear_29_5 z hz0 hz1
  · exact clear_29_6 z hz0 hz1
  · exact clear_29_7 z hz0 hz1
  · exact clear_29_8 z hz0 hz1
  · exact clear_29_9 z hz0 hz1
  · exact clear_29_10 z hz0 hz1
  · exact clear_29_11 z hz0 hz1
  · exact clear_29_12 z hz0 hz1
  · exact clear_29_13 z hz0 hz1
  · exact clear_29_14 z hz0 hz1
  · exact clear_29_15 z hz0 hz1
  · exact clear_29_16 z hz0 hz1
  · exact clear_29_17 z hz0 hz1
  · exact clear_29_18 z hz0 hz1
  · exact clear_29_19 z hz0 hz1
  · exact clear_29_20 z hz0 hz1
  · exact clear_29_21 z hz0 hz1
  · exact clear_29_22 z hz0 hz1
  · exact clear_29_23 z hz0 hz1

theorem quadrant_29_24 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (j : Fin 24) : B557.pev (B557.pget B016.Q016 29 (j.val + 24)) z =
      scale z * ((residual (2 * z / (1 + z ^ 2)) 5 j).re) := by
  fin_cases j
  · exact clear_29_24 z hz0 hz1
  · exact clear_29_25 z hz0 hz1
  · exact clear_29_26 z hz0 hz1
  · exact clear_29_27 z hz0 hz1
  · exact clear_29_28 z hz0 hz1
  · exact clear_29_29 z hz0 hz1
  · exact clear_29_30 z hz0 hz1
  · exact clear_29_31 z hz0 hz1
  · exact clear_29_32 z hz0 hz1
  · exact clear_29_33 z hz0 hz1
  · exact clear_29_34 z hz0 hz1
  · exact clear_29_35 z hz0 hz1
  · exact clear_29_36 z hz0 hz1
  · exact clear_29_37 z hz0 hz1
  · exact clear_29_38 z hz0 hz1
  · exact clear_29_39 z hz0 hz1
  · exact clear_29_40 z hz0 hz1
  · exact clear_29_41 z hz0 hz1
  · exact clear_29_42 z hz0 hz1
  · exact clear_29_43 z hz0 hz1
  · exact clear_29_44 z hz0 hz1
  · exact clear_29_45 z hz0 hz1
  · exact clear_29_46 z hz0 hz1
  · exact clear_29_47 z hz0 hz1

theorem literal_tail016_row_05
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 5 ∨ i.val = 29) :
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let F4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let J4 : Matrix (Fin 24) (Fin 24) ℂ :=
      ((4 : ℂ) * Complex.I) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift G;
    let R4 : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) •
        (F4.conjTranspose * F4 -
          (1 / 16 : ℂ) • (J4.conjTranspose * J4)) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) •
        (1 : Matrix (Fin 24) (Fin 24) ℂ);
    let Ar : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases
          (fun b => (R4 a b).re) (fun b => -(R4 a b).im) c)
        (fun a => Fin.addCases
          (fun b => (R4 a b).im) (fun b => (R4 a b).re) c) r;
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      (64 * z ^ 2 * (1 - z ^ 2) ^ 2 *
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j := by
  intro h F4 J4 R4 Ar
  have hF : F4 = mode (a h) := rfl
  have hJ : J4 = mode 0 := by simp only [J4, mode, zero_smul, add_zero]
  have hR : R4 = residual h := by simp only [R4, residual, hF, hJ]
  rcases hi with hi | hi
  · have hie : i = (5 : Fin 24).castAdd 24 := Fin.ext hi
    subst i
    induction j using Fin.addCases with
    | left j =>
      simp only [Ar, Fin.addCases_left, hR]
      change B557.pev (B557.pget B016.Q016 5 j.val) z =
        scale z * (residual (2 * z / (1 + z ^ 2)) 5 j).re
      simpa only [Nat.add_zero] using quadrant_5_0 z hz0 hz1 j
    | right j =>
      simp only [Ar, Fin.addCases_left, Fin.addCases_right, hR]
      change B557.pev (B557.pget B016.Q016 5 (24 + j.val)) z =
        scale z * (-(residual (2 * z / (1 + z ^ 2)) 5 j).im)
      simpa only [Nat.add_comm] using quadrant_5_24 z hz0 hz1 j
  · have hie : i = (5 : Fin 24).natAdd 24 := Fin.ext hi
    subst i
    induction j using Fin.addCases with
    | left j =>
      simp only [Ar, Fin.addCases_left, Fin.addCases_right, hR]
      change B557.pev (B557.pget B016.Q016 29 j.val) z =
        scale z * (residual (2 * z / (1 + z ^ 2)) 5 j).im
      simpa only [Nat.add_zero] using quadrant_29_0 z hz0 hz1 j
    | right j =>
      simp only [Ar, Fin.addCases_right, hR]
      change B557.pev (B557.pget B016.Q016 29 (24 + j.val)) z =
        scale z * (residual (2 * z / (1 + z ^ 2)) 5 j).re
      simpa only [Nat.add_comm] using quadrant_29_24 z hz0 hz1 j


end CPhysTail016Rows04_05Clearing240
