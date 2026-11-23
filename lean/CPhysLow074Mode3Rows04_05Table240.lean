import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import CPhysLow074Mode3Rows04_05Algebra240
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows04_05Clearing240

noncomputable def idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]

noncomputable def tab : Fin 8 → B557.Raw3 := ![B074.Q_n3g0, B074.Q_n3g1, B074.Q_n3g2, B074.Q_n3g3, B074.Q_n3g4, B074.Q_n3g5, B074.Q_n3g6, B074.Q_n3g7]

noncomputable def Q (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun i j =>
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    B557.pev (B557.pget (tab g) ((idx g).idxOf i.val) ((idx g).idxOf j.val)) z else 0



theorem coeff_4_2 : B557.pget B074.Q_n3g2 1 0 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by decide

theorem coeff_4_4 : B557.pget B074.Q_n3g2 1 1 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by decide

theorem coeff_4_11 : B557.pget B074.Q_n3g2 1 2 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by decide

theorem coeff_4_12 : B557.pget B074.Q_n3g2 1 3 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by decide

theorem coeff_4_19 : B557.pget B074.Q_n3g2 1 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_4_25 : B557.pget B074.Q_n3g2 1 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_4_29 : B557.pget B074.Q_n3g2 1 6 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide

theorem coeff_4_34 : B557.pget B074.Q_n3g2 1 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_4_39 : B557.pget B074.Q_n3g2 1 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_4_44 : B557.pget B074.Q_n3g2 1 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_5_1 : B557.pget B074.Q_n3g1 1 0 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by decide

theorem coeff_5_5 : B557.pget B074.Q_n3g1 1 1 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by decide

theorem coeff_5_10 : B557.pget B074.Q_n3g1 1 2 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by decide

theorem coeff_5_15 : B557.pget B074.Q_n3g1 1 3 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by decide

theorem coeff_5_20 : B557.pget B074.Q_n3g1 1 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_5_26 : B557.pget B074.Q_n3g1 1 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_5_28 : B557.pget B074.Q_n3g1 1 6 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide

theorem coeff_5_35 : B557.pget B074.Q_n3g1 1 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_5_36 : B557.pget B074.Q_n3g1 1 8 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_5_43 : B557.pget B074.Q_n3g1 1 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_28_1 : B557.pget B074.Q_n3g1 6 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_28_5 : B557.pget B074.Q_n3g1 6 1 = [0, 0, -576, 0, -384, 0, 2624, 0, -3328, 0, 2624, 0, -384, 0, -576, 0, 0] := by decide

theorem coeff_28_10 : B557.pget B074.Q_n3g1 6 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_28_15 : B557.pget B074.Q_n3g1 6 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_28_20 : B557.pget B074.Q_n3g1 6 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_28_26 : B557.pget B074.Q_n3g1 6 5 = [0, 0, 0, 0, 6144, 0, 0, 0, -12288, 0, 0, 0, 6144, 0, 0, 0, 0] := by decide

theorem coeff_28_28 : B557.pget B074.Q_n3g1 6 6 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by decide

theorem coeff_28_35 : B557.pget B074.Q_n3g1 6 7 = [0, 0, 0, -3072, 0, 3072, 0, 6144, 0, -6144, 0, -3072, 0, 3072, 0, 0, 0] := by decide

theorem coeff_28_36 : B557.pget B074.Q_n3g1 6 8 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by decide

theorem coeff_28_43 : B557.pget B074.Q_n3g1 6 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_29_2 : B557.pget B074.Q_n3g2 6 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_29_4 : B557.pget B074.Q_n3g2 6 1 = [0, 0, 576, 0, 384, 0, -2624, 0, 3328, 0, -2624, 0, 384, 0, 576, 0, 0] := by decide

theorem coeff_29_11 : B557.pget B074.Q_n3g2 6 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_29_12 : B557.pget B074.Q_n3g2 6 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_29_19 : B557.pget B074.Q_n3g2 6 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem coeff_29_25 : B557.pget B074.Q_n3g2 6 5 = [0, 0, 0, 0, -6144, 0, 0, 0, 12288, 0, 0, 0, -6144, 0, 0, 0, 0] := by decide

theorem coeff_29_29 : B557.pget B074.Q_n3g2 6 6 = [81, 0, 3228, 0, 14980, 0, 868, 0, -38314, 0, 868, 0, 14980, 0, 3228, 0, 81] := by decide

theorem coeff_29_34 : B557.pget B074.Q_n3g2 6 7 = [0, 0, 0, 3072, 0, -3072, 0, -6144, 0, 6144, 0, 3072, 0, -3072, 0, 0, 0] := by decide

theorem coeff_29_39 : B557.pget B074.Q_n3g2 6 8 = [0, 0, 0, -1536, 0, 1536, 0, 3072, 0, -3072, 0, -1536, 0, 1536, 0, 0, 0] := by decide

theorem coeff_29_44 : B557.pget B074.Q_n3g2 6 9 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide

theorem idx_at_0 : idx 0 = [0, 9, 14, 16, 27, 37, 41, 42] := rfl

theorem tab_at_0 : tab 0 = B074.Q_n3g0 := rfl

theorem idx_at_1 : idx 1 = [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := rfl

theorem tab_at_1 : tab 1 = B074.Q_n3g1 := rfl

theorem idx_at_2 : idx 2 = [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := rfl

theorem tab_at_2 : tab 2 = B074.Q_n3g2 := rfl

theorem idx_at_3 : idx 3 = [3, 13, 17, 18, 24, 33, 38, 40] := rfl

theorem tab_at_3 : tab 3 = B074.Q_n3g3 := rfl

theorem idx_at_4 : idx 4 = [6, 45] := rfl

theorem tab_at_4 : tab 4 = B074.Q_n3g4 := rfl

theorem idx_at_5 : idx 5 = [7, 23, 32, 46] := rfl

theorem tab_at_5 : tab 5 = B074.Q_n3g5 := rfl

theorem idx_at_6 : idx 6 = [8, 22, 31, 47] := rfl

theorem tab_at_6 : tab 6 = B074.Q_n3g6 := rfl

theorem idx_at_7 : idx 7 = [21, 30] := rfl

theorem tab_at_7 : tab 7 = B074.Q_n3g7 := rfl

theorem group_4 (g : Fin 8) : 4 ∈ idx g ↔ g = 2 := by
  fin_cases g <;> decide
theorem Q_group_4 (z : ℝ) (j : Fin 48) : Q z 4 j =
    if j.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then
      B557.pev (B557.pget B074.Q_n3g2 1 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf j.val)) z else 0 := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · rw [idx_at_2, tab_at_2]
    have hm : 4 ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
    have hr : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf 4 = 1 := by decide
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, hm, true_and, hr]
  · intro g hg hne
    have hn : ¬ ((4 : Fin 48).val ∈ idx g ∧ j.val ∈ idx g) := by
      intro hm
      exact hne ((group_4 g).mp hm.1)
    rw [if_neg hn]
  · simp

theorem Q_entry_4_0 (z : ℝ) : Q z 4 0 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_1 (z : ℝ) : Q z 4 1 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_2 (z : ℝ) : Q z 4 2 = c0Poly z := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 0) z = _
  rw [coeff_4_2]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_3 (z : ℝ) : Q z 4 3 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_4 (z : ℝ) : Q z 4 4 = diagPoly z := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 1) z = _
  rw [coeff_4_4]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_5 (z : ℝ) : Q z 4 5 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_6 (z : ℝ) : Q z 4 6 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_7 (z : ℝ) : Q z 4 7 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_8 (z : ℝ) : Q z 4 8 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_9 (z : ℝ) : Q z 4 9 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_10 (z : ℝ) : Q z 4 10 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_11 (z : ℝ) : Q z 4 11 = -c1Poly z := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 2) z = _
  rw [coeff_4_11]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_12 (z : ℝ) : Q z 4 12 = -(c1Poly z / 2) := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 3) z = _
  rw [coeff_4_12]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_13 (z : ℝ) : Q z 4 13 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_14 (z : ℝ) : Q z 4 14 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_15 (z : ℝ) : Q z 4 15 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_16 (z : ℝ) : Q z 4 16 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_17 (z : ℝ) : Q z 4 17 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_18 (z : ℝ) : Q z 4 18 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_19 (z : ℝ) : Q z 4 19 = 0 := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 4) z = _
  rw [coeff_4_19]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_20 (z : ℝ) : Q z 4 20 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_21 (z : ℝ) : Q z 4 21 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_22 (z : ℝ) : Q z 4 22 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_23 (z : ℝ) : Q z 4 23 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_24 (z : ℝ) : Q z 4 24 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_25 (z : ℝ) : Q z 4 25 = 0 := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 5) z = _
  rw [coeff_4_25]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_26 (z : ℝ) : Q z 4 26 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_27 (z : ℝ) : Q z 4 27 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_28 (z : ℝ) : Q z 4 28 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_29 (z : ℝ) : Q z 4 29 = -imagPoly z := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 6) z = _
  rw [coeff_4_29]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_30 (z : ℝ) : Q z 4 30 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_31 (z : ℝ) : Q z 4 31 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_32 (z : ℝ) : Q z 4 32 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_33 (z : ℝ) : Q z 4 33 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_34 (z : ℝ) : Q z 4 34 = 0 := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 7) z = _
  rw [coeff_4_34]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_35 (z : ℝ) : Q z 4 35 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_36 (z : ℝ) : Q z 4 36 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_37 (z : ℝ) : Q z 4 37 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_38 (z : ℝ) : Q z 4 38 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_39 (z : ℝ) : Q z 4 39 = 0 := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 8) z = _
  rw [coeff_4_39]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_40 (z : ℝ) : Q z 4 40 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_41 (z : ℝ) : Q z 4 41 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_42 (z : ℝ) : Q z 4 42 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_43 (z : ℝ) : Q z 4 43 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_44 (z : ℝ) : Q z 4 44 = 0 := by
  rw [Q_group_4]

  change B557.pev (B557.pget B074.Q_n3g2 1 9) z = _
  rw [coeff_4_44]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_4_45 (z : ℝ) : Q z 4 45 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_46 (z : ℝ) : Q z 4 46 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_entry_4_47 (z : ℝ) : Q z 4 47 = 0 := by
  rw [Q_group_4]

  rfl

theorem Q_row_4 (z : ℝ) (j : Fin 48) : Q z 4 j = if j = 2 then c0Poly z else (if j = 4 then diagPoly z else (if j = 11 then -c1Poly z else (if j = 12 then -(c1Poly z / 2) else (if j = 29 then -imagPoly z else (0))))) := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_0 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_1 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_2 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_3 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_4 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_5 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_6 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_7 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_8 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_9 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_10 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_11 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_12 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_13 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_14 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_15 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_16 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_17 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_18 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_19 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_20 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_21 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_22 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_23 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_24 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_25 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_26 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_27 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_28 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_29 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_30 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_31 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_32 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_33 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_34 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_35 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_36 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_37 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_38 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_39 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_40 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_41 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_42 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_43 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_44 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_45 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_46 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_4_47 z

theorem group_5 (g : Fin 8) : 5 ∈ idx g ↔ g = 1 := by
  fin_cases g <;> decide
theorem Q_group_5 (z : ℝ) (j : Fin 48) : Q z 5 j =
    if j.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then
      B557.pev (B557.pget B074.Q_n3g1 1 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf j.val)) z else 0 := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · rw [idx_at_1, tab_at_1]
    have hm : 5 ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
    have hr : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf 5 = 1 := by decide
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, hm, true_and, hr]
  · intro g hg hne
    have hn : ¬ ((5 : Fin 48).val ∈ idx g ∧ j.val ∈ idx g) := by
      intro hm
      exact hne ((group_5 g).mp hm.1)
    rw [if_neg hn]
  · simp

theorem Q_entry_5_0 (z : ℝ) : Q z 5 0 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_1 (z : ℝ) : Q z 5 1 = -c0Poly z := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 0) z = _
  rw [coeff_5_1]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_2 (z : ℝ) : Q z 5 2 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_3 (z : ℝ) : Q z 5 3 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_4 (z : ℝ) : Q z 5 4 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_5 (z : ℝ) : Q z 5 5 = diagPoly z := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 1) z = _
  rw [coeff_5_5]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_6 (z : ℝ) : Q z 5 6 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_7 (z : ℝ) : Q z 5 7 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_8 (z : ℝ) : Q z 5 8 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_9 (z : ℝ) : Q z 5 9 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_10 (z : ℝ) : Q z 5 10 = c1Poly z := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 2) z = _
  rw [coeff_5_10]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_11 (z : ℝ) : Q z 5 11 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_12 (z : ℝ) : Q z 5 12 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_13 (z : ℝ) : Q z 5 13 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_14 (z : ℝ) : Q z 5 14 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_15 (z : ℝ) : Q z 5 15 = -(c1Poly z / 2) := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 3) z = _
  rw [coeff_5_15]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_16 (z : ℝ) : Q z 5 16 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_17 (z : ℝ) : Q z 5 17 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_18 (z : ℝ) : Q z 5 18 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_19 (z : ℝ) : Q z 5 19 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_20 (z : ℝ) : Q z 5 20 = 0 := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 4) z = _
  rw [coeff_5_20]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_21 (z : ℝ) : Q z 5 21 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_22 (z : ℝ) : Q z 5 22 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_23 (z : ℝ) : Q z 5 23 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_24 (z : ℝ) : Q z 5 24 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_25 (z : ℝ) : Q z 5 25 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_26 (z : ℝ) : Q z 5 26 = 0 := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 5) z = _
  rw [coeff_5_26]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_27 (z : ℝ) : Q z 5 27 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_28 (z : ℝ) : Q z 5 28 = imagPoly z := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 6) z = _
  rw [coeff_5_28]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_29 (z : ℝ) : Q z 5 29 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_30 (z : ℝ) : Q z 5 30 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_31 (z : ℝ) : Q z 5 31 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_32 (z : ℝ) : Q z 5 32 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_33 (z : ℝ) : Q z 5 33 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_34 (z : ℝ) : Q z 5 34 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_35 (z : ℝ) : Q z 5 35 = 0 := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 7) z = _
  rw [coeff_5_35]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_36 (z : ℝ) : Q z 5 36 = 0 := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 8) z = _
  rw [coeff_5_36]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_37 (z : ℝ) : Q z 5 37 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_38 (z : ℝ) : Q z 5 38 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_39 (z : ℝ) : Q z 5 39 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_40 (z : ℝ) : Q z 5 40 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_41 (z : ℝ) : Q z 5 41 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_42 (z : ℝ) : Q z 5 42 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_43 (z : ℝ) : Q z 5 43 = 0 := by
  rw [Q_group_5]

  change B557.pev (B557.pget B074.Q_n3g1 1 9) z = _
  rw [coeff_5_43]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_5_44 (z : ℝ) : Q z 5 44 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_45 (z : ℝ) : Q z 5 45 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_46 (z : ℝ) : Q z 5 46 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_entry_5_47 (z : ℝ) : Q z 5 47 = 0 := by
  rw [Q_group_5]

  rfl

theorem Q_row_5 (z : ℝ) (j : Fin 48) : Q z 5 j = if j = 1 then -c0Poly z else (if j = 5 then diagPoly z else (if j = 10 then c1Poly z else (if j = 15 then -(c1Poly z / 2) else (if j = 28 then imagPoly z else (0))))) := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_0 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_1 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_2 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_3 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_4 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_5 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_6 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_7 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_8 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_9 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_10 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_11 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_12 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_13 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_14 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_15 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_16 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_17 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_18 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_19 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_20 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_21 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_22 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_23 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_24 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_25 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_26 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_27 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_28 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_29 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_30 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_31 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_32 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_33 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_34 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_35 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_36 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_37 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_38 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_39 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_40 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_41 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_42 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_43 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_44 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_45 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_46 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_5_47 z

theorem group_28 (g : Fin 8) : 28 ∈ idx g ↔ g = 1 := by
  fin_cases g <;> decide
theorem Q_group_28 (z : ℝ) (j : Fin 48) : Q z 28 j =
    if j.val ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] then
      B557.pev (B557.pget B074.Q_n3g1 6 ([1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf j.val)) z else 0 := by
  unfold Q
  rw [Finset.sum_eq_single (1 : Fin 8)]
  · rw [idx_at_1, tab_at_1]
    have hm : 28 ∈ [1, 5, 10, 15, 20, 26, 28, 35, 36, 43] := by decide
    have hr : [1, 5, 10, 15, 20, 26, 28, 35, 36, 43].idxOf 28 = 6 := by decide
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, hm, true_and, hr]
  · intro g hg hne
    have hn : ¬ ((28 : Fin 48).val ∈ idx g ∧ j.val ∈ idx g) := by
      intro hm
      exact hne ((group_28 g).mp hm.1)
    rw [if_neg hn]
  · simp

theorem Q_entry_28_0 (z : ℝ) : Q z 28 0 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_1 (z : ℝ) : Q z 28 1 = 0 := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 0) z = _
  rw [coeff_28_1]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_2 (z : ℝ) : Q z 28 2 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_3 (z : ℝ) : Q z 28 3 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_4 (z : ℝ) : Q z 28 4 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_5 (z : ℝ) : Q z 28 5 = imagPoly z := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 1) z = _
  rw [coeff_28_5]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_6 (z : ℝ) : Q z 28 6 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_7 (z : ℝ) : Q z 28 7 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_8 (z : ℝ) : Q z 28 8 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_9 (z : ℝ) : Q z 28 9 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_10 (z : ℝ) : Q z 28 10 = 0 := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 2) z = _
  rw [coeff_28_10]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_11 (z : ℝ) : Q z 28 11 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_12 (z : ℝ) : Q z 28 12 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_13 (z : ℝ) : Q z 28 13 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_14 (z : ℝ) : Q z 28 14 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_15 (z : ℝ) : Q z 28 15 = 0 := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 3) z = _
  rw [coeff_28_15]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_16 (z : ℝ) : Q z 28 16 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_17 (z : ℝ) : Q z 28 17 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_18 (z : ℝ) : Q z 28 18 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_19 (z : ℝ) : Q z 28 19 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_20 (z : ℝ) : Q z 28 20 = 0 := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 4) z = _
  rw [coeff_28_20]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_21 (z : ℝ) : Q z 28 21 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_22 (z : ℝ) : Q z 28 22 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_23 (z : ℝ) : Q z 28 23 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_24 (z : ℝ) : Q z 28 24 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_25 (z : ℝ) : Q z 28 25 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_26 (z : ℝ) : Q z 28 26 = c0Poly z := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 5) z = _
  rw [coeff_28_26]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_27 (z : ℝ) : Q z 28 27 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_28 (z : ℝ) : Q z 28 28 = diagPoly z := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 6) z = _
  rw [coeff_28_28]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_29 (z : ℝ) : Q z 28 29 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_30 (z : ℝ) : Q z 28 30 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_31 (z : ℝ) : Q z 28 31 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_32 (z : ℝ) : Q z 28 32 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_33 (z : ℝ) : Q z 28 33 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_34 (z : ℝ) : Q z 28 34 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_35 (z : ℝ) : Q z 28 35 = -c1Poly z := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 7) z = _
  rw [coeff_28_35]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_36 (z : ℝ) : Q z 28 36 = -(c1Poly z / 2) := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 8) z = _
  rw [coeff_28_36]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_37 (z : ℝ) : Q z 28 37 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_38 (z : ℝ) : Q z 28 38 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_39 (z : ℝ) : Q z 28 39 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_40 (z : ℝ) : Q z 28 40 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_41 (z : ℝ) : Q z 28 41 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_42 (z : ℝ) : Q z 28 42 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_43 (z : ℝ) : Q z 28 43 = 0 := by
  rw [Q_group_28]

  change B557.pev (B557.pget B074.Q_n3g1 6 9) z = _
  rw [coeff_28_43]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_28_44 (z : ℝ) : Q z 28 44 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_45 (z : ℝ) : Q z 28 45 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_46 (z : ℝ) : Q z 28 46 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_entry_28_47 (z : ℝ) : Q z 28 47 = 0 := by
  rw [Q_group_28]

  rfl

theorem Q_row_28 (z : ℝ) (j : Fin 48) : Q z 28 j = if j = 26 then c0Poly z else (if j = 28 then diagPoly z else (if j = 35 then -c1Poly z else (if j = 36 then -(c1Poly z / 2) else (if j = 5 then imagPoly z else (0))))) := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_0 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_1 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_2 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_3 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_4 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_5 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_6 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_7 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_8 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_9 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_10 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_11 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_12 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_13 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_14 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_15 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_16 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_17 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_18 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_19 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_20 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_21 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_22 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_23 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_24 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_25 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_26 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_27 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_28 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_29 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_30 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_31 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_32 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_33 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_34 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_35 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_36 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_37 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_38 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_39 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_40 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_41 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_42 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_43 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_44 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_45 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_46 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_28_47 z

theorem group_29 (g : Fin 8) : 29 ∈ idx g ↔ g = 2 := by
  fin_cases g <;> decide
theorem Q_group_29 (z : ℝ) (j : Fin 48) : Q z 29 j =
    if j.val ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] then
      B557.pev (B557.pget B074.Q_n3g2 6 ([2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf j.val)) z else 0 := by
  unfold Q
  rw [Finset.sum_eq_single (2 : Fin 8)]
  · rw [idx_at_2, tab_at_2]
    have hm : 29 ∈ [2, 4, 11, 12, 19, 25, 29, 34, 39, 44] := by decide
    have hr : [2, 4, 11, 12, 19, 25, 29, 34, 39, 44].idxOf 29 = 6 := by decide
    simp only [Fin.coe_ofNat_eq_mod, Nat.reduceMod, hm, true_and, hr]
  · intro g hg hne
    have hn : ¬ ((29 : Fin 48).val ∈ idx g ∧ j.val ∈ idx g) := by
      intro hm
      exact hne ((group_29 g).mp hm.1)
    rw [if_neg hn]
  · simp

theorem Q_entry_29_0 (z : ℝ) : Q z 29 0 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_1 (z : ℝ) : Q z 29 1 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_2 (z : ℝ) : Q z 29 2 = 0 := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 0) z = _
  rw [coeff_29_2]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_3 (z : ℝ) : Q z 29 3 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_4 (z : ℝ) : Q z 29 4 = -imagPoly z := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 1) z = _
  rw [coeff_29_4]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_5 (z : ℝ) : Q z 29 5 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_6 (z : ℝ) : Q z 29 6 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_7 (z : ℝ) : Q z 29 7 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_8 (z : ℝ) : Q z 29 8 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_9 (z : ℝ) : Q z 29 9 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_10 (z : ℝ) : Q z 29 10 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_11 (z : ℝ) : Q z 29 11 = 0 := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 2) z = _
  rw [coeff_29_11]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_12 (z : ℝ) : Q z 29 12 = 0 := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 3) z = _
  rw [coeff_29_12]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_13 (z : ℝ) : Q z 29 13 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_14 (z : ℝ) : Q z 29 14 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_15 (z : ℝ) : Q z 29 15 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_16 (z : ℝ) : Q z 29 16 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_17 (z : ℝ) : Q z 29 17 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_18 (z : ℝ) : Q z 29 18 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_19 (z : ℝ) : Q z 29 19 = 0 := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 4) z = _
  rw [coeff_29_19]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_20 (z : ℝ) : Q z 29 20 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_21 (z : ℝ) : Q z 29 21 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_22 (z : ℝ) : Q z 29 22 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_23 (z : ℝ) : Q z 29 23 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_24 (z : ℝ) : Q z 29 24 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_25 (z : ℝ) : Q z 29 25 = -c0Poly z := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 5) z = _
  rw [coeff_29_25]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_26 (z : ℝ) : Q z 29 26 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_27 (z : ℝ) : Q z 29 27 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_28 (z : ℝ) : Q z 29 28 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_29 (z : ℝ) : Q z 29 29 = diagPoly z := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 6) z = _
  rw [coeff_29_29]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_30 (z : ℝ) : Q z 29 30 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_31 (z : ℝ) : Q z 29 31 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_32 (z : ℝ) : Q z 29 32 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_33 (z : ℝ) : Q z 29 33 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_34 (z : ℝ) : Q z 29 34 = c1Poly z := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 7) z = _
  rw [coeff_29_34]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_35 (z : ℝ) : Q z 29 35 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_36 (z : ℝ) : Q z 29 36 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_37 (z : ℝ) : Q z 29 37 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_38 (z : ℝ) : Q z 29 38 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_39 (z : ℝ) : Q z 29 39 = -(c1Poly z / 2) := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 8) z = _
  rw [coeff_29_39]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_40 (z : ℝ) : Q z 29 40 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_41 (z : ℝ) : Q z 29 41 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_42 (z : ℝ) : Q z 29 42 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_43 (z : ℝ) : Q z 29 43 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_44 (z : ℝ) : Q z 29 44 = 0 := by
  rw [Q_group_29]

  change B557.pev (B557.pget B074.Q_n3g2 6 9) z = _
  rw [coeff_29_44]

  norm_num [B557.pev_cons, B557.pev_nil, diagPoly, c0Poly, c1Poly, imagPoly, d, b, k] <;> ring

theorem Q_entry_29_45 (z : ℝ) : Q z 29 45 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_46 (z : ℝ) : Q z 29 46 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_entry_29_47 (z : ℝ) : Q z 29 47 = 0 := by
  rw [Q_group_29]

  rfl

theorem Q_row_29 (z : ℝ) (j : Fin 48) : Q z 29 j = if j = 25 then -c0Poly z else (if j = 29 then diagPoly z else (if j = 34 then c1Poly z else (if j = 39 then -(c1Poly z / 2) else (if j = 4 then -imagPoly z else (0))))) := by
  fin_cases j

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_0 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_1 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_2 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_3 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_4 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_5 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_6 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_7 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_8 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_9 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_10 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_11 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_12 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_13 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_14 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_15 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_16 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_17 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_18 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_19 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_20 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_21 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_22 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_23 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_24 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_25 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_26 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_27 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_28 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_29 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_30 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_31 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_32 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_33 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_34 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_35 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_36 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_37 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_38 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_39 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_40 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_41 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_42 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_43 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_44 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_45 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_46 z

  · simpa only [Fin.ext_iff, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Nat.reduceEqDiff, if_true, if_false] using Q_entry_29_47 z

end CPhysLow074Mode3Rows04_05Clearing240
