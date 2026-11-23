import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows09_10Clearing240
open CPhysOutputHermitianSymmetries134 (lift)

/-- Local spellings of the literal tangential factors (definitionally the NWF/ZPN209 ones). -/
noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem sum24 {α : Type*} [AddCommMonoid α] (f : Fin 24 → α) : (∑ i, f i) = f 0+ f 1+ f 2+ f 3+ f 4+ f 5+ f 6+ f 7+ f 8+ f 9+ f 10+ f 11+ f 12+ f 13+ f 14+ f 15+ f 16+ f 17+ f 18+ f 19+ f 20+ f 21+ f 22+ f 23 := by
  simp [add_assoc, Fin.sum_univ_succ]

theorem x_row9 (j : Fin 24) : X 9 j = (if j = 0 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_mul_row9 (B : Mat24) (j : Fin 24) :
    (X * B) 9 j = B 0 j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0]
  · simp [x_row9]
  · intro b _ hb
    simp [x_row9, hb]
  · simp

theorem y_row9 (j : Fin 24) : Y 9 j = (if j = 3 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row9 (B : Mat24) (j : Fin 24) :
    (Y * B) 9 j = B 3 j := by
  simp [Matrix.mul_apply, y_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_row0 (j : Fin 24) : Y 0 j = (if j = 18 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_mul_row0 (B : Mat24) (j : Fin 24) :
    (Y * B) 0 j = -B 18 j := by
  simp [Matrix.mul_apply, y_row0, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row9 (j : Fin 24) : Tx 9 j = (if j = 14 then (1 : ℝ) else 0) + (if j = 16 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row9 (B : Mat24) (j : Fin 24) :
    (Tx * B) 9 j = B 14 j + -B 16 j := by
  simp [Matrix.mul_apply, tx_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row3 (j : Fin 24) : Tx 3 j = (if j = 8 then (1 : ℝ) else 0) + (if j = 22 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row3 (B : Mat24) (j : Fin 24) :
    (Tx * B) 3 j = B 8 j + -B 22 j := by
  simp [Matrix.mul_apply, tx_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row0 (j : Fin 24) : Tx 0 j = (if j = 7 then (1 : ℝ) else 0) + (if j = 23 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row0 (B : Mat24) (j : Fin 24) :
    (Tx * B) 0 j = B 7 j + B 23 j := by
  simp [Matrix.mul_apply, tx_row0, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row14 (j : Fin 24) : Tx 14 j = (if j = 9 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row14 (B : Mat24) (j : Fin 24) :
    (Tx * B) 14 j = B 9 j := by
  simp [Matrix.mul_apply, tx_row14, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_row16 (j : Fin 24) : Tx 16 j = (if j = 9 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_mul_row16 (B : Mat24) (j : Fin 24) :
    (Tx * B) 16 j = -B 9 j := by
  simp [Matrix.mul_apply, tx_row16, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row9 (j : Fin 24) : Tt 9 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row09]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row9 (B : Mat24) (j : Fin 24) :
    (Tt * B) 9 j = 0 := by
  simp [Matrix.mul_apply, tt_row9, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row3 (j : Fin 24) : Tt 3 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row03]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row3 (B : Mat24) (j : Fin 24) :
    (Tt * B) 3 j = 0 := by
  simp [Matrix.mul_apply, tt_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row0 (j : Fin 24) : Tt 0 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row00]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row0 (B : Mat24) (j : Fin 24) :
    (Tt * B) 0 j = 0 := by
  simp [Matrix.mul_apply, tt_row0, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row14 (j : Fin 24) : Tt 14 j = (if j = 16 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row14]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row14 (B : Mat24) (j : Fin 24) :
    (Tt * B) 14 j = -B 16 j := by
  simp [Matrix.mul_apply, tt_row14, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_row16 (j : Fin 24) : Tt 16 j = (if j = 14 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row16]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_mul_row16 (B : Mat24) (j : Fin 24) :
    (Tt * B) 16 j = -B 14 j := by
  simp [Matrix.mul_apply, tt_row16, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row3 (j : Fin 24) : L 3 j = 0 := by
  change L ⟨3, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_3]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row3 (B : Mat24) (j : Fin 24) :
    (L * B) 3 j = 0 := by
  simp [Matrix.mul_apply, l_row3, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row8 (j : Fin 24) : L 8 j = (if j = 7 then (1 : ℝ) else 0) := by
  change L ⟨8, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_8]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row8 (B : Mat24) (j : Fin 24) :
    (L * B) 8 j = B 7 j := by
  simp [Matrix.mul_apply, l_row8, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row18 (j : Fin 24) : L 18 j = 0 := by
  change L ⟨18, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_18]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row18 (B : Mat24) (j : Fin 24) :
    (L * B) 18 j = 0 := by
  simp [Matrix.mul_apply, l_row18, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_row22 (j : Fin 24) : L 22 j = (if j = 23 then (-1 : ℝ) else 0) := by
  change L ⟨22, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_22]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_mul_row22 (B : Mat24) (j : Fin 24) :
    (L * B) 22 j = -B 23 j := by
  simp [Matrix.mul_apply, l_row22, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

/-- Row 9 of the literal litN at independent (h,r). -/
theorem n_row9 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 9 j = (if j = 9 then 2 * r ^ 4 else 0) +
      (if j = 14 then 2 * r ^ 2 * (4 * h ^ 2 + r ^ 2) else 0) +
      (if j = 16 then -(2 * r ^ 2 * (4 * h ^ 2 + r ^ 2)) else 0) := by
  change ((-8*h^2*(r^2+4*h^2/3)) • Tt +
    ((r^2+4*h^2/3)+8*h^2/3) • (r^2 • Tx + (r^2+4*h^2) • Tt) -
    (16*r*h^3/3) • (Y*L) - (16*h^4/3) • (X*Y*L) +
    X * ((2*r*h*(r^2+4*h^2/3)) • (Tx+Tt) -
      (2*r*h) • (r^2 • Tx + (r^2+4*h^2) • Tt)) +
    Y * ((2*r*h*(r^2+4*h^2/3)) • (L*Tx-Tx*L) -
      (2*r*h) • (L*(r^2 • Tx+(r^2+4*h^2) • Tt) -
        (r^2 • Tx+(r^2+4*h^2) • Tt)*L)) +
    (r^2 • Tx+(r^2+4*h^2) • Tt)*(r^2 • Tx+(r^2+4*h^2) • Tt)) 9 j = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    x_mul_row9, y_mul_row9, y_mul_row0, tx_mul_row9, tx_mul_row3, tx_mul_row0, tx_mul_row14, tx_mul_row16, tt_mul_row9, tt_mul_row3, tt_mul_row0, tt_mul_row14, tt_mul_row16, l_mul_row3, l_mul_row8, l_mul_row18, l_mul_row22,
    x_row9, y_row9, y_row0, tx_row9, tx_row3, tx_row0, tx_row14, tx_row16, tt_row9, tt_row3, tt_row0, tt_row14, tt_row16, l_row3, l_row8, l_row18, l_row22]
  split_ifs <;> ring
/-! ## Gram side: literal `L` vanishes on row/column 9 and row 18; `G` couples 9 and 18. -/

theorem ne_9_14 : (9 : Fin 24) ≠ 14 := by decide
theorem ne_14_9 : (14 : Fin 24) ≠ 9 := by decide
theorem ne_9_16 : (9 : Fin 24) ≠ 16 := by decide
theorem ne_16_9 : (16 : Fin 24) ≠ 9 := by decide
theorem ne_9_18 : (9 : Fin 24) ≠ 18 := by decide
theorem ne_18_9 : (18 : Fin 24) ≠ 9 := by decide
theorem ne_14_16 : (14 : Fin 24) ≠ 16 := by decide
theorem ne_16_14 : (16 : Fin 24) ≠ 14 := by decide
theorem ne_14_18 : (14 : Fin 24) ≠ 18 := by decide
theorem ne_18_14 : (18 : Fin 24) ≠ 14 := by decide
theorem ne_16_18 : (16 : Fin 24) ≠ 18 := by decide
theorem ne_18_16 : (18 : Fin 24) ≠ 16 := by decide

theorem slot9 : slot (9 : Fin 24) = 3 := Fin.ext (by simp only [slot]; decide)
theorem fibre9 : fibre (9 : Fin 24) = 0 := Fin.ext (by simp only [fibre]; decide)
theorem slot18 : slot (18 : Fin 24) = 6 := Fin.ext (by simp only [slot]; decide)
theorem fibre18 : fibre (18 : Fin 24) = 0 := Fin.ext (by simp only [fibre]; decide)

theorem j_col3 (c : Fin 8) : KWCPhys363.j c 3 = if c.val = 6 then 1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry0_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry1_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry2_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry4_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry5_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry7_3.trans (by norm_num)

theorem j_row3 (c : Fin 8) : KWCPhys363.j 3 c = if c.val = 6 then -1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry3_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry3_7.trans (by norm_num)

theorem j_row6 (c : Fin 8) : KWCPhys363.j 6 c = if c.val = 3 then 1 else 0 := by
  fin_cases c
  · exact KWCPhysFrame007.j_entry6_0.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_1.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_2.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_3.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_4.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_5.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_6.trans (by norm_num)
  · exact KWCPhysFrame007.j_entry6_7.trans (by norm_num)

theorem adT_row0 (f : Fin 3) : adT 0 f = 0 := by
  fin_cases f <;> simp [adT]

theorem adT_col0 (f : Fin 3) : adT f 0 = 0 := by
  fin_cases f <;> simp [adT]

theorem l_row9 (k : Fin 24) : L 9 k = 0 := by
  change (1 : Mat8) (slot 9) (slot k) * adT (fibre 9) (fibre k) = 0
  rw [fibre9, adT_row0, mul_zero]

theorem l_col9 (i : Fin 24) : L i 9 = 0 := by
  change (1 : Mat8) (slot i) (slot 9) * adT (fibre i) (fibre 9) = 0
  rw [fibre9, adT_col0, mul_zero]

theorem g_col9 (i : Fin 24) : G i 9 = if i = 18 then 1 else 0 := by
  change KWCPhys363.j (slot i) (slot 9) * (1 : Mat3) (fibre i) (fibre 9) + L i 9 = _
  rw [slot9, fibre9, j_col3, l_col9]
  fin_cases i <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_row9 (k : Fin 24) : G 9 k = if k = 18 then -1 else 0 := by
  change KWCPhys363.j (slot 9) (slot k) * (1 : Mat3) (fibre 9) (fibre k) + L 9 k = _
  rw [slot9, fibre9, j_row3, l_row9]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

theorem g_row18 (k : Fin 24) : G 18 k = if k = 9 then 1 else 0 := by
  change KWCPhys363.j (slot 18) (slot k) * (1 : Mat3) (fibre 18) (fibre k) + L 18 k = _
  rw [slot18, fibre18, j_row6, l_row18 k]
  fin_cases k <;> simp +decide [slot, fibre, Matrix.one_apply, Fin.ext_iff]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_col9 (b : ℝ) (k : Fin 24) :
    mode b k 9 = if k = 9 then 4 * Complex.I else if k = 18 then 1 else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_col9, l_col9, mul_zero, add_zero]
  by_cases h9 : k = 9
  · subst h9; simp [ne_9_18, ne_18_9]
  · by_cases h18 : k = 18
    · subst h18; simp [ne_9_18, ne_18_9]
    · simp [h9, h18]

theorem mode_row9 (b : ℝ) (k : Fin 24) :
    mode b 9 k = if k = 9 then 4 * Complex.I else if k = 18 then -1 else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_row9, l_row9, mul_zero, add_zero]
  by_cases h9 : k = 9
  · subst h9; simp [ne_9_18, ne_18_9]
  · by_cases h18 : k = 18
    · subst h18; simp [ne_9_18, ne_18_9]
    · simp [h9, h18, eq_comm]

theorem mode_row18 (b : ℝ) (k : Fin 24) :
    mode b 18 k = if k = 9 then 1 else if k = 18 then 4 * Complex.I else 0 := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply, Matrix.one_apply, g_row18, l_row18, mul_zero, add_zero]
  by_cases h9 : k = 9
  · subst h9; simp [ne_9_18, ne_18_9]
  · by_cases h18 : k = 18
    · subst h18; simp [ne_9_18, ne_18_9]
    · simp [h9, h18, eq_comm]

theorem gram_row9 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 9 j =
      if j = 9 then 17 else if j = 18 then 8 * Complex.I else 0 := by
  have hs : ((mode b).conjTranspose * mode b) 9 j =
      star (4 * Complex.I) * mode b 9 j + mode b 18 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col9, sum24]
    norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [hs, mode_row9, mode_row18]
  by_cases h9 : j = 9
  · subst h9
    simp only [ne_9_18, ne_18_9, ite_true, ite_false]
    norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
  · by_cases h18 : j = 18
    · subst h18
      simp only [ne_9_18, ne_18_9, ite_true, ite_false]
      norm_num [Complex.ext_iff, Complex.mul_re, Complex.mul_im]
    · simp [h9, h18]

/-! ## The literal residual and its row 9. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def diagonal9 (h : ℝ) : ℝ :=
  255 / 16 * (p h)⁻¹ + 2 * (s h) ^ 4 * (h ^ 2 * (q h) ^ 2)⁻¹ +
    1 / (16 * h ^ 2) + 39 / 64

noncomputable def coupling9 (h : ℝ) : ℝ :=
  (h ^ 2 * (q h) ^ 2)⁻¹ * (2 * (s h) ^ 2 * (4 * h ^ 2 + (s h) ^ 2))

noncomputable def imag9 (h : ℝ) : ℝ :=
  15 / 2 * (p h)⁻¹

theorem real_pow_re (x : ℝ) (n : ℕ) : ((x : ℂ)^n).re = x^n := by
  rw [← Complex.ofReal_pow]
  rfl

theorem real_pow_im (x : ℝ) (n : ℕ) : ((x : ℂ)^n).im = 0 := by
  rw [← Complex.ofReal_pow]
  rfl

theorem residual_row9 (h : ℝ) (j : Fin 24) :
    residual h 9 j = (if j = 9 then (diagonal9 h : ℂ) else 0) +
      (if j = 14 then (coupling9 h : ℂ) else 0) +
      (if j = 16 then -(coupling9 h : ℂ) else 0) +
      (if j = 18 then (imag9 h : ℂ) * Complex.I else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, gram_row9, lift, Matrix.map_apply, n_row9, Matrix.one_apply]
  by_cases e9 : j = 9
  · subst e9
    simp only [ne_9_14, ne_14_9, ne_9_16, ne_16_9, ne_9_18, ne_18_9, ne_14_16, ne_16_14, ne_14_18, ne_18_14, ne_16_18, ne_18_16, ite_true, ite_false, add_zero, zero_add]
    apply Complex.ext <;>
    simp only [diagonal9, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e14 : j = 14
  · subst e14
    simp only [ne_9_14, ne_14_9, ne_9_16, ne_16_9, ne_9_18, ne_18_9, ne_14_16, ne_16_14, ne_14_18, ne_18_14, ne_16_18, ne_18_16, ite_true, ite_false, add_zero, zero_add]
    apply Complex.ext <;>
    simp only [coupling9, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e16 : j = 16
  · subst e16
    simp only [ne_9_14, ne_14_9, ne_9_16, ne_16_9, ne_9_18, ne_18_9, ne_14_16, ne_16_14, ne_14_18, ne_18_14, ne_16_18, ne_18_16, ite_true, ite_false, add_zero, zero_add]
    apply Complex.ext <;>
    simp only [coupling9, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  by_cases e18 : j = 18
  · subst e18
    simp only [ne_9_14, ne_14_9, ne_9_16, ne_16_9, ne_9_18, ne_18_9, ne_14_16, ne_16_14, ne_14_18, ne_18_14, ne_16_18, ne_18_16, ite_true, ite_false, add_zero, zero_add]
    apply Complex.ext <;>
    simp only [imag9, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im,
      Complex.div_re, Complex.div_im, Complex.normSq_apply] <;>
    norm_num [real_pow_re, real_pow_im] <;> ring
  have e9' : (9 : Fin 24) ≠ j := Ne.symm e9
  simp [e9, e14, e16, e18, e9']

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem castLT9 (hh : (9 : Fin (24+24)).val < 24) :
    (Fin.castLT (9 : Fin (24+24)) hh : Fin 24) = 9 := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem subNat33 (hh : 24 ≤ (33 : Fin (24+24)).val) :
    Fin.subNat 24 (33 : Fin (24+24)) hh = (9 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem realification_row9 (h : ℝ) (j : Fin (24+24)) :
    realification h 9 j = if j = 9 then diagonal9 h
      else if j = 14 then coupling9 h else if j = 16 then -coupling9 h
      else if j = 42 then -imag9 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row9,
    Fin.addCases, castLT9, subNat33, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem realification_row33 (h : ℝ) (j : Fin (24+24)) :
    realification h 33 j = if j = 18 then imag9 h
      else if j = 33 then diagonal9 h else if j = 38 then coupling9 h
      else if j = 40 then -coupling9 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row9,
    Fin.addCases, castLT9, subNat33, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 9 and 33 (kernel-decided list identities). -/

noncomputable def alpha9 (z : ℝ) : ℝ :=
  1020*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 +
  288*(1-z^2)^6*(1+z^2)^2 +
  (1-z^2)^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2 +
  39*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2
noncomputable def beta9 (z : ℝ) : ℝ :=
  288*(1-z^2)^4*(1+z^2)^2*(16*z^2+(1-z^2)^2)
noncomputable def gamma9 (z : ℝ) : ℝ :=
  480*z^2*(3+10*z^2+3*z^4)^2*(1+z^2)^2
noncomputable def scale (z : ℝ) : ℝ :=
  64*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2

theorem q_list9 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 9 j.val =
      if j = 9 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297]
      else if j = 14 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288]
      else if j = 16 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288]
      else if j = 42 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0]
      else if j = 0 ∨ j = 27 ∨ j = 37 ∨ j = 41 then
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      else [] := by
  decide +kernel

theorem q_list33 : ∀ j : Fin (24+24),
    B557.pget B016.Q016 33 j.val =
      if j = 18 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0]
      else if j = 33 then [297, 0, 8439, 0, 82450, 0, 253305, 0, 355498, 0, 253305, 0, 82450, 0, 8439, 0, 297]
      else if j = 38 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288]
      else if j = 40 then [-288, 0, -3456, 0, 8064, 0, 3456, 0, -15552, 0, 3456, 0, 8064, 0, -3456, 0, -288]
      else if j = 3 ∨ j = 13 ∨ j = 17 ∨ j = 24 then
        [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
      else [] := by
  decide +kernel

theorem q_row9 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 9 j.val) z =
      if j = 9 then alpha9 z else if j = 14 then beta9 z
        else if j = 16 then -beta9 z else if j = 42 then -gamma9 z else 0 := by
  rw [q_list9]
  split_ifs <;> simp [B557.pev, alpha9, beta9, gamma9] <;> ring

theorem q_row33 (z : ℝ) (j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 33 j.val) z =
      if j = 18 then gamma9 z else if j = 33 then alpha9 z
        else if j = 38 then beta9 z else if j = 40 then -beta9 z else 0 := by
  rw [q_list33]
  split_ifs <;> simp [B557.pev, alpha9, beta9, gamma9] <;> ring


/-! ## Strict half-angle chart `h = 2z/(1+z^2)` (ported, proved here). -/

theorem chart_p (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    p (2 * t / (1 + t ^ 2)) = (1 - t ^ 2) ^ 2 / (1 + t ^ 2) ^ 2 := by
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hrn : 1 + t ^ 2 ≠ 0 := ne_of_gt hr
  unfold p
  field_simp
  <;> ring

theorem chart_s (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    s (2 * t / (1 + t ^ 2)) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hb : 0 < 1 - t ^ 2 := by nlinarith
  unfold s
  rw [chart_p t ht0 ht1]
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
  field_simp

theorem chart_q (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    q (2 * t / (1 + t ^ 2)) =
      (3 * t ^ 4 + 10 * t ^ 2 + 3) / (3 * (1 + t ^ 2) ^ 2) := by
  have hr : 0 < 1 + t ^ 2 := by positivity
  have hrn : 1 + t ^ 2 ≠ 0 := ne_of_gt hr
  unfold q
  field_simp
  <;> ring

/-! ## Clearing denominators on the strict chart `0<z<1`. -/

theorem clear_diagonal9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * diagonal9 (2*z/(1+z^2)) = alpha9 z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold diagonal9
  rw [hp, hs, hq]
  unfold scale alpha9
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_coupling9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * coupling9 (2*z/(1+z^2)) = beta9 z := by
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold coupling9
  rw [hs, hq]
  unfold scale beta9
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear_imag9 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * imag9 (2*z/(1+z^2)) = gamma9 z := by
  have hp := chart_p z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold imag9
  rw [hp]
  unfold scale gamma9
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem literal_rows_reduced
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24))
    (hi : i.val = 9 ∨ i.val = 33) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  rcases hi with hi | hi
  · have he : i = (9 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 9 j.val) z = _
    rw [q_row9, realification_row9]
    split_ifs <;> simp only [mul_zero, mul_neg,
      clear_diagonal9 z hz0 hz1, clear_coupling9 z hz0 hz1, clear_imag9 z hz0 hz1]
  · have he : i = (33 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 33 j.val) z = _
    rw [q_row33, realification_row33]
    split_ifs <;> simp only [mul_zero, mul_neg,
      clear_diagonal9 z hz0 hz1, clear_coupling9 z hz0 hz1, clear_imag9 z hz0 hz1]

/-- The frozen S16R09 target: rows 9 and 33, all 96 entries, literal telescope. -/
theorem literal_tail016_row_09
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 9 ∨ i.val = 33) :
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
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    exact congrArg ((fun (R : Matrix (Fin 24) (Fin 24) ℂ) =>
      fun (r c : Fin (24+24)) => Fin.addCases
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).re) (fun (b : Fin 24) => -(R a b).im) c)
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).im) (fun (b : Fin 24) => (R a b).re) c) r) :
      Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24+24)) (Fin (24+24)) ℝ) hR
  rw [hA]
  exact literal_rows_reduced z hz0 hz1 i j hi


/-! Additional independently calculated fibre-1 row. -/

theorem r10_tt_row1 (j : Fin 24) : Tt 1 j = (if j = 5 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row01]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tt_mul_row1 (B : Mat24) (j : Fin 24) : (Tt * B) 1 j = (-1 : ℝ) * B 5 j := by
  simp [Matrix.mul_apply, r10_tt_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tt_row10 (j : Fin 24) : Tt 10 j = (if j = 20 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row10]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tt_mul_row10 (B : Mat24) (j : Fin 24) : (Tt * B) 10 j = (-1 : ℝ) * B 20 j := by
  simp [Matrix.mul_apply, r10_tt_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tt_row15 (j : Fin 24) : Tt 15 j = 0 := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row15]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tt_mul_row15 (B : Mat24) (j : Fin 24) : (Tt * B) 15 j = 0 := by
  simp [Matrix.mul_apply, r10_tt_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tt_row20 (j : Fin 24) : Tt 20 j = (if j = 10 then (-1 : ℝ) else 0) := by
  change (kr Kmat2 adT) _ _ = _
  rw [CPhysLiteralPoleTtTable196.row20]
  fin_cases j <;> norm_num [CPhysLiteralPoleTtTable196.literalTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tt_mul_row20 (B : Mat24) (j : Fin 24) : (Tt * B) 20 j = (-1 : ℝ) * B 10 j := by
  simp [Matrix.mul_apply, r10_tt_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_row1 (j : Fin 24) : Tx 1 j = (if j = 6 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_mul_row1 (B : Mat24) (j : Fin 24) : (Tx * B) 1 j = (-1 : ℝ) * B 6 j := by
  simp [Matrix.mul_apply, r10_tx_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_row4 (j : Fin 24) : Tx 4 j = (if j = 21 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_mul_row4 (B : Mat24) (j : Fin 24) : (Tx * B) 4 j = (1 : ℝ) * B 21 j := by
  simp [Matrix.mul_apply, r10_tx_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_row5 (j : Fin 24) : Tx 5 j = (if j = 6 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_mul_row5 (B : Mat24) (j : Fin 24) : (Tx * B) 5 j = (-1 : ℝ) * B 6 j := by
  simp [Matrix.mul_apply, r10_tx_row5, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_row10 (j : Fin 24) : Tx 10 j = (if j = 15 then (1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_mul_row10 (B : Mat24) (j : Fin 24) : (Tx * B) 10 j = (1 : ℝ) * B 15 j := by
  simp [Matrix.mul_apply, r10_tx_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_row15 (j : Fin 24) : Tx 15 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_mul_row15 (B : Mat24) (j : Fin 24) : (Tx * B) 15 j = (1 : ℝ) * B 10 j + (-1 : ℝ) * B 20 j := by
  simp [Matrix.mul_apply, r10_tx_row15, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_row20 (j : Fin 24) : Tx 20 j = (if j = 15 then (-1 : ℝ) else 0) := by
  change (kr Kmat0 adXf + kr Kmat1 adYf) _ _ = _
  rw [CPhysZeroSparseTangentialTable171.literal_Tx_table]
  fin_cases j <;> norm_num [CPhysZeroSparseTangentialTable171.tabTxR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_tx_mul_row20 (B : Mat24) (j : Fin 24) : (Tx * B) 20 j = (-1 : ℝ) * B 15 j := by
  simp [Matrix.mul_apply, r10_tx_row20, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_y_row1 (j : Fin 24) : Y 1 j = (if j = 19 then (-1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_y_mul_row1 (B : Mat24) (j : Fin 24) : (Y * B) 1 j = (-1 : ℝ) * B 19 j := by
  simp [Matrix.mul_apply, r10_y_row1, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_y_row10 (j : Fin 24) : Y 10 j = (if j = 4 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.Y_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabYR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_y_mul_row10 (B : Mat24) (j : Fin 24) : (Y * B) 10 j = (1 : ℝ) * B 4 j := by
  simp [Matrix.mul_apply, r10_y_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_row4 (j : Fin 24) : L 4 j = (if j = 5 then (-1 : ℝ) else 0) := by
  change L ⟨4, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_4]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_mul_row4 (B : Mat24) (j : Fin 24) : (L * B) 4 j = (-1 : ℝ) * B 5 j := by
  simp [Matrix.mul_apply, r10_l_row4, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_row19 (j : Fin 24) : L 19 j = (if j = 20 then (-1 : ℝ) else 0) := by
  change L ⟨19, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_19]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_mul_row19 (B : Mat24) (j : Fin 24) : (L * B) 19 j = (-1 : ℝ) * B 20 j := by
  simp [Matrix.mul_apply, r10_l_row19, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_row21 (j : Fin 24) : L 21 j = 0 := by
  change L ⟨21, by omega⟩ j = _
  rw [CPhysLiteralMeridianLTable196.row_21]
  fin_cases j <;> norm_num [CPhysLiteralMeridianLTable196.tabLdef, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_mul_row21 (B : Mat24) (j : Fin 24) : (L * B) 21 j = 0 := by
  simp [Matrix.mul_apply, r10_l_row21, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_x_row10 (j : Fin 24) : X 10 j = (if j = 1 then (1 : ℝ) else 0) := by
  rw [CPhysZeroSparseXYTables171.X_eq_table]
  fin_cases j <;> norm_num [CPhysZeroSparseXYTables171.tabXR, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_x_mul_row10 (B : Mat24) (j : Fin 24) : (X * B) 10 j = (1 : ℝ) * B 1 j := by
  simp [Matrix.mul_apply, r10_x_row10, sum24, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem n_row10 (h r : ℝ) (j : Fin 24) :
    ZPN209.litN h r 10 j = (if j = 5 then ((32 / 3)) * (r*h^3) else 0) + (if j = 10 then (2) * r^4 + (8) * (r^2*h^2) + (16) * h^4 else 0) + (if j = 15 then (2) * r^4 + (8) * (r^2*h^2) else 0) + (if j = 20 then (-2) * r^4 + ((-32 / 3)) * h^4 else 0) := by
  have hn := CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  change ZPN209.litN h r 10 j = _
  rw [hn]
  change (r^4 • (Tx+Tt+(Tx+Tt)*(Tx+Tt)) + (r^2*h^2) • (4 • Tx+4 • ((Tx+Tt)*Tt+Tt*(Tx+Tt))) + (r*h^3) • ((-(16/3:ℝ)) • (Y*L)+(8/3:ℝ) • (X*Tx)-(16/3:ℝ) • (X*Tt)+(8/3:ℝ) • (Y*(L*Tx-Tx*L))) + h^4 • ((16/3:ℝ) • Tt-(16/3:ℝ) • (X*Y*L)+(16:ℝ) • (Tt*Tt))) 10 j = _
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, r10_tt_mul_row1, r10_tt_mul_row10, r10_tt_mul_row15, r10_tt_mul_row20, r10_tx_mul_row1, r10_tx_mul_row4, r10_tx_mul_row5, r10_tx_mul_row10, r10_tx_mul_row15, r10_tx_mul_row20, r10_y_mul_row1, r10_y_mul_row10, r10_l_mul_row4, r10_l_mul_row19, r10_l_mul_row21, r10_x_mul_row10, r10_tt_row1, r10_tt_row10, r10_tt_row15, r10_tt_row20, r10_tx_row1, r10_tx_row4, r10_tx_row5, r10_tx_row10, r10_tx_row15, r10_tx_row20, r10_y_row1, r10_y_row10, r10_l_row4, r10_l_row19, r10_l_row21, r10_x_row10]
  split_ifs <;> ring

theorem slot10 : slot (10 : Fin 24) = 3 := by rfl
theorem fibre10 : fibre (10 : Fin 24) = 1 := by rfl

theorem r10_g_row10 (j : Fin 24) : G 10 j = (if j = 11 then (-1 : ℝ) else 0) + (if j = 19 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 10) (slot j) * (1 : Mat3) (fibre 10) (fibre j) + L 10 j = _
  rw [slot10, fibre10, j_row3]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_row10_gram (j : Fin 24) : L 10 j = (if j = 11 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem slot11 : slot (11 : Fin 24) = 3 := by rfl
theorem fibre11 : fibre (11 : Fin 24) = 2 := by rfl

theorem r10_g_row11 (j : Fin 24) : G 11 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 11) (slot j) * (1 : Mat3) (fibre 11) (fibre j) + L 11 j = _
  rw [slot11, fibre11, j_row3]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_row11_gram (j : Fin 24) : L 11 j = (if j = 10 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem slot19 : slot (19 : Fin 24) = 6 := by rfl
theorem fibre19 : fibre (19 : Fin 24) = 1 := by rfl

theorem r10_g_row19 (j : Fin 24) : G 19 j = (if j = 10 then (1 : ℝ) else 0) + (if j = 20 then (-1 : ℝ) else 0) := by
  change KWCPhys363.j (slot 19) (slot j) * (1 : Mat3) (fibre 19) (fibre j) + L 19 j = _
  rw [slot19, fibre19, j_row6]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_row19_gram (j : Fin 24) : L 19 j = (if j = 20 then (-1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_g_col10 (j : Fin 24) : G j 10 = (if j = 11 then (1 : ℝ) else 0) + (if j = 19 then (1 : ℝ) else 0) := by
  change KWCPhys363.j (slot j) (slot 10) * (1 : Mat3) (fibre j) (fibre 10) + L j 10 = _
  rw [slot10, fibre10, j_col3]
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem r10_l_col10 (j : Fin 24) : L j 10 = (if j = 11 then (1 : ℝ) else 0) := by
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mode_row10 (b : ℝ) (j : Fin 24) : mode b 10 j = (if j = 10 then (4 * Complex.I) else 0) + (if j = 11 then ((-1 + b * -1 : ℝ) : ℂ) else 0) + (if j = 19 then ((-1 + b * 0 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, r10_g_row10, r10_l_row10_gram]
  fin_cases j <;> apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_row11 (b : ℝ) (j : Fin 24) : mode b 11 j = (if j = 10 then ((1 + b * 1 : ℝ) : ℂ) else 0) + (if j = 11 then (4 * Complex.I) else 0) + (if j = 20 then ((-1 + b * 0 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, r10_g_row11, r10_l_row11_gram]
  fin_cases j <;> apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_row19 (b : ℝ) (j : Fin 24) : mode b 19 j = (if j = 10 then ((1 + b * 0 : ℝ) : ℂ) else 0) + (if j = 19 then (4 * Complex.I) else 0) + (if j = 20 then ((-1 + b * -1 : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, r10_g_row19, r10_l_row19_gram]
  fin_cases j <;> apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_col10 (b : ℝ) (j : Fin 24) : mode b j 10 = (if j = 10 then 4 * Complex.I else 0) + (if j = 11 then ((1+b : ℝ) : ℂ) else 0) + (if j = 19 then 1 else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.one_apply, r10_g_col10, r10_l_col10]
  fin_cases j <;> apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_row10 (b : ℝ) (j : Fin 24) : ((mode b).conjTranspose * mode b) 10 j = (if j = 10 then ((17+(1+b)^2 : ℝ) : ℂ) else 0) + (if j = 11 then ((8*(1+b) : ℝ) : ℂ)*Complex.I else 0) + (if j = 19 then 8*Complex.I else 0) + (if j = 20 then ((-2*(1+b) : ℝ) : ℂ) else 0) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_col10, sum24]
  norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  rw [mode_row10, mode_row11, mode_row19]
  fin_cases j <;> apply Complex.ext <;> simp only [pow_two, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod, real_pow_re, real_pow_im] <;> ring

noncomputable def v10_10 (h : ℝ) : ℝ := (17+(1+a h)^2-18/16)*(p h)⁻¹ + ((2) * (s h)^4 + (8) * ((s h)^2*h ^2) + (16) * h ^4)*(h^2*(q h)^2)⁻¹ + 1/(16*h^2)+39/64

noncomputable def v10_15 (h : ℝ) : ℝ := ((2) * (s h)^4 + (8) * ((s h)^2*h^2))*(h^2*(q h)^2)⁻¹

noncomputable def v10_20 (h : ℝ) : ℝ := (-2*(1+a h)+1/8)*(p h)⁻¹ + ((-2) * (s h)^4 + ((-32 / 3)) * h^4)*(h^2*(q h)^2)⁻¹

noncomputable def v10_11 (h : ℝ) : ℝ := (15/2+8*a h)*(p h)⁻¹

noncomputable def v10_19 (h : ℝ) : ℝ := 15/2*(p h)⁻¹

noncomputable def v10_5 (h : ℝ) : ℝ := (((32 / 3)) * ((s h)*h^3))*(h^2*(q h)^2)⁻¹

theorem residual_row10 (h : ℝ) (j : Fin 24) : residual h 10 j = (if j = 5 then ((v10_5 h : ℂ)) else 0) + (if j = 10 then ((v10_10 h : ℂ)) else 0) + (if j = 11 then ((v10_11 h : ℂ)*Complex.I) else 0) + (if j = 15 then ((v10_15 h : ℂ)) else 0) + (if j = 19 then ((v10_19 h : ℂ)*Complex.I) else 0) + (if j = 20 then ((v10_20 h : ℂ)) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gram_row10, lift, Matrix.map_apply, n_row10, Matrix.one_apply]
  by_cases e5 : j = 5
  · subst j
    simp +decide only [ite_true, ite_false, Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [v10_10, v10_15, v10_20, v10_11, v10_19, v10_5, real_pow_re, real_pow_im] <;> ring
  by_cases e10 : j = 10
  · subst j
    simp +decide only [ite_true, ite_false, Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [v10_10, v10_15, v10_20, v10_11, v10_19, v10_5, real_pow_re, real_pow_im] <;> ring
  by_cases e11 : j = 11
  · subst j
    simp +decide only [ite_true, ite_false, Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [v10_10, v10_15, v10_20, v10_11, v10_19, v10_5, real_pow_re, real_pow_im] <;> ring
  by_cases e15 : j = 15
  · subst j
    simp +decide only [ite_true, ite_false, Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [v10_10, v10_15, v10_20, v10_11, v10_19, v10_5, real_pow_re, real_pow_im] <;> ring
  by_cases e19 : j = 19
  · subst j
    simp +decide only [ite_true, ite_false, Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [v10_10, v10_15, v10_20, v10_11, v10_19, v10_5, real_pow_re, real_pow_im] <;> ring
  by_cases e20 : j = 20
  · subst j
    simp +decide only [ite_true, ite_false, Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num [v10_10, v10_15, v10_20, v10_11, v10_19, v10_5, real_pow_re, real_pow_im] <;> ring
  have e10' : (10 : Fin 24) ≠ j := Ne.symm e10
  simp [e5, e10, e11, e15, e19, e20, e10']

theorem castLT10 (hh : (10 : Fin (24+24)).val < 24) : Fin.castLT (10 : Fin (24+24)) hh = (10 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem subNat34 (hh : 24 ≤ (34 : Fin (24+24)).val) : Fin.subNat 24 (34 : Fin (24+24)) hh = (10 : Fin 24) := by
  apply Fin.ext
  norm_num [Fin.coe_ofNat_eq_mod]

theorem realification_row10 (h : ℝ) (j : Fin (24+24)) : realification h 10 j = if j = 10 then v10_10 h else if j = 15 then v10_15 h else if j = 20 then v10_20 h else if j = 35 then -v10_11 h else if j = 43 then -v10_19 h else if j = 5 then v10_5 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row10, Fin.addCases, castLT10, subNat34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem q_list10 : ∀ j : Fin (24+24), B557.pget B016.Q016 10 j.val = if j = 1 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 5 then [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] else if j = 10 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 15 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 20 then [-288, 0, 2376, 0, -27408, 0, -33096, 0, -6048, 0, -33096, 0, -27408, 0, 2376, 0, -288] else if j = 26 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 28 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 35 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 36 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 43 then [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] else [] := by
  decide +kernel

theorem clear10_10_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_10 (2*z/(1+z^2))) = B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_10
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_10_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_15 (2*z/(1+z^2))) = B557.pev [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_15
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_10_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_20 (2*z/(1+z^2))) = B557.pev [-288, 0, 2376, 0, -27408, 0, -33096, 0, -6048, 0, -33096, 0, -27408, 0, 2376, 0, -288] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_20
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_10_35 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (-v10_11 (2*z/(1+z^2))) = B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_11
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_10_43 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (-v10_19 (2*z/(1+z^2))) = B557.pev [0, 0, -4320, 0, -37440, 0, -118560, 0, -170880, 0, -118560, 0, -37440, 0, -4320, 0, 0] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_19
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_10_5 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_5 (2*z/(1+z^2))) = B557.pev [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_5
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem reduced_row10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 10 j.val) z = scale z * realification (2*z/(1+z^2)) 10 j := by
  rw [q_list10, realification_row10]
  by_cases e10 : j = 10
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_10_10 z hz0 hz1).symm
  by_cases e15 : j = 15
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_10_15 z hz0 hz1).symm
  by_cases e20 : j = 20
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_10_20 z hz0 hz1).symm
  by_cases e35 : j = 35
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_10_35 z hz0 hz1).symm
  by_cases e43 : j = 43
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_10_43 z hz0 hz1).symm
  by_cases e5 : j = 5
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_10_5 z hz0 hz1).symm
  simp only [if_neg e10, if_neg e15, if_neg e20, if_neg e35, if_neg e43, if_neg e5, mul_zero]
  split_ifs <;> norm_num [B557.pev]

theorem realification_row34 (h : ℝ) (j : Fin (24+24)) : realification h 34 j = if j = 11 then v10_11 h else if j = 19 then v10_19 h else if j = 34 then v10_10 h else if j = 39 then v10_15 h else if j = 44 then v10_20 h else if j = 29 then v10_5 h else 0 := by
  fin_cases j <;> norm_num [realification, residual_row10, Fin.addCases, castLT10, subNat34, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem q_list34 : ∀ j : Fin (24+24), B557.pget B016.Q016 34 j.val = if j = 2 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 4 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 11 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 12 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 19 then [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] else if j = 25 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 29 then [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] else if j = 34 then [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] else if j = 39 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 44 then [-288, 0, 2376, 0, -27408, 0, -33096, 0, -6048, 0, -33096, 0, -27408, 0, 2376, 0, -288] else [] := by
  decide +kernel

theorem clear10_34_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_11 (2*z/(1+z^2))) = B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_11
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_34_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_19 (2*z/(1+z^2))) = B557.pev [0, 0, 4320, 0, 37440, 0, 118560, 0, 170880, 0, 118560, 0, 37440, 0, 4320, 0, 0] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_19
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_34_34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_10 (2*z/(1+z^2))) = B557.pev [297, 0, 13587, 0, 102490, 0, 263517, 0, 346138, 0, 263517, 0, 102490, 0, 13587, 0, 297] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_10
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_34_39 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_15 (2*z/(1+z^2))) = B557.pev [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_15
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_34_44 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_20 (2*z/(1+z^2))) = B557.pev [-288, 0, 2376, 0, -27408, 0, -33096, 0, -6048, 0, -33096, 0, -27408, 0, 2376, 0, -288] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_20
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem clear10_34_29 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : scale z * (v10_5 (2*z/(1+z^2))) = B557.pev [0, 0, 0, 12288, 0, -12288, 0, -24576, 0, 24576, 0, 12288, 0, -12288, 0, 0, 0] z := by
  have hp := chart_p z hz0 hz1
  have hs := chart_s z hz0 hz1
  have hq := chart_q z hz0 hz1
  have hd : (1+z^2 : ℝ) ≠ 0 := by positivity
  have hb : (1-z^2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3*z^4+10*z^2+3 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold v10_5
  simp only [a, hp, hq, hs]
  simp only [scale, B557.pev]
  field_simp [hd, hb, hk, hz]
  <;> ring

theorem reduced_row34 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 34 j.val) z = scale z * realification (2*z/(1+z^2)) 34 j := by
  rw [q_list34, realification_row34]
  by_cases e11 : j = 11
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_34_11 z hz0 hz1).symm
  by_cases e19 : j = 19
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_34_19 z hz0 hz1).symm
  by_cases e34 : j = 34
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_34_34 z hz0 hz1).symm
  by_cases e39 : j = 39
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_34_39 z hz0 hz1).symm
  by_cases e44 : j = 44
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_34_44 z hz0 hz1).symm
  by_cases e29 : j = 29
  · subst j
    simp +decide only [Fin.isValue, Fin.ext_iff, Fin.coe_ofNat_eq_mod, ite_true, ite_false]
    exact (clear10_34_29 z hz0 hz1).symm
  simp only [if_neg e11, if_neg e19, if_neg e34, if_neg e39, if_neg e44, if_neg e29, mul_zero]
  split_ifs <;> norm_num [B557.pev]
theorem literal_tail016_row_10
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 10 ∨ i.val = 34) :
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
  have hR : R4 = residual h := by
    simp only [R4, F4, J4, residual, mode, zero_smul, add_zero]
  have hA : Ar = realification h := by
    exact congrArg ((fun (R : Matrix (Fin 24) (Fin 24) ℂ) =>
      fun (r c : Fin (24+24)) => Fin.addCases
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).re) (fun (b : Fin 24) => -(R a b).im) c)
        (fun (a : Fin 24) => Fin.addCases
          (fun (b : Fin 24) => (R a b).im) (fun (b : Fin 24) => (R a b).re) c) r) :
      Matrix (Fin 24) (Fin 24) ℂ → Matrix (Fin (24+24)) (Fin (24+24)) ℝ) hR
  rw [hA]
  rcases hi with hi | hi
  · have he : i = (10 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    exact reduced_row10 z hz0 hz1 j
  · have he : i = (34 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    exact reduced_row34 z hz0 hz1 j


end CPhysTail016Rows09_10Clearing240
