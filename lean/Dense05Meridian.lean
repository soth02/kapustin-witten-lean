import Dense05NDiag
import Dense05Finite

set_option autoImplicit false

open KWCPhys363
open scoped Matrix BigOperators

namespace Dense05

noncomputable def Tx0 : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt0 : Mat24 := kr Kmat2 adT

theorem slot_1 : slot 1 = 0 := rfl
theorem slot_2 : slot 2 = 0 := rfl
theorem slot_4 : slot 4 = 1 := rfl
theorem slot_5 : slot 5 = 1 := rfl
theorem slot_6 : slot 6 = 2 := rfl
theorem slot_10 : slot 10 = 3 := rfl
theorem slot_11 : slot 11 = 3 := rfl
theorem slot_12 : slot 12 = 4 := rfl
theorem slot_15 : slot 15 = 5 := rfl
theorem slot_20 : slot 20 = 6 := rfl

theorem fibre_1 : fibre 1 = 1 := rfl
theorem fibre_2 : fibre 2 = 2 := rfl
theorem fibre_4 : fibre 4 = 1 := rfl
theorem fibre_5 : fibre 5 = 2 := rfl
theorem fibre_6 : fibre 6 = 0 := rfl
theorem fibre_10 : fibre 10 = 1 := rfl
theorem fibre_11 : fibre 11 = 2 := rfl
theorem fibre_12 : fibre 12 = 0 := rfl
theorem fibre_15 : fibre 15 = 0 := rfl
theorem fibre_20 : fibre 20 = 2 := rfl

theorem sf_eq_1 (k : Fin 24) : (slot k = 0 ∧ fibre k = 1) ↔ k = 1 := by revert k; decide
theorem sf_eq_2 (k : Fin 24) : (slot k = 0 ∧ fibre k = 2) ↔ k = 2 := by revert k; decide
theorem sf_eq_4 (k : Fin 24) : (slot k = 1 ∧ fibre k = 1) ↔ k = 4 := by revert k; decide
theorem sf_eq_5 (k : Fin 24) : (slot k = 1 ∧ fibre k = 2) ↔ k = 5 := by revert k; decide
theorem sf_eq_6 (k : Fin 24) : (slot k = 2 ∧ fibre k = 0) ↔ k = 6 := by revert k; decide
theorem sf_eq_10 (k : Fin 24) : (slot k = 3 ∧ fibre k = 1) ↔ k = 10 := by revert k; decide
theorem sf_eq_11 (k : Fin 24) : (slot k = 3 ∧ fibre k = 2) ↔ k = 11 := by revert k; decide
theorem sf_eq_12 (k : Fin 24) : (slot k = 4 ∧ fibre k = 0) ↔ k = 12 := by revert k; decide
theorem sf_eq_15 (k : Fin 24) : (slot k = 5 ∧ fibre k = 0) ↔ k = 15 := by revert k; decide
theorem sf_eq_20 (k : Fin 24) : (slot k = 6 ∧ fibre k = 2) ↔ k = 20 := by revert k; decide

theorem Nx_row_1 (x : Fin 8) : Nx 1 x = if x = 6 then (1 : ℝ) else 0 := rfl
theorem Nw_row_1 (x : Fin 8) : Nw 1 x = if x = 3 then (-1 : ℝ) else 0 := rfl
theorem Nw_row_6 (x : Fin 8) : Nw 6 x = if x = 0 then (1 : ℝ) else 0 := rfl
theorem Kmat0_row_1 (x : Fin 8) : Kmat0 1 x = if x = 2 then (1 : ℝ) else 0 := rfl
theorem Kmat0_row_2 (x : Fin 8) : Kmat0 2 x = if x = 1 then (-1 : ℝ) else 0 := rfl
theorem Kmat0_row_3 (x : Fin 8) : Kmat0 3 x = if x = 4 then (1 : ℝ) else 0 := rfl
theorem Kmat0_row_6 (x : Fin 8) : Kmat0 6 x = if x = 5 then (1 : ℝ) else 0 := rfl
theorem Kmat1_row_0 (x : Fin 8) : Kmat1 0 x = if x = 2 then (-1 : ℝ) else 0 := rfl
theorem Kmat1_row_2 (x : Fin 8) : Kmat1 2 x = if x = 0 then (1 : ℝ) else 0 := rfl
theorem Kmat1_row_3 (x : Fin 8) : Kmat1 3 x = if x = 5 then (1 : ℝ) else 0 := rfl
theorem Kmat1_row_6 (x : Fin 8) : Kmat1 6 x = if x = 4 then (-1 : ℝ) else 0 := rfl
theorem Kmat2_row_0 (x : Fin 8) : Kmat2 0 x = if x = 1 then (1 : ℝ) else 0 := rfl
theorem Kmat2_row_1 (x : Fin 8) : Kmat2 1 x = if x = 0 then (-1 : ℝ) else 0 := rfl
theorem Kmat2_row_2 (x : Fin 8) : Kmat2 2 x = if x = 7 then (1 : ℝ) else 0 := rfl
theorem Kmat2_row_6 (x : Fin 8) : Kmat2 6 x = if x = 3 then (-1 : ℝ) else 0 := rfl

theorem one8_row (s x : Fin 8) : (1 : Mat8) s x = if x = s then (1 : ℝ) else 0 := by
  simp [Matrix.one_apply, eq_comm]

theorem adT_row_0 (y : Fin 3) : adT 0 y = 0 := by fin_cases y <;> rfl
theorem adT_row_1 (y : Fin 3) : adT 1 y = if y = 2 then (-1 : ℝ) else 0 := by fin_cases y <;> rfl
theorem adT_row_2 (y : Fin 3) : adT 2 y = if y = 1 then (1 : ℝ) else 0 := by fin_cases y <;> rfl
theorem adXf_row_0 (y : Fin 3) : adXf 0 y = if y = 2 then (1 : ℝ) else 0 := by fin_cases y <;> rfl
theorem adXf_row_1 (y : Fin 3) : adXf 1 y = 0 := by fin_cases y <;> rfl
theorem adXf_row_2 (y : Fin 3) : adXf 2 y = if y = 0 then (-1 : ℝ) else 0 := by fin_cases y <;> rfl
theorem adYf_row_0 (y : Fin 3) : adYf 0 y = if y = 1 then (-1 : ℝ) else 0 := by fin_cases y <;> rfl
theorem adYf_row_1 (y : Fin 3) : adYf 1 y = if y = 0 then (1 : ℝ) else 0 := by fin_cases y <;> rfl
theorem adYf_row_2 (y : Fin 3) : adYf 2 y = 0 := by fin_cases y <;> rfl

theorem one3_row (f y : Fin 3) : (1 : Mat3) f y = if y = f then (1 : ℝ) else 0 := by
  simp [Matrix.one_apply, eq_comm]

theorem kr_ite_row (B : Mat8) (D : Mat3) (r p : Fin 24) (s : Fin 8) (f : Fin 3) (b d : ℝ)
    (hB : ∀ x : Fin 8, B (slot r) x = if x = s then b else 0)
    (hD : ∀ y : Fin 3, D (fibre r) y = if y = f then d else 0)
    (hsf : ∀ k : Fin 24, (slot k = s ∧ fibre k = f) ↔ k = p) (k : Fin 24) :
    kr B D r k = if k = p then b * d else 0 := by
  unfold kr
  rw [hB (slot k), hD (fibre k)]
  have h := hsf k
  by_cases hk : k = p
  · subst hk
    have h1 := (hsf k).mpr rfl
    simp [h1.1, h1.2]
  · have h1 : ¬(slot k = s ∧ fibre k = f) := mt h.mp hk
    by_cases hs : slot k = s
    · have hf : fibre k ≠ f := fun hf => h1 ⟨hs, hf⟩
      simp [hk, hs, hf]
    · simp [hk, hs]

theorem kr_zero_right (B : Mat8) (D : Mat3) (r : Fin 24)
    (hD : ∀ y : Fin 3, D (fibre r) y = 0) (k : Fin 24) :
    kr B D r k = 0 := by
  unfold kr
  rw [hD (fibre k), mul_zero]

theorem X_row_5 (k : Fin 24) : X 5 k = if k = 20 then (1 : ℝ) else 0 := by
  have h := kr_ite_row Nx 1 5 20 6 2 1 1 Nx_row_1 (one3_row 2) sf_eq_20 k
  simpa [X] using h

theorem Y_row_5 (k : Fin 24) : Y 5 k = if k = 11 then (-1 : ℝ) else 0 := by
  have h := kr_ite_row Nw 1 5 11 3 2 (-1) 1 Nw_row_1 (one3_row 2) sf_eq_11 k
  simpa [Y] using h

theorem Y_row_20 (k : Fin 24) : Y 20 k = if k = 2 then (1 : ℝ) else 0 := by
  have h := kr_ite_row Nw 1 20 2 0 2 1 1 Nw_row_6 (one3_row 2) sf_eq_2 k
  simpa [Y] using h

theorem L_row_5 (k : Fin 24) : L 5 k = if k = 4 then (1 : ℝ) else 0 := by
  have h := kr_ite_row 1 adT 5 4 1 1 1 1 (one8_row 1) adT_row_2 sf_eq_4 k
  simpa [L] using h

theorem L_row_4 (k : Fin 24) : L 4 k = if k = 5 then (-1 : ℝ) else 0 := by
  have h := kr_ite_row 1 adT 4 5 1 2 1 (-1) (one8_row 1) adT_row_1 sf_eq_5 k
  simpa [L] using h

theorem L_row_11 (k : Fin 24) : L 11 k = if k = 10 then (1 : ℝ) else 0 := by
  have h := kr_ite_row 1 adT 11 10 3 1 1 1 (one8_row 3) adT_row_2 sf_eq_10 k
  simpa [L] using h

theorem L_row_12 (k : Fin 24) : L 12 k = 0 :=
  kr_zero_right 1 adT 12 adT_row_0 k

theorem L_row_2 (k : Fin 24) : L 2 k = if k = 1 then (1 : ℝ) else 0 := by
  have h := kr_ite_row 1 adT 2 1 0 1 1 1 (one8_row 0) adT_row_2 sf_eq_1 k
  simpa [L] using h

theorem Tt_row_5 (k : Fin 24) : Tt0 5 k = if k = 1 then (-1 : ℝ) else 0 := by
  have h := kr_ite_row Kmat2 adT 5 1 0 1 (-1) 1 Kmat2_row_1 adT_row_2 sf_eq_1 k
  simpa [Tt0] using h

theorem Tt_row_1 (k : Fin 24) : Tt0 1 k = if k = 5 then (-1 : ℝ) else 0 := by
  have h := kr_ite_row Kmat2 adT 1 5 1 2 1 (-1) Kmat2_row_0 adT_row_1 sf_eq_5 k
  simpa [Tt0] using h

theorem Tt_row_6 (k : Fin 24) : Tt0 6 k = 0 :=
  kr_zero_right Kmat2 adT 6 adT_row_0 k

theorem Tt_row_20 (k : Fin 24) : Tt0 20 k = if k = 10 then (-1 : ℝ) else 0 := by
  have h := kr_ite_row Kmat2 adT 20 10 3 1 (-1) 1 Kmat2_row_6 adT_row_2 sf_eq_10 k
  simpa [Tt0] using h

theorem Tx_row_5 (k : Fin 24) : Tx0 5 k = if k = 6 then (-1 : ℝ) else 0 := by
  have h0 := kr_ite_row Kmat0 adXf 5 6 2 0 1 (-1) Kmat0_row_1 adXf_row_2 sf_eq_6 k
  have h1 := kr_zero_right Kmat1 adYf 5 adYf_row_2 k
  simp [Tx0, Matrix.add_apply, h0, h1]

theorem Tx_row_6 (k : Fin 24) :
    Tx0 6 k = (if k = 5 then (-1 : ℝ) else 0) + (if k = 1 then (-1 : ℝ) else 0) := by
  have h0 := kr_ite_row Kmat0 adXf 6 5 1 2 (-1) 1 Kmat0_row_2 adXf_row_0 sf_eq_5 k
  have h1 := kr_ite_row Kmat1 adYf 6 1 0 1 1 (-1) Kmat1_row_2 adYf_row_0 sf_eq_1 k
  simp [Tx0, Matrix.add_apply, h0, h1]

theorem Tx_row_1 (k : Fin 24) : Tx0 1 k = if k = 6 then (-1 : ℝ) else 0 := by
  have h0 := kr_zero_right Kmat0 adXf 1 adXf_row_1 k
  have h1 := kr_ite_row Kmat1 adYf 1 6 2 0 (-1) 1 Kmat1_row_0 adYf_row_1 sf_eq_6 k
  simp [Tx0, Matrix.add_apply, h0, h1]

theorem Tx_row_20 (k : Fin 24) : Tx0 20 k = if k = 15 then (-1 : ℝ) else 0 := by
  have h0 := kr_ite_row Kmat0 adXf 20 15 5 0 1 (-1) Kmat0_row_6 adXf_row_2 sf_eq_15 k
  have h1 := kr_zero_right Kmat1 adYf 20 adYf_row_2 k
  simp [Tx0, Matrix.add_apply, h0, h1]

theorem Tx_row_11 (k : Fin 24) : Tx0 11 k = if k = 12 then (-1 : ℝ) else 0 := by
  have h0 := kr_ite_row Kmat0 adXf 11 12 4 0 1 (-1) Kmat0_row_3 adXf_row_2 sf_eq_12 k
  have h1 := kr_zero_right Kmat1 adYf 11 adYf_row_2 k
  simp [Tx0, Matrix.add_apply, h0, h1]

theorem Tx_row_10 (k : Fin 24) : Tx0 10 k = if k = 15 then (1 : ℝ) else 0 := by
  have h0 := kr_zero_right Kmat0 adXf 10 adXf_row_1 k
  have h1 := kr_ite_row Kmat1 adYf 10 15 5 0 1 1 Kmat1_row_3 adYf_row_1 sf_eq_15 k
  simp [Tx0, Matrix.add_apply, h0, h1]

theorem j_row_1 (x : Fin 8) : j 1 x = 0 := by
  rw [j_table]
  fin_cases x <;> rfl

theorem G_row_5_ite (k : Fin 24) : G 5 k = if k = 4 then (1 : ℝ) else 0 := by
  simp only [G, Matrix.add_apply, kr, slot_5, j_row_1, zero_mul, zero_add, L_row_5]

theorem G_row_4_ite (k : Fin 24) : G 4 k = if k = 5 then (-1 : ℝ) else 0 := by
  simp only [G, Matrix.add_apply, kr, slot_4, j_row_1, zero_mul, zero_add, L_row_4]

theorem mul_ite_row (M N : Mat24) (r p : Fin 24) (c : ℝ)
    (hM : ∀ k : Fin 24, M r k = if k = p then c else 0) (k : Fin 24) :
    (M * N) r k = c * N p k := by
  simp only [Matrix.mul_apply, hM, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem mul_zero_row (M N : Mat24) (r : Fin 24)
    (hM : ∀ k : Fin 24, M r k = 0) (k : Fin 24) :
    (M * N) r k = 0 := by
  simp only [Matrix.mul_apply, hM, zero_mul, Finset.sum_const_zero]

theorem ite_neg_one (P : Prop) [Decidable P] :
    (if P then (-1 : ℝ) else 0) = -(if P then (1 : ℝ) else 0) := by
  split_ifs <;> ring

theorem ite_two (P : Prop) [Decidable P] :
    (if P then (2 : ℝ) else 0) = 2 * (if P then (1 : ℝ) else 0) := by
  split_ifs <;> ring

theorem ite_eight (P : Prop) [Decidable P] :
    (if P then (8 : ℝ) else 0) = 8 * (if P then (1 : ℝ) else 0) := by
  split_ifs <;> ring

theorem ite_16 (P : Prop) [Decidable P] :
    (if P then (16 : ℝ) else 0) = 16 * (if P then (1 : ℝ) else 0) := by
  split_ifs <;> ring

theorem ite_32_3 (P : Prop) [Decidable P] :
    (if P then (32 / 3 : ℝ) else 0) = (32 / 3) * (if P then (1 : ℝ) else 0) := by
  split_ifs <;> ring

theorem ite_neg_16_3 (P : Prop) [Decidable P] :
    (if P then (-16 / 3 : ℝ) else 0) = (-16 / 3) * (if P then (1 : ℝ) else 0) := by
  split_ifs <;> ring

theorem ite_neg_32_3 (P : Prop) [Decidable P] :
    (if P then (-32 / 3 : ℝ) else 0) = (-32 / 3) * (if P then (1 : ℝ) else 0) := by
  split_ifs <;> ring

theorem N_row_5 (h r : ℝ) (c : Fin 24) :
    ZPN209.litN h r 5 c =
      r ^ 4 * (if c = 5 then (2 : ℝ) else 0) +
      (r ^ 2 * h ^ 2) * (if c = 5 then (8 : ℝ) else 0) +
      (r * h ^ 3) * ((if c = 10 then (32 / 3 : ℝ) else 0) + (if c = 15 then (-16 / 3 : ℝ) else 0)) +
      h ^ 4 * ((if c = 1 then (-32 / 3 : ℝ) else 0) + (if c = 5 then (16 : ℝ) else 0)) := by
  have hnf := congrFun (congrFun (CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r) 5) c
  change ZPN209.litN h r 5 c =
    (r ^ 4 • ((Tx0 + Tt0) + (Tx0 + Tt0) * (Tx0 + Tt0)) +
     (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx0 + (4 : ℝ) • ((Tx0 + Tt0) * Tt0 + Tt0 * (Tx0 + Tt0))) +
     (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx0) -
       (16 / 3 : ℝ) • (X * Tt0) + (8 / 3 : ℝ) • (Y * (L * Tx0 - Tx0 * L))) +
     h ^ 4 • ((16 / 3 : ℝ) • Tt0 - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt0 * Tt0))) 5 c at hnf
  rw [hnf]
  have hTxTx : (Tx0 * Tx0) 5 c = (-1 : ℝ) * Tx0 6 c := mul_ite_row Tx0 Tx0 5 6 (-1) Tx_row_5 c
  have hTxTt : (Tx0 * Tt0) 5 c = (-1 : ℝ) * Tt0 6 c := mul_ite_row Tx0 Tt0 5 6 (-1) Tx_row_5 c
  have hTtTx : (Tt0 * Tx0) 5 c = (-1 : ℝ) * Tx0 1 c := mul_ite_row Tt0 Tx0 5 1 (-1) Tt_row_5 c
  have hTtTt : (Tt0 * Tt0) 5 c = (-1 : ℝ) * Tt0 1 c := mul_ite_row Tt0 Tt0 5 1 (-1) Tt_row_5 c
  have hYL5 : (Y * L) 5 c = (-1 : ℝ) * L 11 c := mul_ite_row Y L 5 11 (-1) Y_row_5 c
  have hXTx : (X * Tx0) 5 c = (1 : ℝ) * Tx0 20 c := mul_ite_row X Tx0 5 20 1 X_row_5 c
  have hXTt : (X * Tt0) 5 c = (1 : ℝ) * Tt0 20 c := mul_ite_row X Tt0 5 20 1 X_row_5 c
  have hY_LTx : (Y * (L * Tx0 - Tx0 * L)) 5 c = (-1 : ℝ) * ((L * Tx0) 11 c - (Tx0 * L) 11 c) := by
    rw [mul_ite_row Y (L * Tx0 - Tx0 * L) 5 11 (-1) Y_row_5 c, Matrix.sub_apply]
  have hLTx11 : (L * Tx0) 11 c = (1 : ℝ) * Tx0 10 c := mul_ite_row L Tx0 11 10 1 L_row_11 c
  have hTxL11 : (Tx0 * L) 11 c = (-1 : ℝ) * L 12 c := mul_ite_row Tx0 L 11 12 (-1) Tx_row_11 c
  have hXYL : (X * Y * L) 5 c = (1 : ℝ) * ((1 : ℝ) * L 2 c) := by
    rw [Matrix.mul_assoc, mul_ite_row X (Y * L) 5 20 1 X_row_5 c, mul_ite_row Y L 20 2 1 Y_row_20 c]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_add, Matrix.add_mul,
    hTxTx, hTxTt, hTtTx, hTtTt, hYL5, hXTx, hXTt, hY_LTx, hLTx11, hTxL11, hXYL,
    Tx_row_5, Tx_row_6, Tx_row_1, Tx_row_20, Tx_row_10,
    Tt_row_5, Tt_row_1, Tt_row_6, Tt_row_20,
    L_row_11, L_row_12, L_row_2,
    ite_neg_one, ite_two, ite_eight, ite_16, ite_32_3, ite_neg_16_3, ite_neg_32_3]
  ring

noncomputable def Gc0 : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)

noncomputable def rho0 (A : Matrix (Fin 24) (Fin 24) ℂ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  Fin.addCases
    (fun r : Fin 24 => Fin.addCases
      (fun q : Fin 24 => (A r q).re)
      (fun q : Fin 24 => -(A r q).im) j)
    (fun r : Fin 24 => Fin.addCases
      (fun q : Fin 24 => (A r q).im)
      (fun q : Fin 24 => (A r q).re) j) i

theorem IGL_entry_5 (k : Fin 24) :
    (Complex.I • ((1 - Complex.I • Gc0) * CPhysOutputHermitianSymmetries134.lift L)) 5 k =
      ((if k = 5 then (-1 : ℝ) else 0 : ℝ) : ℂ) +
      Complex.I * ((if k = 4 then (1 : ℝ) else 0 : ℝ) : ℂ) := by
  rw [Matrix.smul_apply, Matrix.mul_apply, Fintype.sum_eq_add (5 : Fin 24) (4 : Fin 24) (by decide)]
  · simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Gc0,
      CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      G_row_5_ite, L_row_5, L_row_4, smul_eq_mul]
    rcases eq_or_ne k 5 with rfl | h5
    · simp
    rcases eq_or_ne k 4 with rfl | h4
    · simp
    · simp [h5, h4]
  · intro m hm
    have hm5 : ¬((5 : Fin 24) = m) := fun h => hm.1 h.symm
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Gc0, G_row_5_ite, hm5, hm.2]

theorem LL_entry_5 (k : Fin 24) :
    (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 5 k =
      ((if k = 5 then (-1 : ℝ) else 0 : ℝ) : ℂ) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (4 : Fin 24)]
  · simp only [CPhysOutputHermitianSymmetries134.lift, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      L_row_5, L_row_4, if_true]
    split_ifs <;> simp
  · intro m hm
    simp [CPhysOutputHermitianSymmetries134.lift, L_row_5, hm]

theorem ca_eq_1 (c : Fin 24) : (Fin.castAdd 24 c = (1 : Fin (24 + 24))) ↔ c = 1 := by revert c; decide
theorem ca_eq_4 (c : Fin 24) : (Fin.castAdd 24 c = (4 : Fin (24 + 24))) ↔ c = 4 := by revert c; decide
theorem ca_eq_5 (c : Fin 24) : (Fin.castAdd 24 c = (5 : Fin (24 + 24))) ↔ c = 5 := by revert c; decide
theorem ca_eq_10 (c : Fin 24) : (Fin.castAdd 24 c = (10 : Fin (24 + 24))) ↔ c = 10 := by revert c; decide
theorem ca_eq_15 (c : Fin 24) : (Fin.castAdd 24 c = (15 : Fin (24 + 24))) ↔ c = 15 := by revert c; decide
theorem ca_eq_25 (c : Fin 24) : (Fin.castAdd 24 c = (25 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem ca_eq_28 (c : Fin 24) : (Fin.castAdd 24 c = (28 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem ca_eq_29 (c : Fin 24) : (Fin.castAdd 24 c = (29 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem ca_eq_34 (c : Fin 24) : (Fin.castAdd 24 c = (34 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem ca_eq_39 (c : Fin 24) : (Fin.castAdd 24 c = (39 : Fin (24 + 24))) ↔ False := by revert c; decide

theorem na_eq_1 (c : Fin 24) : (Fin.natAdd 24 c = (1 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem na_eq_4 (c : Fin 24) : (Fin.natAdd 24 c = (4 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem na_eq_5 (c : Fin 24) : (Fin.natAdd 24 c = (5 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem na_eq_10 (c : Fin 24) : (Fin.natAdd 24 c = (10 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem na_eq_15 (c : Fin 24) : (Fin.natAdd 24 c = (15 : Fin (24 + 24))) ↔ False := by revert c; decide
theorem na_eq_25 (c : Fin 24) : (Fin.natAdd 24 c = (25 : Fin (24 + 24))) ↔ c = 1 := by revert c; decide
theorem na_eq_28 (c : Fin 24) : (Fin.natAdd 24 c = (28 : Fin (24 + 24))) ↔ c = 4 := by revert c; decide
theorem na_eq_29 (c : Fin 24) : (Fin.natAdd 24 c = (29 : Fin (24 + 24))) ↔ c = 5 := by revert c; decide
theorem na_eq_34 (c : Fin 24) : (Fin.natAdd 24 c = (34 : Fin (24 + 24))) ↔ c = 10 := by revert c; decide
theorem na_eq_39 (c : Fin 24) : (Fin.natAdd 24 c = (39 : Fin (24 + 24))) ↔ c = 15 := by revert c; decide

theorem rho0_N_row_5 (h r : ℝ) (j : Fin (24 + 24)) :
    rho0 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h r)) 5 j =
      r ^ 4 * (if j = 5 then (2 : ℝ) else 0) +
      (r ^ 2 * h ^ 2) * (if j = 5 then (8 : ℝ) else 0) +
      (r * h ^ 3) * ((if j = 10 then (32 / 3 : ℝ) else 0) + (if j = 15 then (-16 / 3 : ℝ) else 0)) +
      h ^ 4 * ((if j = 1 then (-32 / 3 : ℝ) else 0) + (if j = 5 then (16 : ℝ) else 0)) := by
  change rho0 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h r)) (Fin.castAdd 24 5) j = _
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · simp only [rho0, Fin.addCases_left, CPhysOutputHermitianSymmetries134.lift,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re, N_row_5,
      ca_eq_1, ca_eq_5, ca_eq_10, ca_eq_15]
  · simp only [rho0, Fin.addCases_left, Fin.addCases_right, CPhysOutputHermitianSymmetries134.lift,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im, neg_zero,
      na_eq_1, na_eq_5, na_eq_10, na_eq_15, if_false, mul_zero, add_zero]

theorem rho0_N_row_29 (h r : ℝ) (j : Fin (24 + 24)) :
    rho0 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h r)) 29 j =
      r ^ 4 * (if j = 29 then (2 : ℝ) else 0) +
      (r ^ 2 * h ^ 2) * (if j = 29 then (8 : ℝ) else 0) +
      (r * h ^ 3) * ((if j = 34 then (32 / 3 : ℝ) else 0) + (if j = 39 then (-16 / 3 : ℝ) else 0)) +
      h ^ 4 * ((if j = 25 then (-32 / 3 : ℝ) else 0) + (if j = 29 then (16 : ℝ) else 0)) := by
  change rho0 (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h r)) (Fin.natAdd 24 5) j = _
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · simp only [rho0, Fin.addCases_left, Fin.addCases_right, CPhysOutputHermitianSymmetries134.lift,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_im,
      ca_eq_25, ca_eq_29, ca_eq_34, ca_eq_39, if_false, mul_zero, add_zero]
  · simp only [rho0, Fin.addCases_right, CPhysOutputHermitianSymmetries134.lift,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_re, N_row_5,
      na_eq_25, na_eq_29, na_eq_34, na_eq_39]

theorem rho0_IGL_row_5 (j : Fin (24 + 24)) :
    rho0 (Complex.I • ((1 - Complex.I • Gc0) * CPhysOutputHermitianSymmetries134.lift L)) 5 j =
      (if j = 5 then (-1 : ℝ) else 0) + (if j = 28 then (-1 : ℝ) else 0) := by
  change rho0 (Complex.I • ((1 - Complex.I • Gc0) * CPhysOutputHermitianSymmetries134.lift L)) (Fin.castAdd 24 5) j = _
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · simp only [rho0, Fin.addCases_left, IGL_entry_5, ca_eq_5, ca_eq_28, if_false, add_zero]
    split_ifs <;> simp
  · simp only [rho0, Fin.addCases_left, Fin.addCases_right, IGL_entry_5, na_eq_5, na_eq_28, if_false, zero_add]
    split_ifs <;> simp

theorem rho0_IGL_row_29 (j : Fin (24 + 24)) :
    rho0 (Complex.I • ((1 - Complex.I • Gc0) * CPhysOutputHermitianSymmetries134.lift L)) 29 j =
      (if j = 4 then (1 : ℝ) else 0) + (if j = 29 then (-1 : ℝ) else 0) := by
  change rho0 (Complex.I • ((1 - Complex.I • Gc0) * CPhysOutputHermitianSymmetries134.lift L)) (Fin.natAdd 24 5) j = _
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · simp only [rho0, Fin.addCases_left, Fin.addCases_right, IGL_entry_5, ca_eq_4, ca_eq_29, if_false, add_zero]
    split_ifs <;> simp
  · simp only [rho0, Fin.addCases_right, IGL_entry_5, na_eq_4, na_eq_29, if_false, zero_add]
    split_ifs <;> simp

theorem rho0_LL_row_5 (j : Fin (24 + 24)) :
    rho0 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 5 j =
      if j = 5 then (-1 : ℝ) else 0 := by
  change rho0 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) (Fin.castAdd 24 5) j = _
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · simp only [rho0, Fin.addCases_left, LL_entry_5, ca_eq_5]
    split_ifs <;> simp
  · simp only [rho0, Fin.addCases_left, Fin.addCases_right, LL_entry_5, na_eq_5, if_false]
    split_ifs <;> simp

theorem rho0_LL_row_29 (j : Fin (24 + 24)) :
    rho0 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) 29 j =
      if j = 29 then (-1 : ℝ) else 0 := by
  change rho0 (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) (Fin.natAdd 24 5) j = _
  refine Fin.addCases (fun c => ?_) (fun c => ?_) j
  · simp only [rho0, Fin.addCases_left, Fin.addCases_right, LL_entry_5, ca_eq_29, if_false]
    split_ifs <;> simp
  · simp only [rho0, Fin.addCases_right, LL_entry_5, na_eq_29]
    split_ifs <;> simp

end Dense05
