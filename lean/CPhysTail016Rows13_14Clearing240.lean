import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import K016Cert
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016Rows13_14Clearing240

/-! Row 13 core: verbatim copy of the accepted body of `CPhysTail016Row13Clearing237` (work/parallel-kw/mw43-s16r13239-627-e62cb2/src/CPhysTail016Row13Clearing237.lean). -/
namespace Row13Core
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 13 and 37 of the realified literal residual against B016.Q016.
Row 37 = natAdd 24 13 reads the same complex row R4 13. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r13 : ∀ j : Fin 24, Tx 13 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r13 : ∀ j : Fin 24, Tt 13 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r13 : ∀ j : Fin 24, (Tx + Tt) 13 j = (if j = 17 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r13, tt_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r17 : ∀ j : Fin 24, Tx 17 j = (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r17 : ∀ j : Fin 24, Tt 17 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r17 : ∀ j : Fin 24, (Tx + Tt) 17 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r17, tt_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r18 : ∀ j : Fin 24, Tx 18 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r18 : ∀ j : Fin 24, Tt 18 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r18 : ∀ j : Fin 24, (Tx + Tt) 18 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r18, tt_r18]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_t_r13 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 13 j = (if j = 13 then (2 : ℝ) else 0) + (if j = 17 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r17, t_r18]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r13 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 13 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r17, tt_r18]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r13 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 13 j = (if j = 13 then (1 : ℝ) else 0) + (if j = 18 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r13 : ∀ j : Fin 24, Y 13 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r7 : ∀ j : Fin 24, L 7 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r13 : ∀ j : Fin 24, (Y * L) 13 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r7]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r13 : ∀ j : Fin 24, X 13 j = (if j = 22 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r22 : ∀ j : Fin 24, Tx 22 j = (if j = 3 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r13 : ∀ j : Fin 24, (X * Tx) 13 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r22 : ∀ j : Fin 24, Tt 22 j = (if j = 8 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r13 : ∀ j : Fin 24, (X * Tt) 13 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r8 : ∀ j : Fin 24, Tx 8 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r7 : ∀ j : Fin 24, (L * Tx) 7 j = (if j = 3 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r7 : ∀ j : Fin 24, Tx 7 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r0 : ∀ j : Fin 24, L 0 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r7 : ∀ j : Fin 24, (Tx * L) 7 j = 0 := by
  intro j
  rw [mul_row tx_r7]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r0]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r7 : ∀ j : Fin 24, (L * Tx - Tx * L) 7 j = (if j = 3 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r7, mul_tx_l_r7]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r13 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 13 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r7]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r22 : ∀ j : Fin 24, Y 22 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r13 : ∀ j : Fin 24, (X * Y) 13 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r22]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r16 : ∀ j : Fin 24, L 16 j = (if j = 17 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r13 : ∀ j : Fin 24, (X * Y * L) 13 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r13 : ∀ j : Fin 24, (Tt * Tt) 13 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r13]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r14 : ∀ j : Fin 24, L 14 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r13 : ∀ j : Fin 24, L 13 j = (if j = 14 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r13 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 13 j =
    (if j = 3 then 16*h ^ 3*r/3 else 0) +
    (if j = 13 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) +
    (if j = 17 then 2*r ^ 4 else 0) +
    (if j = 18 then 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r13, tt_r13, t_r13, tx_r17, tt_r17, t_r17, tx_r18, tt_r18, t_r18, mul_t_t_r13, mul_t_tt_r13, mul_tt_t_r13, y_r13, l_r7, mul_y_l_r13, x_r13, tx_r22, mul_x_tx_r13, tt_r22, mul_x_tt_r13, tx_r8, mul_l_tx_r7, tx_r7, l_r0, mul_tx_l_r7, sub_mul_l_tx_mul_tx_l_r7, mul_y_sub_mul_l_tx_mul_tx_l_r13, y_r22, mul_x_y_r13, l_r16, mul_mul_x_y_l_r13, mul_tt_tt_r13, l_r14, l_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side: slot 4 has a zero `j`-row, so `G = L` on rows 13 and 14. -/

theorem j4 : ∀ m : Fin 8, KWCPhys363.j 4 m = 0 := by
  intro m
  fin_cases m
  exacts [KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2,
    KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5,
    KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7]

theorem g_eq_l (i : Fin 24) (hi : slot i = 4) (k : Fin 24) : G i k = L i k := by
  simp only [G, Matrix.add_apply, kr, hi, j4, zero_mul, zero_add]

theorem slot13 : slot (13 : Fin 24) = 4 := Fin.ext rfl
theorem slot14 : slot (14 : Fin 24) = 4 := Fin.ext rfl

theorem g_c13 (k : Fin 24) : G k 13 = -L 13 k := by
  have hs := congrArg (fun A : Mat24 => A 13 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  rw [hs, g_eq_l 13 slot13]

theorem l_c13 : ∀ j : Fin 24, L j 13 = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r13 (b : ℝ) (j : Fin 24) : mode b 13 j =
    (if j = 13 then 4 * Complex.I else 0) + (if j = 14 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_eq_l 13 slot13, l_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r14 (b : ℝ) (j : Fin 24) : mode b 14 j =
    (if j = 14 then 4 * Complex.I else 0) + (if j = 13 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_eq_l 14 slot14, l_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c13 (b : ℝ) (k : Fin 24) : mode b k 13 =
    (if k = 13 then 4 * Complex.I else 0) + (if k = 14 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c13, l_r13, l_c13]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r13 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 13 j =
      (if j = 13 then ((16 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 14 then ((8 * (1 + b) : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 13 j =
      star (4 * Complex.I) * mode b 13 j + star (((1 + b : ℝ) : ℂ)) * mode b 14 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c13, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r13, mode_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its row 13. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def c3 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 3*s h/3)
noncomputable def dg (h : ℝ) : ℝ :=
  (p h)⁻¹ * (16 + (1 + a h) ^ 2 - 17 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 4 + 8*h ^ 2*s h ^ 2 + 2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def ei (h : ℝ) : ℝ := (p h)⁻¹ * (8 * (1 + a h) - 1 / 2)
noncomputable def c17 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (2*s h ^ 4)
noncomputable def c18 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (8*h ^ 2*s h ^ 2 + 2*s h ^ 4)

theorem residual_r13 (h : ℝ) (j : Fin 24) : residual h 13 j =
    (if j = 3 then (c3 h : ℂ) else 0) + (if j = 13 then (dg h : ℂ) else 0) + (if j = 14 then (ei h : ℂ) * Complex.I else 0) + (if j = 17 then (c17 h : ℂ) else 0) + (if j = 18 then (c18 h : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r13, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r13, Matrix.one_apply]
  by_cases e3 : j = 3
  · subst e3
    simp only [if_true, if_neg (show ¬ (((3 : Fin 24)) = 13) by decide), if_neg (show ¬ (((3 : Fin 24)) = 14) by decide), if_neg (show ¬ (((3 : Fin 24)) = 17) by decide), if_neg (show ¬ (((3 : Fin 24)) = 18) by decide), if_neg (show ¬ (((13 : Fin 24)) = 3) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 17) by decide), if_neg (show ¬ (((13 : Fin 24)) = 18) by decide), if_neg (show ¬ (((14 : Fin 24)) = 3) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 17) by decide), if_neg (show ¬ (((14 : Fin 24)) = 18) by decide), if_neg (show ¬ (((17 : Fin 24)) = 3) by decide), if_neg (show ¬ (((17 : Fin 24)) = 13) by decide), if_neg (show ¬ (((17 : Fin 24)) = 14) by decide), if_neg (show ¬ (((17 : Fin 24)) = 18) by decide), if_neg (show ¬ (((18 : Fin 24)) = 3) by decide), if_neg (show ¬ (((18 : Fin 24)) = 13) by decide), if_neg (show ¬ (((18 : Fin 24)) = 14) by decide), if_neg (show ¬ (((18 : Fin 24)) = 17) by decide)]
    simp only [c3]; push_cast; ring
  by_cases e13 : j = 13
  · subst e13
    simp only [if_true, if_neg (show ¬ (((3 : Fin 24)) = 13) by decide), if_neg (show ¬ (((3 : Fin 24)) = 14) by decide), if_neg (show ¬ (((3 : Fin 24)) = 17) by decide), if_neg (show ¬ (((3 : Fin 24)) = 18) by decide), if_neg (show ¬ (((13 : Fin 24)) = 3) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 17) by decide), if_neg (show ¬ (((13 : Fin 24)) = 18) by decide), if_neg (show ¬ (((14 : Fin 24)) = 3) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 17) by decide), if_neg (show ¬ (((14 : Fin 24)) = 18) by decide), if_neg (show ¬ (((17 : Fin 24)) = 3) by decide), if_neg (show ¬ (((17 : Fin 24)) = 13) by decide), if_neg (show ¬ (((17 : Fin 24)) = 14) by decide), if_neg (show ¬ (((17 : Fin 24)) = 18) by decide), if_neg (show ¬ (((18 : Fin 24)) = 3) by decide), if_neg (show ¬ (((18 : Fin 24)) = 13) by decide), if_neg (show ¬ (((18 : Fin 24)) = 14) by decide), if_neg (show ¬ (((18 : Fin 24)) = 17) by decide)]
    simp only [dg]; push_cast; ring
  by_cases e14 : j = 14
  · subst e14
    simp only [if_true, if_neg (show ¬ (((3 : Fin 24)) = 13) by decide), if_neg (show ¬ (((3 : Fin 24)) = 14) by decide), if_neg (show ¬ (((3 : Fin 24)) = 17) by decide), if_neg (show ¬ (((3 : Fin 24)) = 18) by decide), if_neg (show ¬ (((13 : Fin 24)) = 3) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 17) by decide), if_neg (show ¬ (((13 : Fin 24)) = 18) by decide), if_neg (show ¬ (((14 : Fin 24)) = 3) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 17) by decide), if_neg (show ¬ (((14 : Fin 24)) = 18) by decide), if_neg (show ¬ (((17 : Fin 24)) = 3) by decide), if_neg (show ¬ (((17 : Fin 24)) = 13) by decide), if_neg (show ¬ (((17 : Fin 24)) = 14) by decide), if_neg (show ¬ (((17 : Fin 24)) = 18) by decide), if_neg (show ¬ (((18 : Fin 24)) = 3) by decide), if_neg (show ¬ (((18 : Fin 24)) = 13) by decide), if_neg (show ¬ (((18 : Fin 24)) = 14) by decide), if_neg (show ¬ (((18 : Fin 24)) = 17) by decide)]
    simp only [ei]; push_cast; ring
  by_cases e17 : j = 17
  · subst e17
    simp only [if_true, if_neg (show ¬ (((3 : Fin 24)) = 13) by decide), if_neg (show ¬ (((3 : Fin 24)) = 14) by decide), if_neg (show ¬ (((3 : Fin 24)) = 17) by decide), if_neg (show ¬ (((3 : Fin 24)) = 18) by decide), if_neg (show ¬ (((13 : Fin 24)) = 3) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 17) by decide), if_neg (show ¬ (((13 : Fin 24)) = 18) by decide), if_neg (show ¬ (((14 : Fin 24)) = 3) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 17) by decide), if_neg (show ¬ (((14 : Fin 24)) = 18) by decide), if_neg (show ¬ (((17 : Fin 24)) = 3) by decide), if_neg (show ¬ (((17 : Fin 24)) = 13) by decide), if_neg (show ¬ (((17 : Fin 24)) = 14) by decide), if_neg (show ¬ (((17 : Fin 24)) = 18) by decide), if_neg (show ¬ (((18 : Fin 24)) = 3) by decide), if_neg (show ¬ (((18 : Fin 24)) = 13) by decide), if_neg (show ¬ (((18 : Fin 24)) = 14) by decide), if_neg (show ¬ (((18 : Fin 24)) = 17) by decide)]
    simp only [c17]; push_cast; ring
  by_cases e18 : j = 18
  · subst e18
    simp only [if_true, if_neg (show ¬ (((3 : Fin 24)) = 13) by decide), if_neg (show ¬ (((3 : Fin 24)) = 14) by decide), if_neg (show ¬ (((3 : Fin 24)) = 17) by decide), if_neg (show ¬ (((3 : Fin 24)) = 18) by decide), if_neg (show ¬ (((13 : Fin 24)) = 3) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 17) by decide), if_neg (show ¬ (((13 : Fin 24)) = 18) by decide), if_neg (show ¬ (((14 : Fin 24)) = 3) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 17) by decide), if_neg (show ¬ (((14 : Fin 24)) = 18) by decide), if_neg (show ¬ (((17 : Fin 24)) = 3) by decide), if_neg (show ¬ (((17 : Fin 24)) = 13) by decide), if_neg (show ¬ (((17 : Fin 24)) = 14) by decide), if_neg (show ¬ (((17 : Fin 24)) = 18) by decide), if_neg (show ¬ (((18 : Fin 24)) = 3) by decide), if_neg (show ¬ (((18 : Fin 24)) = 13) by decide), if_neg (show ¬ (((18 : Fin 24)) = 14) by decide), if_neg (show ¬ (((18 : Fin 24)) = 17) by decide)]
    simp only [c18]; push_cast; ring
  simp only [e3, e13, e14, e17, e18, Ne.symm e13, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r13 (h : ℝ) (j : Fin (24+24)) : realification h 13 j =
    if j = 3 then c3 h else if j = 13 then dg h else if j = 17 then c17 h else if j = 18 then c18 h else if j = 24 then 0 else if j = 33 then 0 else if j = 38 then -ei h else if j = 40 then 0 else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 13 b).re)
    (fun b : Fin 24 => -(residual h 13 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r13, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r37 (h : ℝ) (j : Fin (24+24)) : realification h 37 j =
    if j = 0 then 0 else if j = 9 then 0 else if j = 14 then ei h else if j = 16 then 0 else if j = 27 then c3 h else if j = 37 then dg h else if j = 41 then c17 h else if j = 42 then c18 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 13 b).im)
    (fun b : Fin 24 => (residual h 13 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r13, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 13 and 37 (kernel-decided list identities, all 48 columns). -/

noncomputable def q13_3 (z : ℝ) : ℝ := (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13
noncomputable def q13_13 (z : ℝ) : ℝ := (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16
noncomputable def q13_17 (z : ℝ) : ℝ := (288)*z^0 + (-1152)*z^2 + (1152)*z^4 + (1152)*z^6 + (-2880)*z^8 + (1152)*z^10 + (1152)*z^12 + (-1152)*z^14 + (288)*z^16
noncomputable def q13_18 (z : ℝ) : ℝ := (288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16
noncomputable def q13_38 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q37_14 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q37_27 (z : ℝ) : ℝ := (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13
noncomputable def q37_37 (z : ℝ) : ℝ := (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16
noncomputable def q37_41 (z : ℝ) : ℝ := (288)*z^0 + (-1152)*z^2 + (1152)*z^4 + (1152)*z^6 + (-2880)*z^8 + (1152)*z^10 + (1152)*z^12 + (-1152)*z^14 + (288)*z^16
noncomputable def q37_42 (z : ℝ) : ℝ := (288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16

theorem q_list13 : ∀ j : Fin (24+24), B557.pget B016.Q016 13 j.val =
    if j = 3 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 13 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 17 then [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] else if j = 18 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 24 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 33 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 38 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 40 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_list37 : ∀ j : Fin (24+24), B557.pget B016.Q016 37 j.val =
    if j = 0 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 9 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 14 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 16 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 27 then [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] else if j = 37 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 41 then [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] else if j = 42 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, 0, 6144, 0, -6144, 0, -12288, 0, 12288, 0, 6144, 0, -6144, 0, 0, 0] z = (6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [288, 0, -1152, 0, 1152, 0, 1152, 0, -2880, 0, 1152, 0, 1152, 0, -1152, 0, 288] z = (288)*z^0 + (-1152)*z^2 + (1152)*z^4 + (1152)*z^6 + (-2880)*z^8 + (1152)*z^10 + (1152)*z^12 + (-1152)*z^14 + (288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] z = (288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l6 (z : ℝ) : B557.pev [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] z = (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row13 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 13 j.val) z =
    if j = 3 then ((6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13) else if j = 13 then ((297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16) else if j = 17 then ((288)*z^0 + (-1152)*z^2 + (1152)*z^4 + (1152)*z^6 + (-2880)*z^8 + (1152)*z^10 + (1152)*z^12 + (-1152)*z^14 + (288)*z^16) else if j = 18 then ((288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16) else if j = 24 then (0) else if j = 33 then (0) else if j = 38 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 40 then (0) else 0 := by
  rw [q_list13]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

theorem q_row37 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 37 j.val) z =
    if j = 0 then (0) else if j = 9 then (0) else if j = 14 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 16 then (0) else if j = 27 then ((6144)*z^3 + (-6144)*z^5 + (-12288)*z^7 + (12288)*z^9 + (6144)*z^11 + (-6144)*z^13) else if j = 37 then ((297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16) else if j = 41 then ((288)*z^0 + (-1152)*z^2 + (1152)*z^4 + (1152)*z^6 + (-2880)*z^8 + (1152)*z^10 + (1152)*z^12 + (-1152)*z^14 + (288)*z^16) else if j = 42 then ((288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16) else 0 := by
  rw [q_list37]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

noncomputable def scale (z : ℝ) : ℝ := 64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

/-- Strict half-angle chart, proved here from the literal p, s, q. -/
theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 ∧
    s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) ∧
    q (2 * z / (1 + z ^ 2)) = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hp : p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
    unfold p; field_simp; ring
  refine ⟨hp, ?_, ?_⟩
  · unfold s; rw [hp]
    apply Real.sqrt_sq
    have hb : 0 ≤ 1 - z ^ 2 := by nlinarith
    positivity
  · unfold q; field_simp; ring

theorem clear_all (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    scale z * (c3 h) = q13_3 z ∧ scale z * (dg h) = q13_13 z ∧ scale z * (c17 h) = q13_17 z ∧ scale z * (c18 h) = q13_18 z ∧ scale z * (-ei h) = q13_38 z ∧ scale z * (ei h) = q37_14 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [dg, ei, c3, c17, c18, ha, hp, hs, hq, h, scale,
    q13_3, q13_13, q13_17, q13_18, q13_38, q37_14]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 13 ∨ i.val = 37) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (13 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 13 j.val) z = _
    rw [q_row13, real_r13]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q13_3, q13_13, q13_17, q13_18, q13_38, q37_14, q37_27, q37_37, q37_41, q37_42]
  · have he : i = (37 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 37 j.val) z = _
    rw [q_row37, real_r37]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q13_3, q13_13, q13_17, q13_18, q13_38, q37_14, q37_27, q37_37, q37_41, q37_42]

theorem literal_tail016_row_13
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 13 ∨ i.val = 37) :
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
    simp only [Ar, hR]
    rfl
  rw [hA]
  exact rows_reduced z hz0 hz1 i j hi

end Row13Core

/-! Row 14 core: verbatim copy of the accepted body of `CPhysTail016Row14Clearing237` (work/parallel-kw/mw43-s16r14239-627-7a8485/src/CPhysTail016Row14Clearing237.lean). -/
namespace Row14Core
open CPhysOutputHermitianSymmetries134 (lift)

/-! Rows 14 and 38 of the realified literal residual against B016.Q016.
Row 38 = natAdd 24 14 reads the same complex row R4 14. Sparse rows are proved from the
literal signed matrices; the meridian numerator row uses the accepted NWF normal form. -/

noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT

theorem mul_row {A B : Mat24} {i : Fin 24} {f : Fin 24 → ℝ}
    (hA : ∀ k, A i k = f k) (j : Fin 24) : (A * B) i j = ∑ k, f k * B k j := by
  rw [Matrix.mul_apply]
  simp only [hA]

theorem tx_r14 : ∀ j : Fin 24, Tx 14 j = (if j = 9 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r14 : ∀ j : Fin 24, Tt 14 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r14 : ∀ j : Fin 24, (Tx + Tt) 14 j = (if j = 9 then (1 : ℝ) else 0) + (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r14, tt_r14]

theorem tx_r9 : ∀ j : Fin 24, Tx 9 j = (if j = 14 then (1 : ℝ) else 0) + (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r9 : ∀ j : Fin 24, Tt 9 j = 0 := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r9 : ∀ j : Fin 24, (Tx + Tt) 9 j = (if j = 14 then (1 : ℝ) else 0) + (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r9, tt_r9]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r16 : ∀ j : Fin 24, Tx 16 j = (if j = 9 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r16 : ∀ j : Fin 24, Tt 16 j = (if j = 14 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem t_r16 : ∀ j : Fin 24, (Tx + Tt) 16 j = (if j = 9 then (-1 : ℝ) else 0) + (if j = 14 then (-1 : ℝ) else 0) := by
  intro j
  rw [Matrix.add_apply, tx_r16, tt_r16]

theorem mul_t_t_r14 : ∀ j : Fin 24, ((Tx + Tt) * (Tx + Tt)) 14 j = (if j = 9 then (1 : ℝ) else 0) + (if j = 14 then (2 : ℝ) else 0) + (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r9, t_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_t_tt_r14 : ∀ j : Fin 24, ((Tx + Tt) * Tt) 14 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row t_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r9, tt_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_t_r14 : ∀ j : Fin 24, (Tt * (Tx + Tt)) 14 j = (if j = 9 then (1 : ℝ) else 0) + (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, t_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r14 : ∀ j : Fin 24, Y 14 j = (if j = 8 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r8 : ∀ j : Fin 24, L 8 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_l_r14 : ∀ j : Fin 24, (Y * L) 14 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem x_r14 : ∀ j : Fin 24, X 14 j = (if j = 23 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [X, kr, slot, fibre, Nx, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r23 : ∀ j : Fin 24, Tx 23 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tx_r14 : ∀ j : Fin 24, (X * Tx) 14 j = (if j = 0 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tt_r23 : ∀ j : Fin 24, Tt 23 j = (if j = 7 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tt, kr, slot, fibre, Kmat2, adT, signedMatrix, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_tt_r14 : ∀ j : Fin 24, (X * Tt) 14 j = (if j = 7 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r7 : ∀ j : Fin 24, Tx 7 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_l_tx_r8 : ∀ j : Fin 24, (L * Tx) 8 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row l_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tx_r7]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem tx_r8 : ∀ j : Fin 24, Tx 8 j = (if j = 3 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Tx, kr, slot, fibre, Kmat0, Kmat1, adXf, adYf, signedMatrix, Matrix.add_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r3 : ∀ j : Fin 24, L 3 j = 0 := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tx_l_r8 : ∀ j : Fin 24, (Tx * L) 8 j = 0 := by
  intro j
  rw [mul_row tx_r8]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r3]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem sub_mul_l_tx_mul_tx_l_r8 : ∀ j : Fin 24, (L * Tx - Tx * L) 8 j = (if j = 0 then (1 : ℝ) else 0) := by
  intro j
  rw [Matrix.sub_apply, mul_l_tx_r8, mul_tx_l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_y_sub_mul_l_tx_mul_tx_l_r14 : ∀ j : Fin 24, (Y * (L * Tx - Tx * L)) 14 j = (if j = 0 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row y_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, sub_mul_l_tx_mul_tx_l_r8]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem y_r23 : ∀ j : Fin 24, Y 23 j = (if j = 17 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [Y, kr, slot, fibre, Nw, signedMatrix, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_x_y_r14 : ∀ j : Fin 24, (X * Y) 14 j = (if j = 17 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row x_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, y_r23]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r17 : ∀ j : Fin 24, L 17 j = (if j = 16 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_mul_x_y_l_r14 : ∀ j : Fin 24, (X * Y * L) 14 j = (if j = 16 then (-1 : ℝ) else 0) := by
  intro j
  rw [mul_row mul_x_y_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, l_r17]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem mul_tt_tt_r14 : ∀ j : Fin 24, (Tt * Tt) 14 j = (if j = 14 then (1 : ℝ) else 0) := by
  intro j
  rw [mul_row tt_r14]
  simp only [ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const_zero, tt_r16]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r13 : ∀ j : Fin 24, L 13 j = (if j = 14 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem l_r14 : ∀ j : Fin 24, L 14 j = (if j = 13 then (1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]


theorem nwf (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • ((Tx + Tt) + (Tx + Tt) * (Tx + Tt)) +
    (r ^ 2 * h ^ 2) • ((4 : ℝ) • Tx + (4 : ℝ) • ((Tx + Tt) * Tt + Tt * (Tx + Tt))) +
    (r * h ^ 3) • ((-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) -
      (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))) +
    h ^ 4 • ((16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)) :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem n_r14 (h r : ℝ) (j : Fin 24) : ZPN209.litN h r 14 j =
    (if j = 0 then -16*h ^ 3*r/3 else 0) +
    (if j = 9 then 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) +
    (if j = 14 then 16*h ^ 4 + 8*h ^ 2*r ^ 2 + 2*r ^ 4 else 0) +
    (if j = 16 then -2*r ^ 4 else 0) := by
  rw [nwf]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    tx_r14, tt_r14, t_r14, tx_r9, tt_r9, t_r9, tx_r16, tt_r16, t_r16, mul_t_t_r14, mul_t_tt_r14, mul_tt_t_r14, y_r14, l_r8, mul_y_l_r14, x_r14, tx_r23, mul_x_tx_r14, tt_r23, mul_x_tt_r14, tx_r7, mul_l_tx_r8, tx_r8, l_r3, mul_tx_l_r8, sub_mul_l_tx_mul_tx_l_r8, mul_y_sub_mul_l_tx_mul_tx_l_r14, y_r23, mul_x_y_r14, l_r17, mul_mul_x_y_l_r14, mul_tt_tt_r14, l_r13, l_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-! ## Gram side: slot 4 has a zero `j`-row, so `G = L` on rows 14 and 13. -/

theorem j4 : ∀ m : Fin 8, KWCPhys363.j 4 m = 0 := by
  intro m
  fin_cases m
  exacts [KWCPhysFrame007.j_entry4_0, KWCPhysFrame007.j_entry4_1, KWCPhysFrame007.j_entry4_2,
    KWCPhysFrame007.j_entry4_3, KWCPhysFrame007.j_entry4_4, KWCPhysFrame007.j_entry4_5,
    KWCPhysFrame007.j_entry4_6, KWCPhysFrame007.j_entry4_7]

theorem g_eq_l (i : Fin 24) (hi : slot i = 4) (k : Fin 24) : G i k = L i k := by
  simp only [G, Matrix.add_apply, kr, hi, j4, zero_mul, zero_add]

theorem slot14 : slot (14 : Fin 24) = 4 := Fin.ext rfl
theorem slot13 : slot (13 : Fin 24) = 4 := Fin.ext rfl

theorem g_c14 (k : Fin 24) : G k 14 = -L 14 k := by
  have hs := congrArg (fun A : Mat24 => A 14 k) KWCPhysFrame007.G_skew
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at hs
  rw [hs, g_eq_l 14 slot14]

theorem l_c14 : ∀ j : Fin 24, L j 14 = (if j = 13 then (-1 : ℝ) else 0) := by
  intro j
  fin_cases j <;> norm_num [L, kr, slot, fibre, adT, Matrix.one_apply, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

noncomputable def mode (b : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  ((4 : ℂ) * Complex.I) • 1 + lift (G + b • L)

theorem mode_r14 (b : ℝ) (j : Fin 24) : mode b 14 j =
    (if j = 14 then 4 * Complex.I else 0) + (if j = 13 then ((1 + b : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_eq_l 14 slot14, l_r14]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_r13 (b : ℝ) (j : Fin 24) : mode b 13 j =
    (if j = 13 then 4 * Complex.I else 0) + (if j = 14 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_eq_l 13 slot13, l_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem mode_c14 (b : ℝ) (k : Fin 24) : mode b k 14 =
    (if k = 14 then 4 * Complex.I else 0) + (if k = 13 then ((-(1 + b) : ℝ) : ℂ) else 0) := by
  simp only [mode, lift, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
    Matrix.one_apply, g_c14, l_r14, l_c14]
  fin_cases k <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem gram_r14 (b : ℝ) (j : Fin 24) :
    ((mode b).conjTranspose * mode b) 14 j =
      (if j = 14 then ((16 + (1 + b) ^ 2 : ℝ) : ℂ) else 0) +
      (if j = 13 then ((-(8 * (1 + b)) : ℝ) : ℂ) * Complex.I else 0) := by
  have hs : ((mode b).conjTranspose * mode b) 14 j =
      star (4 * Complex.I) * mode b 14 j + star (((-(1 + b) : ℝ) : ℂ)) * mode b 13 j := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, mode_c14, star_add,
      apply_ite (star : ℂ → ℂ), star_zero, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hs, mode_r14, mode_r13]
  fin_cases j <;> norm_num [Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

/-! ## The literal residual and its row 14. -/

noncomputable def residual (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) •
    ((mode (a h)).conjTranspose * mode (a h) -
      (1 / 16 : ℂ) • ((mode 0).conjTranspose * mode 0)) +
  (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
  ((1 / (16 * h ^ 2) + 39 / 64 : ℝ) : ℂ) • 1

noncomputable def c0 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (-16*h ^ 3*s h/3)
noncomputable def c9 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (8*h ^ 2*s h ^ 2 + 2*s h ^ 4)
noncomputable def ei (h : ℝ) : ℝ := (p h)⁻¹ * (1 / 2 - 8 * (1 + a h))
noncomputable def dg (h : ℝ) : ℝ :=
  (p h)⁻¹ * (16 + (1 + a h) ^ 2 - 17 / 16) +
  (h ^ 2 * (q h) ^ 2)⁻¹ * (16*h ^ 4 + 8*h ^ 2*s h ^ 2 + 2*s h ^ 4) +
  (1 / (16 * h ^ 2) + 39 / 64)
noncomputable def c16 (h : ℝ) : ℝ := (h ^ 2 * (q h) ^ 2)⁻¹ * (-2*s h ^ 4)

theorem residual_r14 (h : ℝ) (j : Fin 24) : residual h 14 j =
    (if j = 0 then (c0 h : ℂ) else 0) + (if j = 9 then (c9 h : ℂ) else 0) + (if j = 13 then (ei h : ℂ) * Complex.I else 0) + (if j = 14 then (dg h : ℂ) else 0) + (if j = 16 then (c16 h : ℂ) else 0) := by
  simp only [residual, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    gram_r14, lift, Matrix.map_apply, Complex.ofRealHom_eq_coe, n_r14, Matrix.one_apply]
  by_cases e0 : j = 0
  · subst e0
    simp only [if_true, if_neg (show ¬ (((0 : Fin 24)) = 9) by decide), if_neg (show ¬ (((0 : Fin 24)) = 13) by decide), if_neg (show ¬ (((0 : Fin 24)) = 14) by decide), if_neg (show ¬ (((0 : Fin 24)) = 16) by decide), if_neg (show ¬ (((9 : Fin 24)) = 0) by decide), if_neg (show ¬ (((9 : Fin 24)) = 13) by decide), if_neg (show ¬ (((9 : Fin 24)) = 14) by decide), if_neg (show ¬ (((9 : Fin 24)) = 16) by decide), if_neg (show ¬ (((13 : Fin 24)) = 0) by decide), if_neg (show ¬ (((13 : Fin 24)) = 9) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 16) by decide), if_neg (show ¬ (((14 : Fin 24)) = 0) by decide), if_neg (show ¬ (((14 : Fin 24)) = 9) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 16) by decide), if_neg (show ¬ (((16 : Fin 24)) = 0) by decide), if_neg (show ¬ (((16 : Fin 24)) = 9) by decide), if_neg (show ¬ (((16 : Fin 24)) = 13) by decide), if_neg (show ¬ (((16 : Fin 24)) = 14) by decide)]
    simp only [c0]; push_cast; ring
  by_cases e9 : j = 9
  · subst e9
    simp only [if_true, if_neg (show ¬ (((0 : Fin 24)) = 9) by decide), if_neg (show ¬ (((0 : Fin 24)) = 13) by decide), if_neg (show ¬ (((0 : Fin 24)) = 14) by decide), if_neg (show ¬ (((0 : Fin 24)) = 16) by decide), if_neg (show ¬ (((9 : Fin 24)) = 0) by decide), if_neg (show ¬ (((9 : Fin 24)) = 13) by decide), if_neg (show ¬ (((9 : Fin 24)) = 14) by decide), if_neg (show ¬ (((9 : Fin 24)) = 16) by decide), if_neg (show ¬ (((13 : Fin 24)) = 0) by decide), if_neg (show ¬ (((13 : Fin 24)) = 9) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 16) by decide), if_neg (show ¬ (((14 : Fin 24)) = 0) by decide), if_neg (show ¬ (((14 : Fin 24)) = 9) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 16) by decide), if_neg (show ¬ (((16 : Fin 24)) = 0) by decide), if_neg (show ¬ (((16 : Fin 24)) = 9) by decide), if_neg (show ¬ (((16 : Fin 24)) = 13) by decide), if_neg (show ¬ (((16 : Fin 24)) = 14) by decide)]
    simp only [c9]; push_cast; ring
  by_cases e13 : j = 13
  · subst e13
    simp only [if_true, if_neg (show ¬ (((0 : Fin 24)) = 9) by decide), if_neg (show ¬ (((0 : Fin 24)) = 13) by decide), if_neg (show ¬ (((0 : Fin 24)) = 14) by decide), if_neg (show ¬ (((0 : Fin 24)) = 16) by decide), if_neg (show ¬ (((9 : Fin 24)) = 0) by decide), if_neg (show ¬ (((9 : Fin 24)) = 13) by decide), if_neg (show ¬ (((9 : Fin 24)) = 14) by decide), if_neg (show ¬ (((9 : Fin 24)) = 16) by decide), if_neg (show ¬ (((13 : Fin 24)) = 0) by decide), if_neg (show ¬ (((13 : Fin 24)) = 9) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 16) by decide), if_neg (show ¬ (((14 : Fin 24)) = 0) by decide), if_neg (show ¬ (((14 : Fin 24)) = 9) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 16) by decide), if_neg (show ¬ (((16 : Fin 24)) = 0) by decide), if_neg (show ¬ (((16 : Fin 24)) = 9) by decide), if_neg (show ¬ (((16 : Fin 24)) = 13) by decide), if_neg (show ¬ (((16 : Fin 24)) = 14) by decide)]
    simp only [ei]; push_cast; ring
  by_cases e14 : j = 14
  · subst e14
    simp only [if_true, if_neg (show ¬ (((0 : Fin 24)) = 9) by decide), if_neg (show ¬ (((0 : Fin 24)) = 13) by decide), if_neg (show ¬ (((0 : Fin 24)) = 14) by decide), if_neg (show ¬ (((0 : Fin 24)) = 16) by decide), if_neg (show ¬ (((9 : Fin 24)) = 0) by decide), if_neg (show ¬ (((9 : Fin 24)) = 13) by decide), if_neg (show ¬ (((9 : Fin 24)) = 14) by decide), if_neg (show ¬ (((9 : Fin 24)) = 16) by decide), if_neg (show ¬ (((13 : Fin 24)) = 0) by decide), if_neg (show ¬ (((13 : Fin 24)) = 9) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 16) by decide), if_neg (show ¬ (((14 : Fin 24)) = 0) by decide), if_neg (show ¬ (((14 : Fin 24)) = 9) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 16) by decide), if_neg (show ¬ (((16 : Fin 24)) = 0) by decide), if_neg (show ¬ (((16 : Fin 24)) = 9) by decide), if_neg (show ¬ (((16 : Fin 24)) = 13) by decide), if_neg (show ¬ (((16 : Fin 24)) = 14) by decide)]
    simp only [dg]; push_cast; ring
  by_cases e16 : j = 16
  · subst e16
    simp only [if_true, if_neg (show ¬ (((0 : Fin 24)) = 9) by decide), if_neg (show ¬ (((0 : Fin 24)) = 13) by decide), if_neg (show ¬ (((0 : Fin 24)) = 14) by decide), if_neg (show ¬ (((0 : Fin 24)) = 16) by decide), if_neg (show ¬ (((9 : Fin 24)) = 0) by decide), if_neg (show ¬ (((9 : Fin 24)) = 13) by decide), if_neg (show ¬ (((9 : Fin 24)) = 14) by decide), if_neg (show ¬ (((9 : Fin 24)) = 16) by decide), if_neg (show ¬ (((13 : Fin 24)) = 0) by decide), if_neg (show ¬ (((13 : Fin 24)) = 9) by decide), if_neg (show ¬ (((13 : Fin 24)) = 14) by decide), if_neg (show ¬ (((13 : Fin 24)) = 16) by decide), if_neg (show ¬ (((14 : Fin 24)) = 0) by decide), if_neg (show ¬ (((14 : Fin 24)) = 9) by decide), if_neg (show ¬ (((14 : Fin 24)) = 13) by decide), if_neg (show ¬ (((14 : Fin 24)) = 16) by decide), if_neg (show ¬ (((16 : Fin 24)) = 0) by decide), if_neg (show ¬ (((16 : Fin 24)) = 9) by decide), if_neg (show ¬ (((16 : Fin 24)) = 13) by decide), if_neg (show ¬ (((16 : Fin 24)) = 14) by decide)]
    simp only [c16]; push_cast; ring
  simp only [e0, e9, e13, e14, e16, Ne.symm e14, if_false]
  push_cast; ring

noncomputable def realification (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  fun r c => Fin.addCases
    (fun a => Fin.addCases (fun b => (residual h a b).re)
      (fun b => -(residual h a b).im) c)
    (fun a => Fin.addCases (fun b => (residual h a b).im)
      (fun b => (residual h a b).re) c) r

theorem real_r14 (h : ℝ) (j : Fin (24+24)) : realification h 14 j =
    if j = 0 then c0 h else if j = 9 then c9 h else if j = 14 then dg h else if j = 16 then c16 h else if j = 27 then 0 else if j = 37 then -ei h else if j = 41 then 0 else if j = 42 then 0 else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 14 b).re)
    (fun b : Fin 24 => -(residual h 14 b).im) j = _
  fin_cases j <;> norm_num [realification, residual_r14, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

theorem real_r38 (h : ℝ) (j : Fin (24+24)) : realification h 38 j =
    if j = 3 then 0 else if j = 13 then ei h else if j = 17 then 0 else if j = 18 then 0 else if j = 24 then c0 h else if j = 33 then c9 h else if j = 38 then dg h else if j = 40 then c16 h else 0 := by
  change Fin.addCases (motive := fun _ => ℝ) (fun b : Fin 24 => (residual h 14 b).im)
    (fun b : Fin 24 => (residual h 14 b).re) j = _
  fin_cases j <;> norm_num [realification, residual_r14, Fin.addCases, Fin.ext_iff,
    Fin.coe_ofNat_eq_mod]

/-! ## The frozen certificate rows 14 and 38 (kernel-decided list identities, all 48 columns). -/

noncomputable def q14_0 (z : ℝ) : ℝ := (-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13
noncomputable def q14_9 (z : ℝ) : ℝ := (288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16
noncomputable def q14_14 (z : ℝ) : ℝ := (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16
noncomputable def q14_16 (z : ℝ) : ℝ := (-288)*z^0 + (1152)*z^2 + (-1152)*z^4 + (-1152)*z^6 + (2880)*z^8 + (-1152)*z^10 + (-1152)*z^12 + (1152)*z^14 + (-288)*z^16
noncomputable def q14_37 (z : ℝ) : ℝ := (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14
noncomputable def q38_13 (z : ℝ) : ℝ := (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14
noncomputable def q38_24 (z : ℝ) : ℝ := (-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13
noncomputable def q38_33 (z : ℝ) : ℝ := (288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16
noncomputable def q38_38 (z : ℝ) : ℝ := (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16
noncomputable def q38_40 (z : ℝ) : ℝ := (-288)*z^0 + (1152)*z^2 + (-1152)*z^4 + (-1152)*z^6 + (2880)*z^8 + (-1152)*z^10 + (-1152)*z^12 + (1152)*z^14 + (-288)*z^16

theorem q_list14 : ∀ j : Fin (24+24), B557.pget B016.Q016 14 j.val =
    if j = 0 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 9 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 14 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 16 then [-288, 0, 1152, 0, -1152, 0, -1152, 0, 2880, 0, -1152, 0, -1152, 0, 1152, 0, -288] else if j = 27 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 37 then [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] else if j = 41 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 42 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else [] := by
  decide +kernel

theorem q_list38 : ∀ j : Fin (24+24), B557.pget B016.Q016 38 j.val =
    if j = 3 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 13 then [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] else if j = 17 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 18 then [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] else if j = 24 then [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] else if j = 33 then [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] else if j = 38 then [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] else if j = 40 then [-288, 0, 1152, 0, -1152, 0, -1152, 0, 2880, 0, -1152, 0, -1152, 0, 1152, 0, -288] else [] := by
  decide +kernel

theorem pev_l0 (z : ℝ) : B557.pev [-288, 0, 1152, 0, -1152, 0, -1152, 0, 2880, 0, -1152, 0, -1152, 0, 1152, 0, -288] z = (-288)*z^0 + (1152)*z^2 + (-1152)*z^4 + (-1152)*z^6 + (2880)*z^8 + (-1152)*z^10 + (-1152)*z^12 + (1152)*z^14 + (-288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l1 (z : ℝ) : B557.pev [0, 0, -4896, 0, 6720, 0, 127776, 0, 232320, 0, 127776, 0, 6720, 0, -4896, 0, 0] z = (-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l2 (z : ℝ) : B557.pev [0, 0, 0, -6144, 0, 6144, 0, 12288, 0, -12288, 0, -6144, 0, 6144, 0, 0, 0] z = (-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l3 (z : ℝ) : B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] z = 0 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l4 (z : ℝ) : B557.pev [0, 0, 4896, 0, -6720, 0, -127776, 0, -232320, 0, -127776, 0, -6720, 0, 4896, 0, 0] z = (4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l5 (z : ℝ) : B557.pev [288, 0, 3456, 0, -8064, 0, -3456, 0, 15552, 0, -3456, 0, -8064, 0, 3456, 0, 288] z = (288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem pev_l6 (z : ℝ) : B557.pev [297, 0, 13047, 0, 97810, 0, 248697, 0, 324778, 0, 248697, 0, 97810, 0, 13047, 0, 297] z = (297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16 := by
  simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring

theorem q_row14 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 14 j.val) z =
    if j = 0 then ((-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13) else if j = 9 then ((288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16) else if j = 14 then ((297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16) else if j = 16 then ((-288)*z^0 + (1152)*z^2 + (-1152)*z^4 + (-1152)*z^6 + (2880)*z^8 + (-1152)*z^10 + (-1152)*z^12 + (1152)*z^14 + (-288)*z^16) else if j = 27 then (0) else if j = 37 then ((-4896)*z^2 + (6720)*z^4 + (127776)*z^6 + (232320)*z^8 + (127776)*z^10 + (6720)*z^12 + (-4896)*z^14) else if j = 41 then (0) else if j = 42 then (0) else 0 := by
  rw [q_list14]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

theorem q_row38 (z : ℝ) (j : Fin (24+24)) : B557.pev (B557.pget B016.Q016 38 j.val) z =
    if j = 3 then (0) else if j = 13 then ((4896)*z^2 + (-6720)*z^4 + (-127776)*z^6 + (-232320)*z^8 + (-127776)*z^10 + (-6720)*z^12 + (4896)*z^14) else if j = 17 then (0) else if j = 18 then (0) else if j = 24 then ((-6144)*z^3 + (6144)*z^5 + (12288)*z^7 + (-12288)*z^9 + (-6144)*z^11 + (6144)*z^13) else if j = 33 then ((288)*z^0 + (3456)*z^2 + (-8064)*z^4 + (-3456)*z^6 + (15552)*z^8 + (-3456)*z^10 + (-8064)*z^12 + (3456)*z^14 + (288)*z^16) else if j = 38 then ((297)*z^0 + (13047)*z^2 + (97810)*z^4 + (248697)*z^6 + (324778)*z^8 + (248697)*z^10 + (97810)*z^12 + (13047)*z^14 + (297)*z^16) else if j = 40 then ((-288)*z^0 + (1152)*z^2 + (-1152)*z^4 + (-1152)*z^6 + (2880)*z^8 + (-1152)*z^10 + (-1152)*z^12 + (1152)*z^14 + (-288)*z^16) else 0 := by
  rw [q_list38]
  simp only [apply_ite (fun l => B557.pev l z), pev_l0, pev_l1, pev_l2, pev_l3, pev_l4, pev_l5, pev_l6, B557.pev_nil]

noncomputable def scale (z : ℝ) : ℝ := 64 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

/-- Strict half-angle chart, proved here from the literal p, s, q. -/
theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 ∧
    s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) ∧
    q (2 * z / (1 + z ^ 2)) = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hp : p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
    unfold p; field_simp; ring
  refine ⟨hp, ?_, ?_⟩
  · unfold s; rw [hp]
    apply Real.sqrt_sq
    have hb : 0 ≤ 1 - z ^ 2 := by nlinarith
    positivity
  · unfold q; field_simp; ring

theorem clear_all (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    let h := 2 * z / (1 + z ^ 2)
    scale z * (c0 h) = q14_0 z ∧ scale z * (c9 h) = q14_9 z ∧ scale z * (dg h) = q14_14 z ∧ scale z * (c16 h) = q14_16 z ∧ scale z * (-ei h) = q14_37 z ∧ scale z * (ei h) = q38_13 z := by
  intro h
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  have hd : (1 + z ^ 2 : ℝ) ≠ 0 := by positivity
  have hb : (1 - z ^ 2 : ℝ) ≠ 0 := by nlinarith
  have hk : (3 + 10 * z ^ 2 + 3 * z ^ 4 : ℝ) ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  have ha : a h = -2 * ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 /
      ((3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2)) := by
    simp only [a, h, hp, hq]
  simp only [dg, ei, c0, c9, c16, ha, hp, hs, hq, h, scale,
    q14_0, q14_9, q14_14, q14_16, q14_37, q38_13]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem rows_reduced (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin (24 + 24))
    (hi : i.val = 14 ∨ i.val = 38) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2 * z / (1 + z ^ 2)) i j := by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := clear_all z hz0 hz1
  rcases hi with hi | hi
  · have he : i = (14 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 14 j.val) z = _
    rw [q_row14, real_r14]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q14_0, q14_9, q14_14, q14_16, q14_37, q38_13, q38_24, q38_33, q38_38, q38_40]
  · have he : i = (38 : Fin (24+24)) := Fin.ext (by simpa using hi)
    subst i
    change B557.pev (B557.pget B016.Q016 38 j.val) z = _
    rw [q_row38, real_r38]
    simp only [mul_ite, mul_zero, e0, e1, e2, e3, e4, e5, q14_0, q14_9, q14_14, q14_16, q14_37, q38_13, q38_24, q38_33, q38_38, q38_40]

theorem literal_tail016_row_14
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 14 ∨ i.val = 38) :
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
    simp only [Ar, hR]
    rfl
  rw [hA]
  exact rows_reduced z hz0 hz1 i j hi

end Row14Core

theorem literal_tail016_row_13
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 13 ∨ i.val = 37) :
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
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j :=
  Row13Core.literal_tail016_row_13 z hz0 hz1 i j hi


theorem literal_tail016_row_14
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24))
    (hi : i.val = 14 ∨ i.val = 38) :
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
        (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Ar i j :=
  Row14Core.literal_tail016_row_14 z hz0 hz1 i j hi

end CPhysTail016Rows13_14Clearing240
