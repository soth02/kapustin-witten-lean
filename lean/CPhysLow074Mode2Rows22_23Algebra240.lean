import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows22_23Clearing240
noncomputable def Tx : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def Tt : Mat24 := kr Kmat2 adT
noncomputable def T : Mat24 := Tx + Tt
noncomputable def C4 : Mat24 := T + T * T
noncomputable def C2 : Mat24 := (4 : ℝ) • Tx + (4 : ℝ) • (T * Tt + Tt * T)
noncomputable def C1 : Mat24 := (-(16 / 3 : ℝ)) • (Y * L) + (8 / 3 : ℝ) • (X * Tx) - (16 / 3 : ℝ) • (X * Tt) + (8 / 3 : ℝ) • (Y * (L * Tx - Tx * L))
noncomputable def C0 : Mat24 := (16 / 3 : ℝ) • Tt - (16 / 3 : ℝ) • (X * Y * L) + (16 : ℝ) • (Tt * Tt)
noncomputable def GG : Mat24 := G * G
noncomputable def GL : Mat24 := G * L
noncomputable def LL : Mat24 := L * L
noncomputable def Fn (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
    CPhysOutputHermitianSymmetries134.lift (G + a h • L)
noncomputable def Mn : Matrix (Fin 24) (Fin 24) ℂ :=
  (2 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
    Complex.I • CPhysOutputHermitianSymmetries134.lift G
noncomputable def E (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  (((p h)⁻¹ : ℝ) : ℂ) • ((Fn h).conjTranspose * Fn h) +
    (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
      CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
    ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • Mn -
      ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)

theorem normal_form (h r : ℝ) : ZPN209.litN h r =
    r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 + (r * h ^ 3) • C1 + h ^ 4 • C0 :=
  CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r

theorem Fn_star (h : ℝ) : (Fn h).conjTranspose = -Fn h := by
  have hf := CPhysOutputHermitianSymmetries134.F_skew h
  change (G + a h • L).transpose = -(G + a h • L) at hf
  have hm : star (Complex.I * (2 : ℂ)) = -(Complex.I * (2 : ℂ)) := by simp
  rw [Fn, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hm,
    CPhysOutputHermitianSymmetries134.lift_conjTranspose, hf,
    CPhysOutputHermitianSymmetries134.lift_neg]
  simp only [neg_smul, neg_add]

theorem gram (h : ℝ) : (Fn h).conjTranspose * Fn h =
    (4 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
    CPhysOutputHermitianSymmetries134.lift
      (GG + (2 * a h) • GL + a h ^ 2 • LL) -
    (Complex.I * (4 : ℂ)) • CPhysOutputHermitianSymmetries134.lift (G + a h • L) := by
  rw [Fn_star]
  simp only [Fn, GG, GL, LL, CPhysOutputHermitianSymmetries134.lift_add,
    CPhysOutputHermitianSymmetries134.lift_smul,
    CPhysOutputHermitianSymmetries134.lift_mul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, neg_mul, smul_smul,
    KWCPhysFrame007.G_L_commute]
  have hcomm := congrArg CPhysOutputHermitianSymmetries134.lift KWCPhysFrame007.G_L_commute
  simp only [CPhysOutputHermitianSymmetries134.lift_mul] at hcomm
  rw [← hcomm]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  have hi : (Complex.I * (2 : ℂ)) * (Complex.I * 2) = -4 := by
    calc _ = (Complex.I * Complex.I) * 4 := by ring
         _ = -4 := by rw [Complex.I_mul_I]; norm_num
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem Mn_square : Mn * Mn =
    (4 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
      CPhysOutputHermitianSymmetries134.lift GG -
      (Complex.I * (4 : ℂ)) • CPhysOutputHermitianSymmetries134.lift G := by
  simp only [Mn, GG, CPhysOutputHermitianSymmetries134.lift_mul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, Complex.I_mul_I]
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

noncomputable def diagE (h : ℝ) : ℝ :=
  (6 + 2 * a h + a h ^ 2) / p h +
    (2 * s h ^ 4 + 8 * s h ^ 2 * h ^ 2 + 16 * h ^ 4) / (h ^ 2 * q h ^ 2) +
    1 / (4 * h ^ 2) + 4 - 6 * h ^ 2 / p h
noncomputable def offE (h : ℝ) : ℝ := (-2 - 2 * a h + 2 * h ^ 2) / p h
noncomputable def imagA (h : ℝ) : ℝ := 4 / p h + 2 - 4 * h ^ 2 / p h
noncomputable def imagB (h : ℝ) : ℝ := 4 * (1 + a h) / p h + 2 - 4 * h ^ 2 / p h

noncomputable def d (z : ℝ) : ℝ := 1 + z ^ 2
noncomputable def b (z : ℝ) : ℝ := 1 - z ^ 2
noncomputable def k (z : ℝ) : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4
noncomputable def hchart (z : ℝ) : ℝ := 2 * z / (1 + z ^ 2)
noncomputable def scale (z : ℝ) : ℝ := 16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    p (hchart z) = (b z / d z) ^ 2 ∧
    s (hchart z) = b z / d z ∧
    q (hchart z) = k z / (3 * d z ^ 2) ∧
    a (hchart z) = -6 * b z ^ 2 / k z := by
  have hd : d z ≠ 0 := by unfold d; positivity
  have hk : k z ≠ 0 := by unfold k; positivity
  have hb : 0 < b z := by unfold b; nlinarith
  have hpp : p (hchart z) = (b z / d z) ^ 2 := by
    unfold p hchart b d
    field_simp
    <;> ring
  have hss : s (hchart z) = b z / d z := by
    rw [s, hpp, Real.sqrt_sq (le_of_lt (div_pos hb (by unfold d; positivity)))]
  have hqq : q (hchart z) = k z / (3 * d z ^ 2) := by
    unfold q hchart k d
    field_simp
    <;> ring
  refine ⟨hpp, hss, hqq, ?_⟩
  rw [a, hpp, hqq]
  field_simp
  <;> ring

theorem chart_witness : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by norm_num
theorem chart_faces_excluded :
    ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < 1) ∧ ¬ (0 < (1 : ℝ) ∧ (1 : ℝ) < 1) := by norm_num

noncomputable def diagP (z : ℝ) : ℝ := B557.pev [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] z
noncomputable def offP (z : ℝ) : ℝ := B557.pev [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] z
noncomputable def imagAP (z : ℝ) : ℝ := B557.pev [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] z
noncomputable def imagBP (z : ℝ) : ℝ := B557.pev [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] z
theorem clear_diagP (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : diagP z = scale z * diagE (hchart z) := by
  obtain ⟨hp, hs, hq, ha⟩ := chart z hz0 hz1
  have hz : z ≠ 0 := ne_of_gt hz0
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  have hb : 1 - z ^ 2 ≠ 0 := by nlinarith
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := by positivity
  unfold diagE
  rw [hp, hs, hq, ha]
  simp only [diagP, B557.pev, scale, hchart, b, d, k]
  norm_num
  field_simp
  <;> ring
theorem clear_offP (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : offP z = scale z * offE (hchart z) := by
  obtain ⟨hp, hs, hq, ha⟩ := chart z hz0 hz1
  have hz : z ≠ 0 := ne_of_gt hz0
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  have hb : 1 - z ^ 2 ≠ 0 := by nlinarith
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := by positivity
  unfold offE
  rw [hp, ha]
  simp only [offP, B557.pev, scale, hchart, b, d, k]
  norm_num
  field_simp
  <;> ring
theorem clear_imagAP (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : imagAP z = scale z * imagA (hchart z) := by
  obtain ⟨hp, hs, hq, ha⟩ := chart z hz0 hz1
  have hz : z ≠ 0 := ne_of_gt hz0
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  have hb : 1 - z ^ 2 ≠ 0 := by nlinarith
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := by positivity
  unfold imagA
  rw [hp]
  simp only [imagAP, B557.pev, scale, hchart, b, d, k]
  norm_num
  field_simp
  <;> ring
theorem clear_imagBP (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : imagBP z = scale z * imagB (hchart z) := by
  obtain ⟨hp, hs, hq, ha⟩ := chart z hz0 hz1
  have hz : z ≠ 0 := ne_of_gt hz0
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  have hb : 1 - z ^ 2 ≠ 0 := by nlinarith
  have hk : 3 + 10 * z ^ 2 + 3 * z ^ 4 ≠ 0 := by positivity
  unfold imagB
  rw [hp, ha]
  simp only [imagBP, B557.pev, scale, hchart, b, d, k]
  norm_num
  field_simp
  <;> ring
noncomputable def idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tab : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7]
noncomputable def Q (z : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun i j =>
  ∑ g : Fin 8, if i.val ∈ idx g ∧ j.val ∈ idx g then
    B557.pev (B557.pget (tab g) ((idx g).idxOf i.val) ((idx g).idxOf j.val)) z else 0
noncomputable def Er (h : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ := fun r c =>
  Fin.addCases (fun a => Fin.addCases (fun b => (E h a b).re) (fun b => -(E h a b).im) c)
    (fun a => Fin.addCases (fun b => (E h a b).im) (fun b => (E h a b).re) c) r
theorem table_5_1_0 : B557.pget B074.Q_n2g5 1 0 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by decide
theorem table_5_1_1 : B557.pget B074.Q_n2g5 1 1 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by decide
theorem table_5_1_2 : B557.pget B074.Q_n2g5 1 2 = [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] := by decide
theorem table_5_1_3 : B557.pget B074.Q_n2g5 1 3 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by decide
theorem table_5_3_0 : B557.pget B074.Q_n2g5 3 0 = [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] := by decide
theorem table_5_3_1 : B557.pget B074.Q_n2g5 3 1 = [0, 0, -288, 0, 192, 0, 1824, 0, -3456, 0, 1824, 0, 192, 0, -288, 0, 0] := by decide
theorem table_5_3_2 : B557.pget B074.Q_n2g5 3 2 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide
theorem table_5_3_3 : B557.pget B074.Q_n2g5 3 3 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by decide
theorem table_6_1_0 : B557.pget B074.Q_n2g6 1 0 = [0, 0, 288, 0, 576, 0, -800, 0, -128, 0, -800, 0, 576, 0, 288, 0, 0] := by decide
theorem table_6_1_1 : B557.pget B074.Q_n2g6 1 1 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by decide
theorem table_6_1_2 : B557.pget B074.Q_n2g6 1 2 = [0, 0, -864, 0, -4032, 0, -672, 0, 11136, 0, -672, 0, -4032, 0, -864, 0, 0] := by decide
theorem table_6_1_3 : B557.pget B074.Q_n2g6 1 3 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by decide
theorem table_6_3_0 : B557.pget B074.Q_n2g6 3 0 = [0, 0, 864, 0, 4032, 0, 672, 0, -11136, 0, 672, 0, 4032, 0, 864, 0, 0] := by decide
theorem table_6_3_1 : B557.pget B074.Q_n2g6 3 1 = [0, 0, 288, 0, -192, 0, -1824, 0, 3456, 0, -1824, 0, -192, 0, 288, 0, 0] := by decide
theorem table_6_3_2 : B557.pget B074.Q_n2g6 3 2 = [0, 0, -288, 0, -576, 0, 800, 0, 128, 0, 800, 0, -576, 0, -288, 0, 0] := by decide
theorem table_6_3_3 : B557.pget B074.Q_n2g6 3 3 = [81, 0, 2364, 0, 10948, 0, 196, 0, -27178, 0, 196, 0, 10948, 0, 2364, 0, 81] := by decide
theorem val48_22 : (22 : Fin 48).val = 22 := rfl
theorem Q_row22 (z : ℝ) (c : Fin 48) : Q z 22 c = if c = 8 then offP z else if c = 22 then diagP z else if c = 31 then -imagAP z else if c = 47 then -imagBP z else 0 := by
  simp only [Q, Fin.sum_univ_succ, val48_22]
  fin_cases c <;> simp +decide [idx, tab, Fin.ext_iff,
    table_5_1_0, table_5_1_1, table_5_1_2, table_5_1_3, table_5_3_0, table_5_3_1, table_5_3_2, table_5_3_3, table_6_1_0, table_6_1_1, table_6_1_2, table_6_1_3, table_6_3_0, table_6_3_1, table_6_3_2, table_6_3_3,
    diagP, offP, imagAP, imagBP, B557.pev] <;> ring
theorem val48_46 : (46 : Fin 48).val = 46 := rfl
theorem Q_row46 (z : ℝ) (c : Fin 48) : Q z 46 c = if c = 7 then imagAP z else if c = 23 then imagBP z else if c = 32 then offP z else if c = 46 then diagP z else 0 := by
  simp only [Q, Fin.sum_univ_succ, val48_46]
  fin_cases c <;> simp +decide [idx, tab, Fin.ext_iff,
    table_5_1_0, table_5_1_1, table_5_1_2, table_5_1_3, table_5_3_0, table_5_3_1, table_5_3_2, table_5_3_3, table_6_1_0, table_6_1_1, table_6_1_2, table_6_1_3, table_6_3_0, table_6_3_1, table_6_3_2, table_6_3_3,
    diagP, offP, imagAP, imagBP, B557.pev] <;> ring
theorem val48_23 : (23 : Fin 48).val = 23 := rfl
theorem Q_row23 (z : ℝ) (c : Fin 48) : Q z 23 c = if c = 7 then -offP z else if c = 23 then diagP z else if c = 32 then -imagAP z else if c = 46 then imagBP z else 0 := by
  simp only [Q, Fin.sum_univ_succ, val48_23]
  fin_cases c <;> simp +decide [idx, tab, Fin.ext_iff,
    table_5_1_0, table_5_1_1, table_5_1_2, table_5_1_3, table_5_3_0, table_5_3_1, table_5_3_2, table_5_3_3, table_6_1_0, table_6_1_1, table_6_1_2, table_6_1_3, table_6_3_0, table_6_3_1, table_6_3_2, table_6_3_3,
    diagP, offP, imagAP, imagBP, B557.pev] <;> ring
theorem val48_47 : (47 : Fin 48).val = 47 := rfl
theorem Q_row47 (z : ℝ) (c : Fin 48) : Q z 47 c = if c = 8 then imagAP z else if c = 22 then -imagBP z else if c = 31 then -offP z else if c = 47 then diagP z else 0 := by
  simp only [Q, Fin.sum_univ_succ, val48_47]
  fin_cases c <;> simp +decide [idx, tab, Fin.ext_iff,
    table_5_1_0, table_5_1_1, table_5_1_2, table_5_1_3, table_5_3_0, table_5_3_1, table_5_3_2, table_5_3_3, table_6_1_0, table_6_1_1, table_6_1_2, table_6_1_3, table_6_3_0, table_6_3_1, table_6_3_2, table_6_3_3,
    diagP, offP, imagAP, imagBP, B557.pev] <;> ring

end CPhysLow074Mode2Rows22_23Clearing240
