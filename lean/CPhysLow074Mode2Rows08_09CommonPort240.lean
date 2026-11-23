import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows08_09Clearing240
open CPhysOutputHermitianSymmetries134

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

noncomputable def jlit : Mat8 := ![![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, -1, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 1, 0, 0, 0, 0],
  ![0, 0, -1, 0, 0, 0, 0, 0]]
theorem j_eq : KWCPhys363.j = jlit := by
  ext i k
  fin_cases i <;> fin_cases k
  · change KWCPhys363.j 0 0 = 0
    exact KWCPhysFrame007.j_entry0_0
  · change KWCPhys363.j 0 1 = 0
    exact KWCPhysFrame007.j_entry0_1
  · change KWCPhys363.j 0 2 = 0
    exact KWCPhysFrame007.j_entry0_2
  · change KWCPhys363.j 0 3 = 0
    exact KWCPhysFrame007.j_entry0_3
  · change KWCPhys363.j 0 4 = 0
    exact KWCPhysFrame007.j_entry0_4
  · change KWCPhys363.j 0 5 = 0
    exact KWCPhysFrame007.j_entry0_5
  · change KWCPhys363.j 0 6 = 0
    exact KWCPhysFrame007.j_entry0_6
  · change KWCPhys363.j 0 7 = 0
    exact KWCPhysFrame007.j_entry0_7
  · change KWCPhys363.j 1 0 = 0
    exact KWCPhysFrame007.j_entry1_0
  · change KWCPhys363.j 1 1 = 0
    exact KWCPhysFrame007.j_entry1_1
  · change KWCPhys363.j 1 2 = 0
    exact KWCPhysFrame007.j_entry1_2
  · change KWCPhys363.j 1 3 = 0
    exact KWCPhysFrame007.j_entry1_3
  · change KWCPhys363.j 1 4 = 0
    exact KWCPhysFrame007.j_entry1_4
  · change KWCPhys363.j 1 5 = 0
    exact KWCPhysFrame007.j_entry1_5
  · change KWCPhys363.j 1 6 = 0
    exact KWCPhysFrame007.j_entry1_6
  · change KWCPhys363.j 1 7 = 0
    exact KWCPhysFrame007.j_entry1_7
  · change KWCPhys363.j 2 0 = 0
    exact KWCPhysFrame007.j_entry2_0
  · change KWCPhys363.j 2 1 = 0
    exact KWCPhysFrame007.j_entry2_1
  · change KWCPhys363.j 2 2 = 0
    exact KWCPhysFrame007.j_entry2_2
  · change KWCPhys363.j 2 3 = 0
    exact KWCPhysFrame007.j_entry2_3
  · change KWCPhys363.j 2 4 = 0
    exact KWCPhysFrame007.j_entry2_4
  · change KWCPhys363.j 2 5 = 0
    exact KWCPhysFrame007.j_entry2_5
  · change KWCPhys363.j 2 6 = 0
    exact KWCPhysFrame007.j_entry2_6
  · change KWCPhys363.j 2 7 = 1
    exact KWCPhysFrame007.j_entry2_7
  · change KWCPhys363.j 3 0 = 0
    exact KWCPhysFrame007.j_entry3_0
  · change KWCPhys363.j 3 1 = 0
    exact KWCPhysFrame007.j_entry3_1
  · change KWCPhys363.j 3 2 = 0
    exact KWCPhysFrame007.j_entry3_2
  · change KWCPhys363.j 3 3 = 0
    exact KWCPhysFrame007.j_entry3_3
  · change KWCPhys363.j 3 4 = 0
    exact KWCPhysFrame007.j_entry3_4
  · change KWCPhys363.j 3 5 = 0
    exact KWCPhysFrame007.j_entry3_5
  · change KWCPhys363.j 3 6 = -1
    exact KWCPhysFrame007.j_entry3_6
  · change KWCPhys363.j 3 7 = 0
    exact KWCPhysFrame007.j_entry3_7
  · change KWCPhys363.j 4 0 = 0
    exact KWCPhysFrame007.j_entry4_0
  · change KWCPhys363.j 4 1 = 0
    exact KWCPhysFrame007.j_entry4_1
  · change KWCPhys363.j 4 2 = 0
    exact KWCPhysFrame007.j_entry4_2
  · change KWCPhys363.j 4 3 = 0
    exact KWCPhysFrame007.j_entry4_3
  · change KWCPhys363.j 4 4 = 0
    exact KWCPhysFrame007.j_entry4_4
  · change KWCPhys363.j 4 5 = 0
    exact KWCPhysFrame007.j_entry4_5
  · change KWCPhys363.j 4 6 = 0
    exact KWCPhysFrame007.j_entry4_6
  · change KWCPhys363.j 4 7 = 0
    exact KWCPhysFrame007.j_entry4_7
  · change KWCPhys363.j 5 0 = 0
    exact KWCPhysFrame007.j_entry5_0
  · change KWCPhys363.j 5 1 = 0
    exact KWCPhysFrame007.j_entry5_1
  · change KWCPhys363.j 5 2 = 0
    exact KWCPhysFrame007.j_entry5_2
  · change KWCPhys363.j 5 3 = 0
    exact KWCPhysFrame007.j_entry5_3
  · change KWCPhys363.j 5 4 = 0
    exact KWCPhysFrame007.j_entry5_4
  · change KWCPhys363.j 5 5 = 0
    exact KWCPhysFrame007.j_entry5_5
  · change KWCPhys363.j 5 6 = 0
    exact KWCPhysFrame007.j_entry5_6
  · change KWCPhys363.j 5 7 = 0
    exact KWCPhysFrame007.j_entry5_7
  · change KWCPhys363.j 6 0 = 0
    exact KWCPhysFrame007.j_entry6_0
  · change KWCPhys363.j 6 1 = 0
    exact KWCPhysFrame007.j_entry6_1
  · change KWCPhys363.j 6 2 = 0
    exact KWCPhysFrame007.j_entry6_2
  · change KWCPhys363.j 6 3 = 1
    exact KWCPhysFrame007.j_entry6_3
  · change KWCPhys363.j 6 4 = 0
    exact KWCPhysFrame007.j_entry6_4
  · change KWCPhys363.j 6 5 = 0
    exact KWCPhysFrame007.j_entry6_5
  · change KWCPhys363.j 6 6 = 0
    exact KWCPhysFrame007.j_entry6_6
  · change KWCPhys363.j 6 7 = 0
    exact KWCPhysFrame007.j_entry6_7
  · change KWCPhys363.j 7 0 = 0
    exact KWCPhysFrame007.j_entry7_0
  · change KWCPhys363.j 7 1 = 0
    exact KWCPhysFrame007.j_entry7_1
  · change KWCPhys363.j 7 2 = -1
    exact KWCPhysFrame007.j_entry7_2
  · change KWCPhys363.j 7 3 = 0
    exact KWCPhysFrame007.j_entry7_3
  · change KWCPhys363.j 7 4 = 0
    exact KWCPhysFrame007.j_entry7_4
  · change KWCPhys363.j 7 5 = 0
    exact KWCPhysFrame007.j_entry7_5
  · change KWCPhys363.j 7 6 = 0
    exact KWCPhysFrame007.j_entry7_6
  · change KWCPhys363.j 7 7 = 0
    exact KWCPhysFrame007.j_entry7_7

noncomputable def ephysical (h : ℝ) : Matrix (Fin 24) (Fin 24) ℂ :=
  let Fn := (Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) + lift (G + a h • L)
  let Mn := (2 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • lift G
  (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
    (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) • lift (ZPN209.litN h (s h)) +
    ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 + (2 : ℂ) • Mn -
    ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn)

noncomputable def rraw (h : ℝ) : Mat24 :=
  (4 / p h + 1 / (4 * h ^ 2) + 4 - 4 * h ^ 2 / p h) • 1 +
  (h ^ 2 / p h - 1 / p h) • (G * G) +
  (-a h / p h) • (G * L + L * G) +
  (-(a h) ^ 2 / p h) • (L * L) +
  (h ^ 2 * q h ^ 2)⁻¹ • ZPN209.litN h (s h)

noncomputable def iraw (h : ℝ) : Mat24 :=
  (-4 / p h - 2 + 4 * h ^ 2 / p h) • G + (-4 * a h / p h) • L

theorem ephysical_parts (h : ℝ) :
    ephysical h = lift (rraw h) + Complex.I • lift (iraw h) := by
  have hs : ((Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
      lift (G + a h • L)).conjTranspose =
      -((Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) + lift (G + a h • L)) := by
    have ht : (G + a h • L).transpose = -(G + a h • L) := F_skew h
    have hi : star (Complex.I * (2 : ℂ)) = -(Complex.I * (2 : ℂ)) := by simp
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, lift_conjTranspose, ht, lift_neg,
      hi]
    module
  unfold ephysical
  dsimp only
  rw [hs]
  have hone : lift (1 : Mat24) = 1 := by simp [lift]
  simp only [rraw, iraw, lift_add, lift_smul, lift_sub, hone,
    Matrix.map_one, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, neg_mul, smul_smul,
    div_eq_mul_inv]
  simp only [← lift_mul]
  ext r c
  apply Complex.ext
  all_goals
    simp only [lift, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
      Matrix.one_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    split_ifs <;> norm_num
    <;> ring

theorem ephysical_re (h : ℝ) (r c : Fin 24) :
    (ephysical h r c).re = rraw h r c := by
  rw [ephysical_parts]
  simp [lift, Complex.mul_re]

theorem ephysical_im (h : ℝ) (r c : Fin 24) :
    (ephysical h r c).im = iraw h r c := by
  rw [ephysical_parts]
  simp [lift, Complex.mul_im]

theorem n_entry (h r : ℝ) (i c : Fin 24) :
    ZPN209.litN h r i c = r ^ 4 * C4 i c + (r ^ 2 * h ^ 2) * C2 i c +
      (r * h ^ 3) * C1 i c + h ^ 4 * C0 i c := by
  have hn : ZPN209.litN h r = r ^ 4 • C4 + (r ^ 2 * h ^ 2) • C2 +
      (r * h ^ 3) • C1 + h ^ 4 • C0 :=
    CPhysMeridianQuarticNormalForm237.literal_meridian_quartic_normal_form h r
  simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using congrArg (fun A => A i c) hn

theorem chart_d_pos (z : ℝ) : 0 < 1 + z ^ 2 := by positivity
theorem chart_b_pos (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : 0 < 1 - z ^ 2 := by
  nlinarith
theorem chart_k_pos (z : ℝ) : 0 < 3 + 10 * z ^ 2 + 3 * z ^ 4 := by positivity
theorem chart_p (z : ℝ) :
    p (2 * z / (1 + z ^ 2)) = ((1 - z ^ 2) / (1 + z ^ 2)) ^ 2 := by
  unfold p
  field_simp [ne_of_gt (chart_d_pos z)]
  <;> ring
theorem chart_s (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    s (2 * z / (1 + z ^ 2)) = (1 - z ^ 2) / (1 + z ^ 2) := by
  unfold s
  rw [chart_p, Real.sqrt_sq (le_of_lt (div_pos (chart_b_pos z hz0 hz1) (chart_d_pos z)))]
theorem chart_q (z : ℝ) :
    q (2 * z / (1 + z ^ 2)) = (3 + 10 * z ^ 2 + 3 * z ^ 4) / (3 * (1 + z ^ 2) ^ 2) := by
  unfold q
  field_simp [ne_of_gt (chart_d_pos z)]
  <;> ring

noncomputable def mult (z : ℝ) : ℝ :=
  16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2

noncomputable def clearedRe (z : ℝ) (i c : Fin 24) : ℝ :=
  (128*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2 +
    (1+z^2)^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2) * (1 : Mat24) i c -
  16*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2 * (G*G) i c +
  192*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)*(1+z^2)^2 * (G*L) i c -
  576*z^2*(1-z^2)^4*(1+z^2)^2 * (L*L) i c +
  36*(1-z^2)^6*(1+z^2)^2 * C4 i c +
  144*z^2*(1-z^2)^4*(1+z^2)^2 * C2 i c +
  288*z^3*(1-z^2)^3*(1+z^2)^2 * C1 i c +
  576*z^4*(1-z^2)^2*(1+z^2)^2 * C0 i c

noncomputable def clearedIm (z : ℝ) (i c : Fin 24) : ℝ :=
  -96*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)^2 * G i c +
  384*z^2*(1-z^2)^2*(3+10*z^2+3*z^4)*(1+z^2)^2 * L i c

theorem clear_rraw (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i c : Fin 24) :
    mult z * rraw (2*z/(1+z^2)) i c = clearedRe z i c := by
  have hd : 1+z^2 ≠ 0 := by positivity
  have hb : 1-z^2 ≠ 0 := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk : 3+10*z^2+3*z^4 ≠ 0 := by positivity
  have hz : z ≠ 0 := ne_of_gt hz0
  unfold rraw mult clearedRe
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    KWCPhysFrame007.G_L_commute]
  rw [n_entry, chart_s z hz0 hz1]
  unfold a
  rw [chart_p, chart_q]
  field_simp [hd, hb, hk, hz]
  ring

theorem clear_iraw (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i c : Fin 24) :
    mult z * iraw (2*z/(1+z^2)) i c = clearedIm z i c := by
  have hd : 1+z^2 ≠ 0 := by positivity
  have hb : 1-z^2 ≠ 0 := ne_of_gt (chart_b_pos z hz0 hz1)
  have hk : 3+10*z^2+3*z^4 ≠ 0 := by positivity
  unfold iraw mult clearedIm a
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [chart_p, chart_q]
  field_simp [hd, hb, hk]
  ring

noncomputable def idxL : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]]
noncomputable def tabL : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7]
noncomputable def qmat (z : ℝ) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
  ∑ b : Fin 8, if i.val ∈ idxL b ∧ j.val ∈ idxL b then
    B557.pev (B557.pget (tabL b) ((idxL b).idxOf i.val) ((idxL b).idxOf j.val)) z
  else 0

noncomputable def realify (A : Matrix (Fin 24) (Fin 24) ℂ) :
    Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
  Fin.addCases
    (fun a => Fin.addCases (fun b => (A a b).re) (fun b => -(A a b).im) c)
    (fun a => Fin.addCases (fun b => (A a b).im) (fun b => (A a b).re) c) r

theorem realify_LL (h : ℝ) (r k : Fin 24) :
    realify (ephysical h) (Fin.castAdd 24 r) (Fin.castAdd 24 k) = rraw h r k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]; exact ephysical_re h r k
theorem realify_LR (h : ℝ) (r k : Fin 24) :
    realify (ephysical h) (Fin.castAdd 24 r) (Fin.natAdd 24 k) = -iraw h r k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]; rw [ephysical_im]
theorem realify_RL (h : ℝ) (r k : Fin 24) :
    realify (ephysical h) (Fin.natAdd 24 r) (Fin.castAdd 24 k) = iraw h r k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]; exact ephysical_im h r k
theorem realify_RR (h : ℝ) (r k : Fin 24) :
    realify (ephysical h) (Fin.natAdd 24 r) (Fin.natAdd 24 k) = rraw h r k := by
  simp only [realify, Fin.addCases_left, Fin.addCases_right]; exact ephysical_re h r k

end CPhysLow074Mode2Rows08_09Clearing240
