import CPhysLiteralSignedPotentialQuadratic223
import K016Cert
import CPhysRealification140
import CPhysTail016IsolatedRows231
import CPhysTail016Rows00_01Clearing240
import CPhysTail016Rows02_03Clearing240
import CPhysTail016Rows04_05Clearing240
import CPhysTail016Rows07_08Clearing240
import CPhysTail016Rows09_10Clearing240
import CPhysTail016Rows11_12Clearing240
import CPhysTail016Rows13_14Clearing240
import CPhysTail016Rows15_16Clearing240
import CPhysTail016Rows17_18Clearing240
import CPhysTail016Rows19_20Clearing240
import CPhysTail016Rows22_23Clearing240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016PhysicalBase237
open CPhysTail016IsolatedRows231 (mode realification scale)
open CPhysLiteralSignedPotentialQuadratic223
theorem row_00 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 0 ∨ i.val = 24) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows00_01Clearing240.literal_tail016_row_00 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_01 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 1 ∨ i.val = 25) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows00_01Clearing240.literal_tail016_row_01 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_02 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 2 ∨ i.val = 26) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows02_03Clearing240.literal_tail016_row_02 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_03 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 3 ∨ i.val = 27) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows02_03Clearing240.literal_tail016_row_03 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_04 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 4 ∨ i.val = 28) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows04_05Clearing240.literal_tail016_row_04 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_05 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 5 ∨ i.val = 29) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows04_05Clearing240.literal_tail016_row_05 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_06 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 6 ∨ i.val = 30) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016IsolatedRows231.literal_tail016_isolated_rows z hz0 hz1 i j (by
    rcases hi with hi | hi
    · exact Or.inl hi
    · exact Or.inr (Or.inr (Or.inl hi))
    )
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_07 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 7 ∨ i.val = 31) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows07_08Clearing240.literal_tail016_row_07 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_08 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 8 ∨ i.val = 32) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows07_08Clearing240.literal_tail016_row_08 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_09 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 9 ∨ i.val = 33) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows09_10Clearing240.literal_tail016_row_09 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_10 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 10 ∨ i.val = 34) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows09_10Clearing240.literal_tail016_row_10 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_11 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 11 ∨ i.val = 35) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows11_12Clearing240.literal_tail016_row_11 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_12 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 12 ∨ i.val = 36) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows11_12Clearing240.literal_tail016_row_12 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_13 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 13 ∨ i.val = 37) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows13_14Clearing240.literal_tail016_row_13 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_14 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 14 ∨ i.val = 38) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows13_14Clearing240.literal_tail016_row_14 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_15 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 15 ∨ i.val = 39) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows15_16Clearing240.literal_tail016_row_15 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_16 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 16 ∨ i.val = 40) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows15_16Clearing240.literal_tail016_row_16 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_17 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 17 ∨ i.val = 41) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows17_18Clearing240.literal_tail016_row_17 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_18 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 18 ∨ i.val = 42) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows17_18Clearing240.literal_tail016_row_18 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_19 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 19 ∨ i.val = 43) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows19_20Clearing240.literal_tail016_row_19 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_20 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 20 ∨ i.val = 44) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows19_20Clearing240.literal_tail016_row_20 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_21 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 21 ∨ i.val = 45) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016IsolatedRows231.literal_tail016_isolated_rows z hz0 hz1 i j (by
    rcases hi with hi | hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inr hi))
    )
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_22 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 22 ∨ i.val = 46) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows22_23Clearing240.literal_tail016_row_22 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht
theorem row_23 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) (hi : i.val = 23 ∨ i.val = 47) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  have ht := CPhysTail016Rows22_23Clearing240.literal_tail016_row_23 z hz0 hz1 i j hi
  dsimp only at ht
  simpa only [scale, realification, CPhysTail016IsolatedRows231.residual, mode, zero_smul, add_zero] using ht

theorem all_rows (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24+24)) :
    B557.pev (B557.pget B016.Q016 i.val j.val) z =
      scale z * realification (2*z/(1+z^2)) i j := by
  fin_cases i
  · exact row_00 z hz0 hz1 0 j (by decide +kernel)
  · exact row_01 z hz0 hz1 1 j (by decide +kernel)
  · exact row_02 z hz0 hz1 2 j (by decide +kernel)
  · exact row_03 z hz0 hz1 3 j (by decide +kernel)
  · exact row_04 z hz0 hz1 4 j (by decide +kernel)
  · exact row_05 z hz0 hz1 5 j (by decide +kernel)
  · exact row_06 z hz0 hz1 6 j (by decide +kernel)
  · exact row_07 z hz0 hz1 7 j (by decide +kernel)
  · exact row_08 z hz0 hz1 8 j (by decide +kernel)
  · exact row_09 z hz0 hz1 9 j (by decide +kernel)
  · exact row_10 z hz0 hz1 10 j (by decide +kernel)
  · exact row_11 z hz0 hz1 11 j (by decide +kernel)
  · exact row_12 z hz0 hz1 12 j (by decide +kernel)
  · exact row_13 z hz0 hz1 13 j (by decide +kernel)
  · exact row_14 z hz0 hz1 14 j (by decide +kernel)
  · exact row_15 z hz0 hz1 15 j (by decide +kernel)
  · exact row_16 z hz0 hz1 16 j (by decide +kernel)
  · exact row_17 z hz0 hz1 17 j (by decide +kernel)
  · exact row_18 z hz0 hz1 18 j (by decide +kernel)
  · exact row_19 z hz0 hz1 19 j (by decide +kernel)
  · exact row_20 z hz0 hz1 20 j (by decide +kernel)
  · exact row_21 z hz0 hz1 21 j (by decide +kernel)
  · exact row_22 z hz0 hz1 22 j (by decide +kernel)
  · exact row_23 z hz0 hz1 23 j (by decide +kernel)
  · exact row_00 z hz0 hz1 24 j (by decide +kernel)
  · exact row_01 z hz0 hz1 25 j (by decide +kernel)
  · exact row_02 z hz0 hz1 26 j (by decide +kernel)
  · exact row_03 z hz0 hz1 27 j (by decide +kernel)
  · exact row_04 z hz0 hz1 28 j (by decide +kernel)
  · exact row_05 z hz0 hz1 29 j (by decide +kernel)
  · exact row_06 z hz0 hz1 30 j (by decide +kernel)
  · exact row_07 z hz0 hz1 31 j (by decide +kernel)
  · exact row_08 z hz0 hz1 32 j (by decide +kernel)
  · exact row_09 z hz0 hz1 33 j (by decide +kernel)
  · exact row_10 z hz0 hz1 34 j (by decide +kernel)
  · exact row_11 z hz0 hz1 35 j (by decide +kernel)
  · exact row_12 z hz0 hz1 36 j (by decide +kernel)
  · exact row_13 z hz0 hz1 37 j (by decide +kernel)
  · exact row_14 z hz0 hz1 38 j (by decide +kernel)
  · exact row_15 z hz0 hz1 39 j (by decide +kernel)
  · exact row_16 z hz0 hz1 40 j (by decide +kernel)
  · exact row_17 z hz0 hz1 41 j (by decide +kernel)
  · exact row_18 z hz0 hz1 42 j (by decide +kernel)
  · exact row_19 z hz0 hz1 43 j (by decide +kernel)
  · exact row_20 z hz0 hz1 44 j (by decide +kernel)
  · exact row_21 z hz0 hz1 45 j (by decide +kernel)
  · exact row_22 z hz0 hz1 46 j (by decide +kernel)
  · exact row_23 z hz0 hz1 47 j (by decide +kernel)

theorem residual_nonnegative (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (u : C24) :
    0 ≤ (pair u (CPhysTail016IsolatedRows231.residual h)).re := by
  let z := h / (1 + s h)
  have hz := CPhysHalfAngleChart144.half_angle_inverse h hh0 hh1
  change 0 < z ∧ z < 1 ∧ 2*z/(1+z^2) = h at hz
  rcases hz with ⟨hz0, hz1, hh⟩
  let x : Fin (24+24) → ℝ := Fin.addCases (fun i => (u i).re) (fun i => (u i).im)
  have hp := B016.cert016_full z hz0.le hz1.le x
  have he : (∑ i : Fin (24+24), ∑ j : Fin (24+24),
      B557.pev (B557.pget B016.Q016 i.val j.val) z * x i * x j) =
      scale z * (∑ i : Fin (24+24), ∑ j : Fin (24+24),
        realification h i j * x i * x j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [all_rows z hz0 hz1 i j, hh]
    ring
  rw [he] at hp
  have hpos := CPhysTail016IsolatedRows231.scale_pos z hz0 hz1
  have hquad : 0 ≤ ∑ i : Fin (24+24), ∑ j : Fin (24+24),
      realification h i j * x i * x j := by nlinarith
  have hr := CPhysRealification140.quadratic_realification (CPhysTail016IsolatedRows231.residual h) u
  change (pair u (CPhysTail016IsolatedRows231.residual h)).re =
    ∑ i : Fin (24+24), ∑ j : Fin (24+24), realification h i j * x i * x j at hr
  rw [hr]
  exact hquad

theorem mode_action (b : ℝ) (u : C24) (k : Fin 24) :
    (∑ j : Fin 24, mode b k j * u j) =
      Complex.I * (4 : ℂ) * u k + mv G u k + (b : ℂ) * mv L u k := by
  simp only [mode, CPhysOutputHermitianSymmetries134.lift,
    Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, mv,
    Complex.ofRealHom_eq_coe, Complex.ofReal_add, Complex.ofReal_mul,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  ring

theorem mode_zero_action (u : C24) (k : Fin 24) :
    (∑ j : Fin 24, mode 0 k j * u j) =
      Complex.I * (4 : ℂ) * u k + mv G u k := by
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using mode_action 0 u k

theorem residual_pairing (h : ℝ) (u : C24) :
    (pair u (CPhysTail016IsolatedRows231.residual h)).re =
      square (fun k => Complex.I * (4 : ℂ) * u k +
        mv G u k + (a h : ℂ) * mv L u k) / p h +
      (∑ i : Fin 24, ∑ j : Fin 24, star (u i) *
        (CPhysOutputHermitianSymmetries134.lift
          (ZPN209.litN h (s h)) i j) * u j).re /
            (h ^ 2 * (q h) ^ 2) +
      (1 / (16 * h ^ 2) + 39 / 64) * square u -
      (1 / 16 : ℝ) * square
        (fun k => Complex.I * (4 : ℂ) * u k + mv G u k) / p h := by
  rw [CPhysTail016IsolatedRows231.residual, pair_add, pair_add, pair_smul, pair_sub, pair_smul,
    pair_smul, pair_smul, pair_one,
    pair_gram u _ (mode (a h)) (mode_action (a h) u),
    pair_gram u _ (mode 0) (mode_zero_action u)]
  have hc : (1 / 16 : ℂ) = ((1 / 16 : ℝ) : ℂ) := by norm_num
  rw [hc]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    re_sum_star_mul_self]
  change _ = _ / p h + (pair u (CPhysOutputHermitianSymmetries134.lift
    (ZPN209.litN h (s h)))).re / (h ^ 2 * (q h) ^ 2) + _ - _
  ring

theorem literal_tail016_physical_base_four
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) (u : C24) :
    0 ≤
      square (fun k => Complex.I * (4 : ℂ) * u k +
        mv G u k + (a h : ℂ) * mv L u k) / p h +
      (∑ i : Fin 24, ∑ j : Fin 24, star (u i) *
        (CPhysOutputHermitianSymmetries134.lift
          (ZPN209.litN h (s h)) i j) * u j).re /
            (h ^ 2 * (q h) ^ 2) +
      (1 / (16 * h ^ 2) + 39 / 64) * square u -
      (1 / 16 : ℝ) * square
        (fun k => Complex.I * (4 : ℂ) * u k + mv G u k) / p h := by
  rw [← residual_pairing h u]
  exact residual_nonnegative h hh0 hh1 u
end CPhysTail016PhysicalBase237
