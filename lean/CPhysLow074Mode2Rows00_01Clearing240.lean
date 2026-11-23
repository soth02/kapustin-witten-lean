import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import CPhysLow074Mode2Rows00_01Row00Port240
import CPhysLow074Mode2Rows00_01Row01Port240
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows00_01Clearing240
open CPhysLow074Mode2Rows00_01Row00Port240 in
theorem literal_low074_mode_2_row_00
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 0 ∨ i.val = 24) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (2 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j := by
  intro idx tab Q h Fn Mn E Er
  change CPhysLow074Mode2Rows00_01Row00Port240.Q z i j =
    scale z * CPhysLow074Mode2Rows00_01Row00Port240.Er (H z) i j
  rcases hi with hi | hi
  · have hir : i = (0 : Fin (24 + 24)) := Fin.ext hi
    subst i
    fin_cases j
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 0 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 0).re)
      rw [Q_0_0]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (0 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 1 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 1).re)
      rw [Q_0_1]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (1 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 2 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 2).re)
      rw [Q_0_2]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (2 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 3 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 3).re)
      rw [Q_0_3]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (3 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 4 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 4).re)
      rw [Q_0_4]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (4 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 5 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 5).re)
      rw [Q_0_5]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (5 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 6 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 6).re)
      rw [Q_0_6]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (6 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 7 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 7).re)
      rw [Q_0_7]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (7 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 8 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 8).re)
      rw [Q_0_8]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (8 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 9 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 9).re)
      rw [Q_0_9]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (9 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 10 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 10).re)
      rw [Q_0_10]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (10 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 11 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 11).re)
      rw [Q_0_11]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (11 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 12 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 12).re)
      rw [Q_0_12]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (12 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 13 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 13).re)
      rw [Q_0_13]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (13 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 14 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 14).re)
      rw [Q_0_14]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (14 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 15 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 15).re)
      rw [Q_0_15]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (15 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 16 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 16).re)
      rw [Q_0_16]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (16 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 17 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 17).re)
      rw [Q_0_17]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (17 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 18 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 18).re)
      rw [Q_0_18]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (18 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 19 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 19).re)
      rw [Q_0_19]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (19 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 20 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 20).re)
      rw [Q_0_20]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (20 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 21 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 21).re)
      rw [Q_0_21]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (21 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 22 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 22).re)
      rw [Q_0_22]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (22 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 23 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 23).re)
      rw [Q_0_23]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (23 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 24 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 0).im)
      rw [Q_0_24]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 25 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 1).im)
      rw [Q_0_25]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 26 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 2).im)
      rw [Q_0_26]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 27 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 3).im)
      rw [Q_0_27]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 28 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 4).im)
      rw [Q_0_28]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 29 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 5).im)
      rw [Q_0_29]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 30 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 6).im)
      rw [Q_0_30]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 31 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 7).im)
      rw [Q_0_31]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 32 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 8).im)
      rw [Q_0_32]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 33 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 9).im)
      rw [Q_0_33]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 34 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 10).im)
      rw [Q_0_34]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 35 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 11).im)
      rw [Q_0_35]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 36 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 12).im)
      rw [Q_0_36]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 37 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 13).im)
      rw [Q_0_37]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 38 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 14).im)
      rw [Q_0_38]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 39 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 15).im)
      rw [Q_0_39]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 40 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 16).im)
      rw [Q_0_40]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 41 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 17).im)
      rw [Q_0_41]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 42 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 18).im)
      rw [Q_0_42]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 43 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 19).im)
      rw [Q_0_43]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 44 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 20).im)
      rw [Q_0_44]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 45 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 21).im)
      rw [Q_0_45]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 46 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 22).im)
      rw [Q_0_46]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 0 47 = scale z * (-(CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 23).im)
      rw [Q_0_47]
      rw [E_r0_im]
      ring
  · have hir : i = (24 : Fin (24 + 24)) := Fin.ext hi
    subst i
    fin_cases j
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 0 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 0).im)
      rw [Q_24_0]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 1 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 1).im)
      rw [Q_24_1]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 2 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 2).im)
      rw [Q_24_2]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 3 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 3).im)
      rw [Q_24_3]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 4 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 4).im)
      rw [Q_24_4]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 5 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 5).im)
      rw [Q_24_5]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 6 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 6).im)
      rw [Q_24_6]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 7 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 7).im)
      rw [Q_24_7]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 8 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 8).im)
      rw [Q_24_8]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 9 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 9).im)
      rw [Q_24_9]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 10 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 10).im)
      rw [Q_24_10]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 11 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 11).im)
      rw [Q_24_11]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 12 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 12).im)
      rw [Q_24_12]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 13 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 13).im)
      rw [Q_24_13]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 14 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 14).im)
      rw [Q_24_14]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 15 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 15).im)
      rw [Q_24_15]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 16 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 16).im)
      rw [Q_24_16]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 17 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 17).im)
      rw [Q_24_17]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 18 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 18).im)
      rw [Q_24_18]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 19 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 19).im)
      rw [Q_24_19]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 20 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 20).im)
      rw [Q_24_20]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 21 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 21).im)
      rw [Q_24_21]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 22 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 22).im)
      rw [Q_24_22]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 23 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 23).im)
      rw [Q_24_23]
      rw [E_r0_im]
      ring
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 24 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 0).re)
      rw [Q_24_24]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (0 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 25 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 1).re)
      rw [Q_24_25]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (1 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 26 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 2).re)
      rw [Q_24_26]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (2 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 27 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 3).re)
      rw [Q_24_27]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (3 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 28 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 4).re)
      rw [Q_24_28]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (4 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 29 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 5).re)
      rw [Q_24_29]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (5 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 30 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 6).re)
      rw [Q_24_30]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (6 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 31 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 7).re)
      rw [Q_24_31]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (7 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 32 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 8).re)
      rw [Q_24_32]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (8 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 33 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 9).re)
      rw [Q_24_33]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (9 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 34 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 10).re)
      rw [Q_24_34]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (10 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 35 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 11).re)
      rw [Q_24_35]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (11 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 36 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 12).re)
      rw [Q_24_36]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (12 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 37 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 13).re)
      rw [Q_24_37]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (13 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 38 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 14).re)
      rw [Q_24_38]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (14 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 39 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 15).re)
      rw [Q_24_39]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (15 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 40 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 16).re)
      rw [Q_24_40]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (16 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 41 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 17).re)
      rw [Q_24_41]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (17 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 42 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 18).re)
      rw [Q_24_42]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (18 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 43 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 19).re)
      rw [Q_24_43]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (19 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 44 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 20).re)
      rw [Q_24_44]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (20 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 45 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 21).re)
      rw [Q_24_45]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (21 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 46 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 22).re)
      rw [Q_24_46]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (22 : Fin 24)).symm
    · change CPhysLow074Mode2Rows00_01Row00Port240.Q z 24 47 = scale z * ((CPhysLow074Mode2Rows00_01Row00Port240.E (H z) 0 23).re)
      rw [Q_24_47]
      simpa [Prow, Fin.ext_iff, Fin.coe_ofNat_eq_mod] using (scaled_E_r0 z hz0 hz1 (23 : Fin 24)).symm

open CPhysLow074Mode2Rows00_01Row01Port240 in
theorem literal_low074_mode_2_row_01
    (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1)
    (i j : Fin (24 + 24)) (hi : i.val = 1 ∨ i.val = 25) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let tab : Fin 8 → B557.Raw3 := ![B074.Q_n2g0, B074.Q_n2g1, B074.Q_n2g2, B074.Q_n2g3, B074.Q_n2g4, B074.Q_n2g5, B074.Q_n2g6, B074.Q_n2g7];
    let Q : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        B557.pev (B557.pget (tab b) ((idx b).idxOf i.val) ((idx b).idxOf j.val)) z
      else 0;
    let h : ℝ := 2 * z / (1 + z ^ 2);
    let Fn : Matrix (Fin 24) (Fin 24) ℂ :=
      (Complex.I * (2 : ℂ)) • (1 : Matrix (Fin 24) (Fin 24) ℂ) +
        CPhysOutputHermitianSymmetries134.lift (G + a h • L);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (2 : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) -
        Complex.I • CPhysOutputHermitianSymmetries134.lift G;
    let E : Matrix (Fin 24) (Fin 24) ℂ :=
      (((p h)⁻¹ : ℝ) : ℂ) • (Fn.conjTranspose * Fn) +
      (((h ^ 2 * (q h) ^ 2)⁻¹ : ℝ) : ℂ) •
        CPhysOutputHermitianSymmetries134.lift (ZPN209.litN h (s h)) +
      ((1 / (4 * h ^ 2) : ℝ) : ℂ) • 1 +
      (2 : ℂ) • Mn - ((h ^ 2 / p h : ℝ) : ℂ) • (Mn * Mn);
    let Er : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun r c =>
      Fin.addCases
        (fun a => Fin.addCases (fun b => (E a b).re) (fun b => -(E a b).im) c)
        (fun a => Fin.addCases (fun b => (E a b).im) (fun b => (E a b).re) c) r;
    Q i j = (16 * z ^ 2 * (1 - z ^ 2) ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) ^ 2) * Er i j := by
  intro idx tab Q h Fn Mn E Er
  show qmat z i j = lam z * realify (resid (2 * z / (1 + z ^ 2))) i j
  rcases hi with hi | hi
  · obtain rfl : i = Fin.castAdd 24 (1 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_LL]; exact quad_LL z hz0 hz1 k
    | right k => rw [realify_LR, mul_neg]; exact quad_LR z hz0 hz1 k
  · obtain rfl : i = Fin.natAdd 24 (1 : Fin 24) := Fin.ext (by simpa using hi)
    induction j using Fin.addCases with
    | left k => rw [realify_RL]; exact quad_RL z hz0 hz1 k
    | right k => rw [realify_RR]; exact quad_RR z hz0 hz1 k
end CPhysLow074Mode2Rows00_01Clearing240
