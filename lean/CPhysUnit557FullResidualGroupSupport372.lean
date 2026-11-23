import CPhysUnit557ModeGroupSupport275
import CPhysUnit557NumeratorGroupSupport275
import CPhysUnit557CorrectionGroupProducts275
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557FullResidualGroupSupport372

theorem mode_quadratic_group_support (g : Fin 8) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let Lambda : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
      (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Lambda + 1) := by
  intro idx Lambda
  have hM : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) CPhysUnitLambda145.ModeM :=
    CPhysUnit557ModeGroupSupport275.literal_mode_group_support g
  have hL : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) Lambda :=
    CPhysUnit557Rows04_05Clearing272Entry.inv_Lambda hM
  exact CPhysUnit557Rows04_05Clearing272Entry.inv_add
    (CPhysUnit557Rows04_05Clearing272Entry.inv_add
      (CPhysUnit557Rows04_05Clearing272Entry.inv_mul hM hM)
      (CPhysUnit557Rows04_05Clearing272Entry.inv_smul (2 : ℝ) hL))
    CPhysUnit557Rows04_05Clearing272Entry.inv_one

theorem literal_full_residual_group_support
    (raw : Fin 8 → List (List (List ℚ))) (z : ℝ) (g : Fin 8) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    let Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun k i j =>
      ∑ b : Fin 8, if i.val ∈ idx b ∧ j.val ∈ idx b then
        ((((((raw b).getD k.val []).getD ((idx b).idxOf i.val) []).getD
          ((idx b).idxOf j.val) 0) : ℚ) : ℝ)
      else 0;
    let alpha : ℝ := 556 / 557;
    let delta : ℝ := 1 / 557;
    let Lambda : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let e : ℝ := 4 * z - d;
    let A48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (e ^ l.val * d ^ (7 - l.val)) • Cj l;
    let B48 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      ∑ l : Fin 8, (2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) • Cj l;
    let Pclear : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      (9 * d ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) +
      (4 * alpha * z ^ 2 * k ^ 2 * d ^ 18) •
        (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Lambda + 1) +
      ((alpha / 4 - delta) * k ^ 2 * d ^ 20) • 1 +
      (48 * z ^ 2 * k * d ^ 20) •
        rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
      (144 * z ^ 2 * b ^ 2 * d ^ 20) •
        rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L) +
      (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) • A48 +
      (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) • B48 -
      (16 * z ^ 4 * k ^ 2 * d ^ 9) • (Lambda * A48 + A48 * Lambda) -
      (16 * z ^ 4 * b ^ 2 * k ^ 2 / alpha) • (A48 * A48);
    CPhysUnit557Rows04_05Clearing272Entry.Inv
      (fun i => i.val ∈ idx g) Pclear := by
  intro idx Cj alpha delta Lambda Gc rho d b k e A48 B48 Pclear
  have hMQuad : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
      (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Lambda + 1) :=
    mode_quadratic_group_support g
  have hOne : CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) 1 :=
    CPhysUnit557Rows04_05Clearing272Entry.inv_one
  have hNum :
      CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
        (rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b))) ∧
      CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
        (rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L))) ∧
      CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g)
        (rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L)) :=
    CPhysUnit557NumeratorGroupSupport275.literal_numerator_group_support (2 * z) b g
  have hCorr :
      CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) A48 ∧
      CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) B48 ∧
      CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) (Lambda * A48 + A48 * Lambda) ∧
      CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) (A48 * A48) :=
    CPhysUnit557CorrectionGroupProducts275.literal_correction_group_products raw
      (fun l : Fin 8 => e ^ l.val * d ^ (7 - l.val))
      (fun l : Fin 8 => 2 * (l.val : ℝ) * e ^ (l.val - 1) * d ^ (8 - l.val)) g
  have hT1 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (9 * d ^ 20) hNum.1
  have hT2 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (4 * alpha * z ^ 2 * k ^ 2 * d ^ 18) hMQuad
  have hT3 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul ((alpha / 4 - delta) * k ^ 2 * d ^ 20) hOne
  have hT4 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (48 * z ^ 2 * k * d ^ 20) hNum.2.1
  have hT5 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (144 * z ^ 2 * b ^ 2 * d ^ 20) hNum.2.2
  have hT6 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) hCorr.1
  have hT7 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) hCorr.2.1
  have hT8 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (16 * z ^ 4 * k ^ 2 * d ^ 9) hCorr.2.2.1
  have hT9 := CPhysUnit557Rows04_05Clearing272Entry.inv_smul (16 * z ^ 4 * b ^ 2 * k ^ 2 / alpha) hCorr.2.2.2
  exact CPhysUnit557Rows04_05Clearing272Entry.inv_sub
    (CPhysUnit557Rows04_05Clearing272Entry.inv_sub
      (CPhysUnit557Rows04_05Clearing272Entry.inv_add
        (CPhysUnit557Rows04_05Clearing272Entry.inv_add
          (CPhysUnit557Rows04_05Clearing272Entry.inv_sub
            (CPhysUnit557Rows04_05Clearing272Entry.inv_add
              (CPhysUnit557Rows04_05Clearing272Entry.inv_add
                (CPhysUnit557Rows04_05Clearing272Entry.inv_add hT1 hT2)
                hT3)
              hT4)
            hT5)
          hT6)
        hT7)
      hT8)
    hT9

end CPhysUnit557FullResidualGroupSupport372
