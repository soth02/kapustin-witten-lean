import CPhysUnit557Rows04_05Clearing272Entry
import CPhysUnit557NumeratorGroupSupport275
import CPhysUnit557RawResidualExpansion240

set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

namespace CPhysUnit557ModeGroupSupport275
open CPhysUnit557NumeratorGroupSupport275

theorem ev_one : EvM (1 : Mat24) := by
  intro i k h
  exact Matrix.one_apply_ne (fun e => h (congrArg grpCls e))

theorem od_neg_G : OdM (-G) := by
  intro i k h
  rw [Matrix.neg_apply, od_G i k h, neg_zero]

theorem mode_re (r q : Fin 24) :
    (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcM) r q).re =
      (1 : Mat24) r q := by
  by_cases h : r = q <;>
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, GcM, h]

theorem mode_im (r q : Fin 24) :
    (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcM) r q).im =
      (-G) r q := by
  by_cases h : r = q <;>
    simp [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, GcM, h]

theorem mode_realification :
    (fun i j => Fin.addCases
      (fun r : Fin 24 => Fin.addCases
        (fun q : Fin 24 => (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcM) r q).re)
        (fun q : Fin 24 => -(((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcM) r q).im) j)
      (fun r : Fin 24 => Fin.addCases
        (fun q : Fin 24 => (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcM) r q).im)
        (fun q : Fin 24 => (((1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • GcM) r q).re) j) i) =
      CPhysUnitLambda145.ModeM := by
  ext i j
  refine Fin.addCases (fun r => ?_) (fun r => ?_) i <;>
    refine Fin.addCases (fun q => ?_) (fun q => ?_) j <;>
    simp only [CPhysUnitLambda145.ModeM, Fin.addCases_left, Fin.addCases_right,
      mode_re, mode_im, Matrix.one_apply, Matrix.neg_apply, neg_neg]

theorem literal_mode_group_support (g : Fin 8) :
    let idx : Fin 8 → List ℕ := ![[0, 9, 14, 16, 27, 37, 41, 42], [1, 5, 10, 15, 20, 26, 28, 35, 36, 43], [2, 4, 11, 12, 19, 25, 29, 34, 39, 44], [3, 13, 17, 18, 24, 33, 38, 40], [6, 45], [7, 23, 32, 46], [8, 22, 31, 47], [21, 30]];
    CPhysUnit557Rows04_05Clearing272Entry.Inv (fun i => i.val ∈ idx g) CPhysUnitLambda145.ModeM := by
  intro idx
  have h := block_inv (1 - Complex.I • GcM) (1 : Mat24) (-G)
    ev_one od_neg_G mode_re mode_im g
  rw [mode_realification] at h
  exact h

end CPhysUnit557ModeGroupSupport275
