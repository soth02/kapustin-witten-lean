import S57R656Setup
import Mathlib.Tactic.NoncommRing
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace S57R656

theorem jtriple : (KWCPhys363.j * KWCPhys363.j) * KWCPhys363.j = -KWCPhys363.j := by
  calc
    _ = KWCPhys363.j ^ 3 := by noncomm_ring
    _ = _ := CPhysUnitLambda145.j_cube
theorem jtriple_left : KWCPhys363.j * (KWCPhys363.j * KWCPhys363.j) = -KWCPhys363.j := by
  rw [← mul_assoc, jtriple]
theorem jfour : (KWCPhys363.j * KWCPhys363.j) * (KWCPhys363.j * KWCPhys363.j) =
    -(KWCPhys363.j * KWCPhys363.j) := by
  rw [← mul_assoc, jtriple, neg_mul]
theorem ttriple : (adT * adT) * adT = -adT := by
  calc
    _ = adT ^ 3 := by noncomm_ring
    _ = _ := CPhysUnitLambda145.adT_cube
theorem ttriple_left : adT * (adT * adT) = -adT := by
  rw [← mul_assoc, ttriple]
theorem tfour : (adT * adT) * (adT * adT) = -(adT * adT) := by
  rw [← mul_assoc, ttriple, neg_mul]

theorem g2tensor : G*G =
    kr (KWCPhys363.j*KWCPhys363.j) 1 + (2:ℝ) • kr KWCPhys363.j adT + kr 1 (adT*adT) := by
  simp only [G, L, add_mul, mul_add, kr_mul, Matrix.one_mul, Matrix.mul_one]
  ext r c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem g3tensor : (G*G)*G =
    -(kr KWCPhys363.j 1) + (3:ℝ) • kr (KWCPhys363.j*KWCPhys363.j) adT +
    (3:ℝ) • kr KWCPhys363.j (adT*adT) - kr 1 adT := by
  simp only [G, L, add_mul, mul_add, kr_mul, Matrix.one_mul, Matrix.mul_one,
    jtriple, jtriple_left, ttriple, ttriple_left, kr_neg_left, kr_neg_right]
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem g4tensor : (G*G)*(G*G) =
    -(kr (KWCPhys363.j*KWCPhys363.j) 1) - (8:ℝ) • kr KWCPhys363.j adT +
    (6:ℝ) • kr (KWCPhys363.j*KWCPhys363.j) (adT*adT) - kr 1 (adT*adT) := by
  simp only [G, L, add_mul, mul_add, kr_mul, Matrix.one_mul, Matrix.mul_one,
    jtriple, jtriple_left, jfour, ttriple, ttriple_left, tfour,
    kr_neg_left, kr_neg_right, neg_neg]
  ext r c
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem lamrow24 (t : Fin 48) : Λ 24 t = if t=24 then 1 else 0 := by
  refine Fin.addCases (motive := fun t : Fin (24+24) => Λ 24 t = if t=24 then 1 else 0)
    (fun c : Fin 24 => ?_) (fun c : Fin 24 => ?_) t
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
      (Fin.natAdd 24 0) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ir]
    fin_cases c <;> norm_num [gr0, g3r0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM
      (Fin.natAdd 24 0) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.lambda_ii]
    fin_cases c <;> norm_num [ggr0, g4r0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

theorem msrow24 (t : Fin 48) :
    (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 24 t = if t=24 then 1 else 0 := by
  refine Fin.addCases (motive := fun t : Fin (24+24) =>
    (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM) 24 t = if t=24 then 1 else 0)
    (fun c : Fin 24 => ?_) (fun c : Fin 24 => ?_) t
  · change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 0) (Fin.castAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ir]
    fin_cases c <;> norm_num [gr0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
  · change (CPhysUnitLambda145.ModeM*CPhysUnitLambda145.ModeM)
      (Fin.natAdd 24 0) (Fin.natAdd 24 c) = _
    rw [CPhysUnit557ModeBlockCompression275.mode_square_ii]
    fin_cases c <;> norm_num [ggr0, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
end S57R656
