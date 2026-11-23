import C602LowerTransfer
import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroLowerPotentialClearing173
import B557Sound
import DZBg7P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroBlock7LowerMatching602
theorem regionC (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (i j : Fin 4) :
  let ρ : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  B557.pev (B557.pget BZB.P_zbg7 (4 + i.val) (4 + j.val)) t = (1600 : ℝ) *
    (((1 - t) ^ 2)⁻¹ •
      (D * (O.transpose * ((8 * t ^ 2 * (1 - t ^ 2) ^ 2 * k ^ 2) • U) * O -
        (4 * (1 - t ^ 2) * k ^ 2 * ρ ^ 2) •
          (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
            CPhysZeroFixedCorrection169Application.evalMatrix t)) * D))
      (![20, 21, 22, 23] i) (![20, 21, 22, 23] j) := by
  intro ρ k h O D Rh Kp V U
  have hU := CPhysZeroLowerPotentialClearing173.literal_zero_lower_potential_half_angle t ht0 ht1
  change (8*t^2*(1-t^2)^2*k^2) • U = C602LowerTransfer.clearedU t at hU
  rw [hU]
  have hidx (a : Fin 4) : (![20,21,22,23] a : Fin 24) = C602RestrictedActions.idx a := by
    fin_cases a <;> rfl
  have hloc (a : Fin 4) : CPhysZeroFixedCorrection169Application.localIndex (C602RestrictedActions.idx a) = a := by
    fin_cases a <;> rfl
  rw [hidx, hidx]
  dsimp only [D]
  simp only [Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, hloc]
  change B557.pev (B557.pget BZB.P_zbg7 (4+i.val) (4+j.val)) t =
    (1600 : ℝ) * (((1-t)^2)⁻¹ * (C602LowerTransfer.dR t i * C602LowerTransfer.core t i j * C602LowerTransfer.dR t j))
  exact C602LowerTransfer.scalar_transfer t ht1 i j

theorem literal_encoded_zero_block_7_lower
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (a b : Fin 8) (ha : 4 ≤ a.val) (hb : 4 ≤ b.val) :
  let ρ : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h;
  let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
    (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + (h ^ 2)⁻¹ • (1 : Mat24);
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V;
  let Qp : Mat24 := fun i j => deriv (fun u : ℝ =>
    CPhysZeroFixedCorrection169Application.fixedQ u i j) h;
  let E : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroCoupledBlockExpansion578.coupled
      (((99 / 100 : ℝ) * p h) • (1 : Mat24))
      (CPhysZeroFixedCorrection169Application.fixedQ h) (U - Qp);
  let S : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    CPhysZeroPhysicalScaledCongruence176.block
      ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D));
  let c : ℝ := 2 * ρ ^ 2 * (1 + t) ^ 2 * k ^ 2;
  let κ : Fin 8 → Fin (24 + 24) :=
    ![20, 21, 22, 23, 44, 45, 46, 47];
  B557.pev (B557.pget BZB.P_zbg7 a.val b.val) t =
    (1600 : ℝ) * (c • (S.transpose * E * S)) (κ a) (κ b) := by
  intro ρ k h O D Rh Kp V U Qp E S c κ
  have hZ : c • (S.transpose * E * S) =
      CPhysZeroPhysicalScaledCongruence176.block
        ((2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * k ^ 2) •
          Matrix.diagonal CPhysZeroCertificateBasis163.gammaR)
        ((-4 * ρ * (1 + t) ^ 2 * k ^ 2 / (1 - t)) •
          (CPhysZeroFixedCorrection169Application.evalMatrix t * D))
        ((-4 * ρ * (1 + t) ^ 2 * k ^ 2 / (1 - t)) •
          (CPhysZeroFixedCorrection169Application.evalMatrix t * D)).transpose
        (((1 - t) ^ 2)⁻¹ •
          (D * (O.transpose * ((8 * t ^ 2 * (1 - t ^ 2) ^ 2 * k ^ 2) • U) * O -
            (4 * (1 - t ^ 2) * k ^ 2 * ρ ^ 2) •
              (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
                CPhysZeroFixedCorrection169Application.evalMatrix t)) * D)) :=
    CPhysZeroPhysicalScaledCongruence176.literal_zero_scaled_coupled_matrix t ht0 ht1
  rw [hZ]
  have hκR : ∀ i : Fin 4, κ (Fin.natAdd 4 i) = Fin.natAdd 24 (![20, 21, 22, 23] i) := by
    intro i; fin_cases i <;> rfl
  let i : Fin 4 := ⟨a.val-4, by omega⟩
  let j : Fin 4 := ⟨b.val-4, by omega⟩
  have haR : a = Fin.natAdd 4 i := by apply Fin.ext; dsimp [i, Fin.natAdd]; omega
  have hbR : b = Fin.natAdd 4 j := by apply Fin.ext; dsimp [j, Fin.natAdd]; omega
  rw [haR, hbR, hκR, hκR]
  simp only [CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_right, Fin.coe_natAdd]
  exact regionC t ht0 ht1 i j
end CPhysZeroBlock7LowerMatching602
