import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroLowerPotentialClearing173
import B557Sound
import DZBg2P
import DZBg4P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace ZP2Reduced
noncomputable def actual (t : ℝ) : Matrix (Fin 48) (Fin 48) ℝ :=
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
  c • (S.transpose * E * S)

noncomputable def clearedU (t : ℝ) : Mat24 :=
  let r := 1 + t^2
  let b := 1 - t^2
  let k := 3*t^4 + 10*t^2 + 3
  let Rt := CPhysZeroCurrentDerivativeClearing168.numerator t
  let Wt := X * Rt
  let Wtp := X * CPhysZeroCurrentDerivativeClearing168.numeratorp t
  let d := 2*t*r*k
  let dp := (2+6*t^2)*k + 2*t*r*(12*t^3+20*t)
  (2:ℝ) • (Rt.transpose * Rt) - b • (d • Wtp - dp • Wt) -
    ((1/100:ℝ)*(2*t^2*b^2*k^2+2*b^2*k^2*r^2)) • (1:Mat24) -
    ((8/100:ℝ)*t^2*k^2*r^2) • (G.transpose * G)

noncomputable def diagonalD (t : ℝ) : Mat24 := Matrix.diagonal (fun i =>
  if CPhysZeroFixedCorrection169Application.localIndex i = 0 then (1:ℝ) else 1-t)

noncomputable def A (t : ℝ) : Mat24 :=
  (2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) •
    Matrix.diagonal CPhysZeroCertificateBasis163.gammaR
noncomputable def B (t : ℝ) : Mat24 :=
  (-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) •
    (CPhysZeroFixedCorrection169Application.evalMatrix t * diagonalD t)
noncomputable def C (t : ℝ) : Mat24 :=
  ((1-t)^2)⁻¹ • (diagonalD t *
    (CPhysZeroFixedCorrection169Application.basis.transpose * clearedU t *
       CPhysZeroFixedCorrection169Application.basis -
      (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) •
        (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
          CPhysZeroFixedCorrection169Application.evalMatrix t)) * diagonalD t)
noncomputable def reduced (t : ℝ) : Matrix (Fin 48) (Fin 48) ℝ :=
  CPhysZeroPhysicalScaledCongruence176.block (A t) (B t) (B t).transpose (C t)

theorem actual_reduction (t : ℝ) (ht0 : 0<t) (ht1 : t<1) : actual t = reduced t := by
  have hz := CPhysZeroPhysicalScaledCongruence176.literal_zero_scaled_coupled_matrix t ht0 ht1
  have hu := CPhysZeroLowerPotentialClearing173.literal_zero_lower_potential_half_angle t ht0 ht1
  dsimp only at hz hu
  change actual t = _ at hz
  rw [hz]
  dsimp only [reduced, A, B, C, diagonalD, clearedU]
  rw [hu]
  rfl

theorem strict_member : (0:ℝ) < 1/2 ∧ (1/2:ℝ) < 1 := by norm_num
theorem boundary_nonmembers :
  ¬ ((0:ℝ)<0 ∧ (0:ℝ)<1) ∧ ¬ ((0:ℝ)<1 ∧ (1:ℝ)<1) := by norm_num
end ZP2Reduced
