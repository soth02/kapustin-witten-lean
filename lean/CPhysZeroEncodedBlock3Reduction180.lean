import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroLowerPotentialClearing173
import B557Sound
import DZBg3P
import DZBg5P
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock3Matching180
noncomputable def physical (t : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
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

noncomputable def clearU (t : ℝ) : Mat24 :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  let Rt := CPhysZeroCurrentDerivativeClearing168.numerator t
  let Wt := X*Rt
  let Wtp := X*CPhysZeroCurrentDerivativeClearing168.numeratorp t
  let d := 2*t*r*k
  let dp := (2+6*t^2)*k+2*t*r*(12*t^3+20*t)
  (2:ℝ) • (Rt.transpose*Rt) - b • (d • Wtp-dp • Wt) -
    ((1/100:ℝ)*(2*t^2*b^2*k^2+2*b^2*k^2*r^2)) • (1:Mat24) -
    ((8/100:ℝ)*t^2*k^2*r^2) • (G.transpose*G)

noncomputable def reduced (t : ℝ) : Matrix (Fin (24+24)) (Fin (24+24)) ℝ :=
  let r := 1+t^2
  let b := 1-t^2
  let k := 3*t^4+10*t^2+3
  let O := CPhysZeroFixedCorrection169Application.basis
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)
  let Γ := Matrix.diagonal CPhysZeroCertificateBasis163.gammaR
  let A := (2*(99/100:ℝ)*(1+t)^4*k^2) • Γ
  let B := (-4*r*(1+t)^2*k^2/(1-t)) •
    (CPhysZeroFixedCorrection169Application.evalMatrix t*D)
  let C := ((1-t)^2)⁻¹ •
    (D*(O.transpose*clearU t*O - (4*b*k^2*r^2) •
      (t • CPhysZeroFixedCorrection169Application.primeMatrix t-
        CPhysZeroFixedCorrection169Application.evalMatrix t))*D)
  CPhysZeroPhysicalScaledCongruence176.block A B B.transpose C

theorem physical_eq_reduced (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    physical t = reduced t := by
  have hs := CPhysZeroPhysicalScaledCongruence176.literal_zero_scaled_coupled_matrix t ht0 ht1
  have hu := CPhysZeroLowerPotentialClearing173.literal_zero_lower_potential_half_angle t ht0 ht1
  dsimp only at hs hu
  rw [hu] at hs
  exact hs
end CPhysZeroEncodedBlock3Matching180
