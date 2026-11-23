import CPhysZeroEncodedBlock1Reduction180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock1Matching180
open CPhysZeroFixedCorrection169Application

theorem numerator_expansion (t : ℝ) : CPhysZeroCurrentDerivativeClearing168.numerator t =
  (12*t^6 + 40*t^4 + 12*t^2) • (Y*G) +
  (6*t^7 + 14*t^5 - 14*t^3 - 6*t) • (X*Y*G) +
  (-24*t^6 + 48*t^4 - 24*t^2) • (Y*L) +
  (-12*t^7 + 36*t^5 - 36*t^3 + 12*t) • (X*Y*L) +
  (-6*t^7 + 18*t^5 - 18*t^3 + 6*t) • (CPhysZeroCurrentDerivativeClearing168.Vxy) +
  (-3*t^8 + 12*t^6 - 18*t^4 + 12*t^2 - 3) • (X*CPhysZeroCurrentDerivativeClearing168.Vxy) +
  (-6*t^7 - 78*t^5 + 78*t^3 + 6*t) • (CPhysZeroCurrentDerivativeClearing168.VT) +
  (-3*t^8 - 36*t^6 + 78*t^4 - 36*t^2 - 3) • (X*CPhysZeroCurrentDerivativeClearing168.VT) +
  (3*t^7 + 7*t^5 - 7*t^3 - 3*t) • ((1:Mat24)) := by
  simp only [CPhysZeroCurrentDerivativeClearing168.numerator,
    CPhysZeroCurrentDerivativeClearing168.numeratorp,
    CPhysZeroCurrentDerivativeClearing168.Pf, CPhysZeroCurrentDerivativeClearing168.Ppf,
    CPhysZeroCurrentDerivativeClearing168.Ff, CPhysZeroCurrentDerivativeClearing168.Fpf,
    CPhysZeroCurrentDerivativeClearing168.Jf, CPhysZeroCurrentDerivativeClearing168.Jpf,
    CPhysZeroCurrentDerivativeClearing168.Tf, CPhysZeroCurrentDerivativeClearing168.Tpf,
    CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem numeratorp_expansion (t : ℝ) : CPhysZeroCurrentDerivativeClearing168.numeratorp t =
  (72*t^5 + 160*t^3 + 24*t) • (Y*G) +
  (42*t^6 + 70*t^4 - 42*t^2 - 6) • (X*Y*G) +
  (-144*t^5 + 192*t^3 - 48*t) • (Y*L) +
  (-84*t^6 + 180*t^4 - 108*t^2 + 12) • (X*Y*L) +
  (-42*t^6 + 90*t^4 - 54*t^2 + 6) • (CPhysZeroCurrentDerivativeClearing168.Vxy) +
  (-24*t^7 + 72*t^5 - 72*t^3 + 24*t) • (X*CPhysZeroCurrentDerivativeClearing168.Vxy) +
  (-42*t^6 - 390*t^4 + 234*t^2 + 6) • (CPhysZeroCurrentDerivativeClearing168.VT) +
  (-24*t^7 - 216*t^5 + 312*t^3 - 72*t) • (X*CPhysZeroCurrentDerivativeClearing168.VT) +
  (21*t^6 + 35*t^4 - 21*t^2 - 3) • ((1:Mat24)) := by
  simp only [CPhysZeroCurrentDerivativeClearing168.numerator,
    CPhysZeroCurrentDerivativeClearing168.numeratorp,
    CPhysZeroCurrentDerivativeClearing168.Pf, CPhysZeroCurrentDerivativeClearing168.Ppf,
    CPhysZeroCurrentDerivativeClearing168.Ff, CPhysZeroCurrentDerivativeClearing168.Fpf,
    CPhysZeroCurrentDerivativeClearing168.Jf, CPhysZeroCurrentDerivativeClearing168.Jpf,
    CPhysZeroCurrentDerivativeClearing168.Tf, CPhysZeroCurrentDerivativeClearing168.Tpf,
    CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp,
    Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, Matrix.mul_assoc]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring
end CPhysZeroEncodedBlock1Matching180
