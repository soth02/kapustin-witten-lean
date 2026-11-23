import CPhysZeroEncodedBlock3Products180
import CPhysZeroEncodedBlock3Entries180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock3Entries180
open CPhysZeroEncodedBlock3Matching180
open CPhysZeroEncodedBlock3Algebra180 CPhysZeroEncodedBlock3Products180
noncomputable def ds (t : ℝ) (i : Fin 24) : ℝ :=
  if CPhysZeroFixedCorrection169Application.localIndex i=0 then 1 else 1-t
theorem lower_reduced (t : ℝ) (a b : Fin 8) :
    reduced t (Fin.natAdd 24 (ix a)) (Fin.natAdd 24 (ix b)) =
      ((1-t)^2)⁻¹ * (ds t (ix a) *
        (gram t a b - (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2) *
          (t*CPhysZeroFixedCorrection169Application.primeMatrix t (ix a) (ix b) -
            CPhysZeroFixedCorrection169Application.evalMatrix t (ix a) (ix b)))) * ds t (ix b) := by
  have hg := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => M a b) (clearU_gram t)
  dsimp only [Matrix.submatrix_apply] at hg
  simp only [reduced, CPhysZeroPhysicalScaledCongruence176.block, Fin.addCases_right,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  rw [hg]
  simp only [ds, mul_assoc]
set_option maxHeartbeats 800000 in
theorem entry_3_4_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 4) t =
      (1600:ℝ) * reduced t (k3 4) (k3 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 4 4 = [57762, 115524, 138978, 375732, 1199217, 2218002, 6381008, -4475936, 23451683, -25598248, 33895367, -9884168, -27920847, 34122324, -83861213, 25629600, -17319225, -4855500, 44559675, -6720300, 25405650, -1178550, 3760425] := by decide +kernel
  rw [hp]
  change B557.pev [57762, 115524, 138978, 375732, 1199217, 2218002, 6381008, -4475936, 23451683, -25598248, 33895367, -9884168, -27920847, 34122324, -83861213, 25629600, -17319225, -4855500, 44559675, -6720300, 25405650, -1178550, 3760425] t =
    (1600:ℝ)*reduced t (Fin.natAdd 24 (ix 0)) (Fin.natAdd 24 (ix 0))
  rw [lower_reduced]
  change B557.pev [57762, 115524, 138978, 375732, 1199217, 2218002, 6381008, -4475936, 23451683, -25598248, 33895367, -9884168, -27920847, 34122324, -83861213, 25629600, -17319225, -4855500, 44559675, -6720300, 25405650, -1178550, 3760425] t = (1600:ℝ)*
    ((((1-t)^2)⁻¹ * ((1:ℝ) *
      (gram t 0 0 - (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2)*
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p00.derivative.eval t-CPhysZeroCorrectionBlock3PoleDivisibility165.p00.eval t))))*(1:ℝ))

  norm_num [Matrix.smul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33,
    CPhysZeroFixedCorrection169Application.primeMatrix, Polynomial.derivative_mul,
    ds, ix, gram, rb, rpb, pf, jt, yf, xyf, yfp, xyfp, tb, xtb, tpb, xtpb,
    br, xr, gr, CPhysZeroCurrentDerivativeClearing168.rho,
    CPhysZeroCurrentDerivativeClearing168.beta, CPhysZeroCurrentDerivativeClearing168.kap,
    CPhysZeroCurrentDerivativeClearing168.kapp, CPhysZeroCurrentDerivativeClearing168.den,
    CPhysZeroCurrentDerivativeClearing168.denp,
    B, XB, G2B, YG2B, YLB, XYG2B, XYLB, VxyB, VTB, XVxyB, XVTB,
    Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val,

    B557.pev, B557.pget, B557.dz, BZB.P_zbg3]
  <;> field_simp [hm]
  <;> ring
set_option maxHeartbeats 800000 in
theorem entry_3_4_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 5) t =
      (1600:ℝ) * reduced t (k3 4) (k3 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 4 5 = [-2925, -2925, -665250, 2240250, -15432850, 39015650, -72852200, 111317750, -143205450, 78328100, -35700300, -105982350, 218517300, -177770150, 215008000, -41592750, -19886625, 51509625, -104749650, 29306700, -44699850, 4209300, -5751000] := by decide +kernel
  rw [hp]
  change B557.pev [-2925, -2925, -665250, 2240250, -15432850, 39015650, -72852200, 111317750, -143205450, 78328100, -35700300, -105982350, 218517300, -177770150, 215008000, -41592750, -19886625, 51509625, -104749650, 29306700, -44699850, 4209300, -5751000] t =
    (1600:ℝ)*reduced t (Fin.natAdd 24 (ix 0)) (Fin.natAdd 24 (ix 1))
  rw [lower_reduced]
  change B557.pev [-2925, -2925, -665250, 2240250, -15432850, 39015650, -72852200, 111317750, -143205450, 78328100, -35700300, -105982350, 218517300, -177770150, 215008000, -41592750, -19886625, 51509625, -104749650, 29306700, -44699850, 4209300, -5751000] t = (1600:ℝ)*
    ((((1-t)^2)⁻¹ * ((1:ℝ) *
      (gram t 0 1 - (4*(1-t^2)*(3*t^4+10*t^2+3)^2*(1+t^2)^2)*
        (t*CPhysZeroCorrectionBlock3PoleDivisibility165.p01.derivative.eval t-CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t))))*(1-t))

  norm_num [Matrix.smul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33,
    CPhysZeroFixedCorrection169Application.primeMatrix, Polynomial.derivative_mul,
    ds, ix, gram, rb, rpb, pf, jt, yf, xyf, yfp, xyfp, tb, xtb, tpb, xtpb,
    br, xr, gr, CPhysZeroCurrentDerivativeClearing168.rho,
    CPhysZeroCurrentDerivativeClearing168.beta, CPhysZeroCurrentDerivativeClearing168.kap,
    CPhysZeroCurrentDerivativeClearing168.kapp, CPhysZeroCurrentDerivativeClearing168.den,
    CPhysZeroCurrentDerivativeClearing168.denp,
    B, XB, G2B, YG2B, YLB, XYG2B, XYLB, VxyB, VTB, XVxyB, XVTB,
    Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val,

    B557.pev, B557.pget, B557.dz, BZB.P_zbg3]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroEncodedBlock3Entries180
namespace CPhysZeroEncodedBlock3Matching180
open CPhysZeroEncodedBlock3Entries180
theorem actual_lower_3_4_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 4) t = (1600:ℝ)*physical t 32 32 := by
  rw [physical_eq_reduced t ht0 ht1]
  exact entry_3_4_4 t ht0 ht1
theorem actual_lower_3_4_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 5) t = (1600:ℝ)*physical t 32 33 := by
  rw [physical_eq_reduced t ht0 ht1]
  exact entry_3_4_5 t ht0 ht1
end CPhysZeroEncodedBlock3Matching180
