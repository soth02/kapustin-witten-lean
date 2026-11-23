import ZGECols192
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35GramEvaluation192
open CPhysZeroEncodedBlock3Algebra180 CPhysZeroEncodedBlock3Products180
set_option maxHeartbeats 800000 in
theorem e30 (t : ℝ) : (100 : ℝ) * gram t 3 0 = B557.pev ([-7200, 0, -86400, 0, 201600, 0, 86400, 0, -388800, 0, 86400, 0, 201600, 0, -86400, 0, -7200] : List ℤ) t := by
  norm_num [Matrix.smul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul, gram, rb, rpb, pf, jt, yf, xyf, yfp, xyfp, tb, xtb, tpb, xtpb, br, xr, gr,
    CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp,
    CPhysZeroCurrentDerivativeClearing168.den, CPhysZeroCurrentDerivativeClearing168.denp,
    col_B_0, col_B_1, col_B_2, col_B_3, col_B_4, col_B_5, col_B_6, col_B_7, col_XB_0, col_XB_1, col_XB_2, col_XB_3, col_XB_4, col_XB_5, col_XB_6, col_XB_7, col_G2B_0, col_G2B_1, col_G2B_2, col_G2B_3, col_G2B_4, col_G2B_5, col_G2B_6, col_G2B_7, col_YG2B_0, col_YG2B_1, col_YG2B_2, col_YG2B_3, col_YG2B_4, col_YG2B_5, col_YG2B_6, col_YG2B_7, col_YLB_0, col_YLB_1, col_YLB_2, col_YLB_3, col_YLB_4, col_YLB_5, col_YLB_6, col_YLB_7, col_XYG2B_0, col_XYG2B_1, col_XYG2B_2, col_XYG2B_3, col_XYG2B_4, col_XYG2B_5, col_XYG2B_6, col_XYG2B_7, col_XYLB_0, col_XYLB_1, col_XYLB_2, col_XYLB_3, col_XYLB_4, col_XYLB_5, col_XYLB_6, col_XYLB_7, col_VxyB_0, col_VxyB_1, col_VxyB_2, col_VxyB_3, col_VxyB_4, col_VxyB_5, col_VxyB_6, col_VxyB_7, col_VTB_0, col_VTB_1, col_VTB_2, col_VTB_3, col_VTB_4, col_VTB_5, col_VTB_6, col_VTB_7, col_XVxyB_0, col_XVxyB_1, col_XVxyB_2, col_XVxyB_3, col_XVxyB_4, col_XVxyB_5, col_XVxyB_6, col_XVxyB_7, col_XVTB_0, col_XVTB_1, col_XVTB_2, col_XVTB_3, col_XVTB_4, col_XVTB_5, col_XVTB_6, col_XVTB_7,
    Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val, B557.pev]
  <;> ring
set_option maxHeartbeats 800000 in
theorem e31 (t : ℝ) : (100 : ℝ) * gram t 3 1 = B557.pev ([0, 0, 0, -307200, 0, 307200, 0, 614400, 0, -614400, 0, -307200, 0, 307200] : List ℤ) t := by
  norm_num [Matrix.smul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul, gram, rb, rpb, pf, jt, yf, xyf, yfp, xyfp, tb, xtb, tpb, xtpb, br, xr, gr,
    CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp,
    CPhysZeroCurrentDerivativeClearing168.den, CPhysZeroCurrentDerivativeClearing168.denp,
    col_B_0, col_B_1, col_B_2, col_B_3, col_B_4, col_B_5, col_B_6, col_B_7, col_XB_0, col_XB_1, col_XB_2, col_XB_3, col_XB_4, col_XB_5, col_XB_6, col_XB_7, col_G2B_0, col_G2B_1, col_G2B_2, col_G2B_3, col_G2B_4, col_G2B_5, col_G2B_6, col_G2B_7, col_YG2B_0, col_YG2B_1, col_YG2B_2, col_YG2B_3, col_YG2B_4, col_YG2B_5, col_YG2B_6, col_YG2B_7, col_YLB_0, col_YLB_1, col_YLB_2, col_YLB_3, col_YLB_4, col_YLB_5, col_YLB_6, col_YLB_7, col_XYG2B_0, col_XYG2B_1, col_XYG2B_2, col_XYG2B_3, col_XYG2B_4, col_XYG2B_5, col_XYG2B_6, col_XYG2B_7, col_XYLB_0, col_XYLB_1, col_XYLB_2, col_XYLB_3, col_XYLB_4, col_XYLB_5, col_XYLB_6, col_XYLB_7, col_VxyB_0, col_VxyB_1, col_VxyB_2, col_VxyB_3, col_VxyB_4, col_VxyB_5, col_VxyB_6, col_VxyB_7, col_VTB_0, col_VTB_1, col_VTB_2, col_VTB_3, col_VTB_4, col_VTB_5, col_VTB_6, col_VTB_7, col_XVxyB_0, col_XVxyB_1, col_XVxyB_2, col_XVxyB_3, col_XVxyB_4, col_XVxyB_5, col_XVxyB_6, col_XVxyB_7, col_XVTB_0, col_XVTB_1, col_XVTB_2, col_XVTB_3, col_XVTB_4, col_XVTB_5, col_XVTB_6, col_XVTB_7,
    Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val, B557.pev]
  <;> ring
set_option maxHeartbeats 800000 in
theorem e32 (t : ℝ) : (100 : ℝ) * gram t 3 2 = 0 := by
  norm_num [Matrix.smul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul, gram, rb, rpb, pf, jt, yf, xyf, yfp, xyfp, tb, xtb, tpb, xtpb, br, xr, gr,
    CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp,
    CPhysZeroCurrentDerivativeClearing168.den, CPhysZeroCurrentDerivativeClearing168.denp,
    col_B_0, col_B_1, col_B_2, col_B_3, col_B_4, col_B_5, col_B_6, col_B_7, col_XB_0, col_XB_1, col_XB_2, col_XB_3, col_XB_4, col_XB_5, col_XB_6, col_XB_7, col_G2B_0, col_G2B_1, col_G2B_2, col_G2B_3, col_G2B_4, col_G2B_5, col_G2B_6, col_G2B_7, col_YG2B_0, col_YG2B_1, col_YG2B_2, col_YG2B_3, col_YG2B_4, col_YG2B_5, col_YG2B_6, col_YG2B_7, col_YLB_0, col_YLB_1, col_YLB_2, col_YLB_3, col_YLB_4, col_YLB_5, col_YLB_6, col_YLB_7, col_XYG2B_0, col_XYG2B_1, col_XYG2B_2, col_XYG2B_3, col_XYG2B_4, col_XYG2B_5, col_XYG2B_6, col_XYG2B_7, col_XYLB_0, col_XYLB_1, col_XYLB_2, col_XYLB_3, col_XYLB_4, col_XYLB_5, col_XYLB_6, col_XYLB_7, col_VxyB_0, col_VxyB_1, col_VxyB_2, col_VxyB_3, col_VxyB_4, col_VxyB_5, col_VxyB_6, col_VxyB_7, col_VTB_0, col_VTB_1, col_VTB_2, col_VTB_3, col_VTB_4, col_VTB_5, col_VTB_6, col_VTB_7, col_XVxyB_0, col_XVxyB_1, col_XVxyB_2, col_XVxyB_3, col_XVxyB_4, col_XVxyB_5, col_XVxyB_6, col_XVxyB_7, col_XVTB_0, col_XVTB_1, col_XVTB_2, col_XVTB_3, col_XVTB_4, col_XVTB_5, col_XVTB_6, col_XVTB_7,
    Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val, B557.pev]
  <;> ring
set_option maxHeartbeats 800000 in
theorem e33 (t : ℝ) : (100 : ℝ) * gram t 3 3 = B557.pev ([14364, 0, 60348, 0, 1374440, 0, 1568004, 0, 453752, 0, 1568004, 0, 1374440, 0, 60348, 0, 14364] : List ℤ) t := by
  norm_num [Matrix.smul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    smul_eq_mul, gram, rb, rpb, pf, jt, yf, xyf, yfp, xyfp, tb, xtb, tpb, xtpb, br, xr, gr,
    CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta,
    CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp,
    CPhysZeroCurrentDerivativeClearing168.den, CPhysZeroCurrentDerivativeClearing168.denp,
    col_B_0, col_B_1, col_B_2, col_B_3, col_B_4, col_B_5, col_B_6, col_B_7, col_XB_0, col_XB_1, col_XB_2, col_XB_3, col_XB_4, col_XB_5, col_XB_6, col_XB_7, col_G2B_0, col_G2B_1, col_G2B_2, col_G2B_3, col_G2B_4, col_G2B_5, col_G2B_6, col_G2B_7, col_YG2B_0, col_YG2B_1, col_YG2B_2, col_YG2B_3, col_YG2B_4, col_YG2B_5, col_YG2B_6, col_YG2B_7, col_YLB_0, col_YLB_1, col_YLB_2, col_YLB_3, col_YLB_4, col_YLB_5, col_YLB_6, col_YLB_7, col_XYG2B_0, col_XYG2B_1, col_XYG2B_2, col_XYG2B_3, col_XYG2B_4, col_XYG2B_5, col_XYG2B_6, col_XYG2B_7, col_XYLB_0, col_XYLB_1, col_XYLB_2, col_XYLB_3, col_XYLB_4, col_XYLB_5, col_XYLB_6, col_XYLB_7, col_VxyB_0, col_VxyB_1, col_VxyB_2, col_VxyB_3, col_VxyB_4, col_VxyB_5, col_VxyB_6, col_VxyB_7, col_VTB_0, col_VTB_1, col_VTB_2, col_VTB_3, col_VTB_4, col_VTB_5, col_VTB_6, col_VTB_7, col_XVxyB_0, col_XVxyB_1, col_XVxyB_2, col_XVxyB_3, col_XVxyB_4, col_XVxyB_5, col_XVxyB_6, col_XVxyB_7, col_XVTB_0, col_XVTB_1, col_XVTB_2, col_XVTB_3, col_XVTB_4, col_XVTB_5, col_XVTB_6, col_XVTB_7,
    Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val, B557.pev]
  <;> ring
end CPhysZeroBlock35GramEvaluation192
