import CPhysZeroEncodedBlock3Algebra180
import CPhysZeroEncodedBlock3Reduction180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock3Products180
open CPhysZeroEncodedBlock3Algebra180 CPhysZeroCertificateBasis163
open CPhysZeroCurrentDerivativeClearing168
noncomputable def br := B.map (Int.cast : ℤ → ℝ)
noncomputable def xr := XB.map (Int.cast : ℤ → ℝ)
noncomputable def gr := (1/2 : ℝ) • G2B.map (Int.cast : ℤ → ℝ)

theorem X_B : X * br = xr := by
  unfold br xr
  rw [← X_map, ← cast_mul, XB_eq]
theorem G_B : G * br = gr := by
  unfold br gr
  rw [G_cast, Matrix.smul_mul, ← cast_mul, G2B_eq]

-- These are constant basis products, not hypotheses about the desired encoded arrays.
noncomputable def yf (t : ℝ) :=
  kap t • ((1/2 : ℝ) • YG2B.map (Int.cast : ℤ → ℝ)) -
    (6*beta t^2) • YLB.map (Int.cast : ℤ → ℝ)
noncomputable def xyf (t : ℝ) :=
  kap t • ((1/2 : ℝ) • XYG2B.map (Int.cast : ℤ → ℝ)) -
    (6*beta t^2) • XYLB.map (Int.cast : ℤ → ℝ)
noncomputable def yfp (t : ℝ) :=
  kapp t • ((1/2 : ℝ) • YG2B.map (Int.cast : ℤ → ℝ)) +
    (24*t*beta t) • YLB.map (Int.cast : ℤ → ℝ)
noncomputable def xyfp (t : ℝ) :=
  kapp t • ((1/2 : ℝ) • XYG2B.map (Int.cast : ℤ → ℝ)) +
    (24*t*beta t) • XYLB.map (Int.cast : ℤ → ℝ)
noncomputable def tb (t : ℝ) :=
  beta t^2 • VxyB.map (Int.cast : ℤ → ℝ) +
    (rho t^2+12*t^2) • VTB.map (Int.cast : ℤ → ℝ)
noncomputable def xtb (t : ℝ) :=
  beta t^2 • XVxyB.map (Int.cast : ℤ → ℝ) +
    (rho t^2+12*t^2) • XVTB.map (Int.cast : ℤ → ℝ)
noncomputable def tpb (t : ℝ) :=
  (-4*t*beta t) • VxyB.map (Int.cast : ℤ → ℝ) +
    (4*t*rho t+24*t) • VTB.map (Int.cast : ℤ → ℝ)
noncomputable def xtpb (t : ℝ) :=
  (-4*t*beta t) • XVxyB.map (Int.cast : ℤ → ℝ) +
    (4*t*rho t+24*t) • XVTB.map (Int.cast : ℤ → ℝ)
noncomputable def pf (t : ℝ) := (2*t) • yf t - beta t • xyf t
noncomputable def jt (t : ℝ) := (2*t) • tb t - beta t • xtb t
noncomputable def rb (t : ℝ) :=
  (2*t) • pf t + (3*beta t) • jt t - (t*beta t*kap t) • br
noncomputable def rpb (t : ℝ) :=
  2 • pf t + (2*t) •
    ((2 • yf t + (2*t) • xyf t) + ((2*t) • yfp t - beta t • xyfp t)) -
  (6*t) • jt t + (3*beta t) •
    ((2 • tb t + (2*t) • xtb t) + ((2*t) • tpb t - beta t • xtpb t)) -
  (beta t*kap t - 2*t^2*kap t + t*beta t*kapp t) • br

theorem numerator_B (t : ℝ) : numerator t * br = rb t := by
  unfold numerator Pf Ff Jf Tf br rb pf jt yf xyf tb xtb
  rw [← X_map, ← Y_map, ← L_map, ← Vxy_map, ← VT_map, G_cast]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc, Matrix.one_mul]
  simp only [← cast_mul, G2B_eq, LB_eq, VxyB_eq, VTB_eq, YG2B_eq,
    YLB_eq, XYG2B_eq, XYLB_eq, XVxyB_eq, XVTB_eq]
  ext i j
  simp only [br, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul, two_smul, Pi.add_apply]
  ring

theorem numeratorp_B (t : ℝ) : numeratorp t * br = rpb t := by
  unfold numeratorp Pf Ppf Ff Fpf Jf Jpf Tf Tpf br rpb pf jt yf xyf yfp xyfp tb xtb tpb xtpb
  rw [← X_map, ← Y_map, ← L_map, ← Vxy_map, ← VT_map, G_cast]
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc, Matrix.one_mul]
  simp only [← cast_mul, G2B_eq, LB_eq, VxyB_eq, VTB_eq, YG2B_eq,
    YLB_eq, XYG2B_eq, XYLB_eq, XVxyB_eq, XVTB_eq]
  ext i j
  simp only [br, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
    smul_eq_mul, two_smul, Pi.add_apply]
  ring

noncomputable def gram (t : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  (2:ℝ) • ((rb t).transpose * rb t) -
    beta t • (den t • (-xr.transpose * rpb t) - denp t • (-xr.transpose * rb t)) -
    ((1/100:ℝ)*(2*t^2*beta t^2*kap t^2+2*beta t^2*kap t^2*rho t^2)) •
      (br.transpose*br) -
    ((8/100:ℝ)*t^2*kap t^2*rho t^2) • (gr.transpose*gr)

theorem pullback (A : Mat24) :
    (CPhysZeroFixedCorrection169Application.basis.transpose * A *
      CPhysZeroFixedCorrection169Application.basis).submatrix ix ix =
    br.transpose * A * br := by
  unfold br
  rw [B_map]
  rfl

theorem sandwich_square (A : Mat24) :
    br.transpose * (A.transpose*A) * br = (A*br).transpose*(A*br) := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]

theorem sandwich_X (A : Mat24) :
    br.transpose * (X*A) * br = -xr.transpose*(A*br) := by
  have he : br.transpose*X = -xr.transpose := by
    rw [← X_B, Matrix.transpose_mul, X_skew, Matrix.mul_neg, neg_neg]
  simpa only [Matrix.mul_assoc] using congrArg (fun M => M*(A*br)) he

theorem clearU_gram (t : ℝ) :
    (CPhysZeroFixedCorrection169Application.basis.transpose *
      CPhysZeroEncodedBlock3Matching180.clearU t *
      CPhysZeroFixedCorrection169Application.basis).submatrix ix ix = gram t := by
  rw [pullback]
  unfold CPhysZeroEncodedBlock3Matching180.clearU gram
  dsimp only
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]
  simp only [sandwich_square, sandwich_X, numerator_B, numeratorp_B, G_B]
  rfl
end CPhysZeroEncodedBlock3Products180
