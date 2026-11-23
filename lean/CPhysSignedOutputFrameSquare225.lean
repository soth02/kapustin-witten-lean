import CPhysFrameSquareIsometry132
import CPhysOutputFrameCommutators134
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysSignedOutputFrameSquare225

theorem s_square (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    s h ^ 2 = 1 - h ^ 2 := by
  apply Real.sq_sqrt
  unfold p
  nlinarith

theorem M_mul_transpose (h : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    M h * (M h).transpose = 1 := by
  have hs := s_square h hh0 hh1
  unfold M
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, CPhysOutputFrameCommutators134.X_skew]
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, mul_neg,
    CPhysOutputFrameCommutators134.X_square]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination hs * (1 : Mat24) i j

theorem pack_unpack (w : KWA3OutputL2.OutputValue) :
    KWA3OutputL2.pack (KWA3OutputL2.unpack w) = w := by
  ext i
  rfl

theorem signed_pack_square (w : KWA3OutputL2.OutputValue) :
    square (fun k => ((Jsign (slot k) * KWA3OutputL2.unpack w
      (Jrow (slot k)) (fibre k) : ℝ) : ℂ)) = ‖w‖ ^ 2 := by
  rw [CPhysFrameSquareIsometry132.square_re_im]
  rw [← pack_unpack w, KWA3OutputL2.pack_norm_sq]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, add_zero]
  simp [KWAlignedAugmentedSource.density, Fin.sum_univ_succ,
    slot, fibre, Jrow, Jsign, KWA3OutputL2.unpack, KWA3OutputL2.pack]
  ring

theorem signed_output_frame_square
    (h phi : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (w : KWA3OutputL2.OutputValue) :
    let H : C24 := fun k =>
      ((Jsign (slot k) * KWA3OutputL2.unpack w
        (Jrow (slot k)) (fibre k) : ℝ) : ℂ);
    square (mv (M h).transpose (mv (Uinv phi) H)) = ‖w‖ ^ 2 := by
  dsimp only
  have hm : (M h).transpose.transpose * (M h).transpose = 1 := by
    simpa only [Matrix.transpose_transpose] using (M_mul_transpose h hh0.le hh1.le)
  rw [CPhysFrameSquareIsometry132.square_mv_of_orthogonal
    (M h).transpose hm]
  rw [CPhysFrameSquareIsometry132.square_mv_Uinv]
  exact signed_pack_square w

end CPhysSignedOutputFrameSquare225
