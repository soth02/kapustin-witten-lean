import CPhysFrameTranspose132

set_option autoImplicit false
namespace CPhysFrameSquareIsometry132

/-- Orthogonality preserves the real coordinate sum of squares. -/
theorem real_square_mulVec (B : KWCPhys363.Mat24)
    (hB : B.transpose * B = 1) (x : KWCPhys363.R24) :
    (∑ i : Fin 24, (B.mulVec x i) ^ 2) = ∑ i : Fin 24, (x i) ^ 2 := by
  have hd : dotProduct (B.mulVec x) (B.mulVec x) = dotProduct x x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hB, Matrix.vecMul_one]
  simpa only [dotProduct, pow_two] using hd

/-- This is the literal Hermitian coordinate square, not the Pi norm. -/
theorem square_re_im (u : KWCPhys363.C24) :
    KWCPhys363.square u =
      (∑ i : Fin 24, (u i).re ^ 2) + ∑ i : Fin 24, (u i).im ^ 2 := by
  simp only [KWCPhys363.square]
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [pow_two, Finset.sum_add_distrib]

/-- A real orthogonal matrix acts on both real and imaginary coordinates. -/
theorem square_mv_of_orthogonal (B : KWCPhys363.Mat24)
    (hB : B.transpose * B = 1) (u : KWCPhys363.C24) :
    KWCPhys363.square (KWCPhys363.mv B u) = KWCPhys363.square u := by
  have hr : (fun i => (KWCPhys363.mv B u i).re) = B.mulVec (fun i => (u i).re) := by
    funext i
    simp only [KWCPhys363.mv, Matrix.mulVec, dotProduct,
      Complex.re_sum, Complex.re_ofReal_mul]
  have hi : (fun i => (KWCPhys363.mv B u i).im) = B.mulVec (fun i => (u i).im) := by
    funext i
    simp only [KWCPhys363.mv, Matrix.mulVec, dotProduct,
      Complex.im_sum, Complex.im_ofReal_mul]
  rw [square_re_im, square_re_im]
  change (∑ i : Fin 24, ((fun i => (KWCPhys363.mv B u i).re) i) ^ 2) +
      (∑ i : Fin 24, ((fun i => (KWCPhys363.mv B u i).im) i) ^ 2) = _
  rw [hr, hi, real_square_mulVec B hB, real_square_mulVec B hB]

theorem square_mv_U (φ : ℝ) (u : KWCPhys363.C24) :
    KWCPhys363.square (KWCPhys363.mv (KWCPhys363.U φ) u) = KWCPhys363.square u := by
  exact square_mv_of_orthogonal (KWCPhys363.U φ)
    (CPhysFrameTranspose132.U_orthogonal φ).1 u

theorem square_mv_Uinv (φ : ℝ) (u : KWCPhys363.C24) :
    KWCPhys363.square (KWCPhys363.mv (KWCPhys363.Uinv φ) u) = KWCPhys363.square u := by
  rw [CPhysFrameTranspose132.Uinv_eq_transpose]
  apply square_mv_of_orthogonal
  simpa only [Matrix.transpose_transpose] using
    (CPhysFrameTranspose132.U_orthogonal φ).2
end CPhysFrameSquareIsometry132
