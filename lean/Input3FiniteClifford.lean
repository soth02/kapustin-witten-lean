import Input3SeparatedKernel

open GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3Clifford

abbrev QMat := Matrix (Fin 24) (Fin 24) ℚ

/-- Row column and sign of the original signed permutation matrices, verified below. -/
noncomputable def col : Fin 3 → Fin 24 → Fin 24 :=
  ![![9, 10, 11, 18, 19, 20, 15, 16, 17, 0, 1, 2, 21, 22, 23, 6, 7, 8, 3, 4, 5, 12, 13, 14], ![18, 19, 20, 9, 10, 11, 12, 13, 14, 3, 4, 5, 6, 7, 8, 21, 22, 23, 0, 1, 2, 15, 16, 17], ![15, 16, 17, 12, 13, 14, 9, 10, 11, 6, 7, 8, 3, 4, 5, 0, 1, 2, 21, 22, 23, 18, 19, 20]]

noncomputable def sign : Fin 3 → Fin 24 → ℚ :=
  ![![-1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1], ![-1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1], ![1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1, 1, 1]]


noncomputable def mcol : Fin 24 → Fin 24 := ![6, 7, 8, 12, 13, 14, 15, 16, 17, 21, 22, 23, 9, 10, 11, 3, 4, 5, 0, 1, 2, 18, 19, 20]
noncomputable def msign : Fin 24 → ℚ := ![-1, -1, -1, -1, -1, -1, -1, -1, -1, 1, 1, 1, -1, -1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1]

noncomputable def signedJ (j : Fin 3) : QMat := fun r c => if c = col j r then sign j r else 0

set_option maxRecDepth 100000 in
theorem m3row : ∀ i j, (KWXprimeU0.M 3).transpose i j = if j=mcol i then msign i else 0 := by
  decide +kernel

theorem m3mul (X : QMat) (i l : Fin 24) :
    ((KWXprimeU0.M 3).transpose * X) i l = msign i * X (mcol i) l := by
  simp only [Matrix.mul_apply, m3row, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

set_option maxRecDepth 100000 in
theorem signedJ_eq : ∀ j : Fin 3, (KWXprimeU0.M 3).transpose * KWXprimeU0.M j.castSucc = signedJ j := by
  intro j; ext i l; rw [m3mul]; revert j i l; decide +kernel

theorem Jmul (j : Fin 3) (X : QMat) (i l : Fin 24) :
    (signedJ j * X) i l = sign j i * X (col j i) l := by
  simp [Matrix.mul_apply, signedJ, ite_mul]

set_option maxRecDepth 100000 in
theorem Jskew : ∀ j i l, signedJ j i l = -signedJ j l i := by decide +kernel

theorem mulJ (j : Fin 3) (X : QMat) (i l : Fin 24) :
    (X * signedJ j) i l = -(X i (col j l) * sign j l) := by
  rw [Matrix.mul_apply]
  conv_lhs => arg 2; intro u; rw [Jskew j u l]
  simp [signedJ, mul_ite]

set_option maxRecDepth 100000 in
theorem square_Q : ∀ j, signedJ j * signedJ j = -1 := by
  intro j; ext i l; rw [Jmul]; revert j i l; decide +kernel

set_option maxRecDepth 100000 in
theorem cross_Q : ∀ i j, i ≠ j → signedJ i * signedJ j = -(signedJ j * signedJ i) := by
  intro i j h; ext k l; rw [Matrix.neg_apply, Jmul, Jmul]; revert i j k l; decide +kernel

set_option maxRecDepth 100000 in
theorem anticomm_Q : ∀ j, signedJ j * KWXprimeU0.Alit = -(KWXprimeU0.Alit * signedJ j) := by
  intro j; ext i l; rw [Matrix.neg_apply, Jmul, mulJ]; revert j i l; decide +kernel

end Input3Clifford
