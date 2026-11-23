import CPhysLiteralCurrentDerivative140
import CPhysOutputTnPrincipalSplit115

set_option autoImplicit false
open scoped BigOperators Matrix
namespace CPhysLiteralOutputSquare140
open KWCPhys363

/-- The literal real matrix action is complex `mulVec` by the entrywise lift. -/
theorem mv_eq_mulVec (A : Mat24) (v : C24) :
    mv A v = CPhysOutputHermitianSymmetries134.lift A *ᵥ v := by
  funext i
  simp only [mv, Matrix.mulVec, dotProduct, CPhysOutputHermitianSymmetries134.lift,
    Matrix.map_apply, Complex.ofRealHom_eq_coe]

theorem square_eq (v : C24) : square v = (star v ⬝ᵥ v).re := by
  simp only [square, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem square_add (u w : C24) :
    square (u + w) = square u + square w + 2 * (star u ⬝ᵥ w).re := by
  simp only [square, Pi.add_apply, Complex.sq_norm, Complex.normSq_add, dotProduct,
    Pi.star_apply, Complex.re_sum, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem square_smul_real (r : ℝ) (v : C24) :
    square ((r : ℂ) • v) = r ^ 2 * square v := by
  simp only [square, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_mul,
    Complex.normSq_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by ring)

theorem square_mulVec (A : Matrix (Fin 24) (Fin 24) ℂ) (v : C24) :
    square (A *ᵥ v) = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [square_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

theorem quad_eq (A : Matrix (Fin 24) (Fin 24) ℂ) (u v : C24) :
    (∑ i : Fin 24, ∑ j : Fin 24, star (u i) * A i j * v j) = star u ⬝ᵥ (A *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

theorem lift_X_conjTranspose :
    (CPhysOutputHermitianSymmetries134.lift X)ᴴ = -CPhysOutputHermitianSymmetries134.lift X := by
  rw [CPhysOutputHermitianSymmetries134.lift_conjTranspose, CPhysOutputFrameCommutators134.X_skew,
    CPhysOutputHermitianSymmetries134.lift_neg]

theorem lift_X_unitary :
    (CPhysOutputHermitianSymmetries134.lift X)ᴴ * CPhysOutputHermitianSymmetries134.lift X = 1 := by
  rw [lift_X_conjTranspose, neg_mul, ← CPhysOutputHermitianSymmetries134.lift_mul,
    CPhysOutputFrameCommutators134.X_square, CPhysOutputHermitianSymmetries134.lift_neg, neg_neg]
  exact map_one Complex.ofRealHom.mapMatrix

/-- The literal output minus the half-identity term, split by the accepted TNE principal split. -/
theorem output_split (n : ℤ) (g : P) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    Tn n g h - (1 / 2 : ℂ) • extend g h =
      ((-(s h) : ℝ) : ℂ) • mv X (heightDeriv g h) +
        (mv ((M h).transpose * C h * (G + a h • L) + (M h).transpose * V0 h -
            (1 / 2 : ℝ) • (1 : Mat24)) (extend g h) +
          (Complex.I * (n : ℂ)) • mv ((M h).transpose * C h) (extend g h)) := by
  rw [CPhysOutputTnPrincipalSplit115.Tn_principal_split n g h hh0 hh1]
  have hang : angular n g h = (Complex.I * (n : ℂ)) • extend g h + mv G (extend g h) := rfl
  rw [hang]
  simp only [CPhysFrameMatrixActionLinearity108.mv_add_vec,
    CPhysFrameMatrixActionLinearity108.mv_smul_vec, CPhysFrameMatrixActionLinearity108.mv_add_mat,
    CPhysFrameMatrixActionLinearity108.mv_sub_mat, CPhysFrameMatrixActionLinearity108.mv_smul_mat,
    CPhysFrameMatrixActionAlgebra107.mv_mul, CPhysFrameMatrixActionAlgebra107.mv_one]
  push_cast
  module

theorem literal_output_square
    (n : ℤ) (g : P) (hg : Dn n g)
    (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u)
    let J : ℝ → ℝ := fun u =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g u i) * K u i j * extend g u j).re
    let Kp : Matrix (Fin 24) (Fin 24) ℂ :=
      fun i j => deriv (fun u : ℝ => K u i j) h
    square (Tn n g h - (1 / 2 : ℂ) • extend g h) =
      p h * square (heightDeriv g h) +
        (∑ i : Fin 24, ∑ j : Fin 24,
          star (extend g h i) *
            ((Z h).conjTranspose * Z h - Kp) i j * extend g h j).re +
        deriv J h := by
  intro B R Z Xc K J Kp
  have hp : 0 ≤ p h := by unfold p; nlinarith
  have hs : s h ^ 2 = p h := Real.sq_sqrt hp
  have hJ : deriv J h =
      2 * (∑ i : Fin 24, ∑ j : Fin 24,
        star (heightDeriv g h i) * K h i j * extend g h j).re +
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * Kp i j * extend g h j).re :=
    (CPhysLiteralCurrentDerivative140.literal_current_hasDerivAt n g hg h hh0 hh1).deriv
  have hXcH : Xcᴴ = -Xc := lift_X_conjTranspose
  have hXcHX : Xcᴴ * Xc = 1 := lift_X_unitary
  have hZe : Z h *ᵥ extend g h = mv (R h) (extend g h) +
      (Complex.I * (n : ℂ)) • mv (B h) (extend g h) := by
    have hZ : Z h = CPhysOutputHermitianSymmetries134.lift (R h) +
        (Complex.I * (n : ℂ)) • CPhysOutputHermitianSymmetries134.lift (B h) := by
      ext i j
      rfl
    rw [hZ, Matrix.add_mulVec, Matrix.smul_mulVec_assoc, mv_eq_mulVec, mv_eq_mulVec]
  have hXd : Xc *ᵥ heightDeriv g h = mv X (heightDeriv g h) := (mv_eq_mulVec X _).symm
  have hout : Tn n g h - (1 / 2 : ℂ) • extend g h =
      ((-(s h) : ℝ) : ℂ) • (Xc *ᵥ heightDeriv g h) + Z h *ᵥ extend g h := by
    rw [hZe, hXd]
    exact output_split n g h hh0 hh1
  have hstar : star (((-(s h) : ℝ) : ℂ)) = ((-(s h) : ℝ) : ℂ) := Complex.conj_ofReal _
  have hcross : star (((-(s h) : ℝ) : ℂ) • (Xc *ᵥ heightDeriv g h)) ⬝ᵥ (Z h *ᵥ extend g h) =
      star (heightDeriv g h) ⬝ᵥ (K h *ᵥ extend g h) := by
    rw [← Matrix.smul_mulVec_assoc, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, Matrix.conjTranspose_smul, hstar, hXcH]
    have hK : (((-(s h) : ℝ) : ℂ) • -Xc) * Z h = K h := by
      show _ = ((s h : ℝ) : ℂ) • (Xc * Z h)
      rw [Matrix.smul_mul, neg_mul, smul_neg, Complex.ofReal_neg, neg_smul, neg_neg]
    rw [hK]
  have h1 : square (((-(s h) : ℝ) : ℂ) • (Xc *ᵥ heightDeriv g h)) =
      p h * square (heightDeriv g h) := by
    rw [square_smul_real, square_mulVec, hXcHX, Matrix.one_mulVec, ← square_eq, neg_sq, hs]
  have h2 : square (Z h *ᵥ extend g h) =
      (star (extend g h) ⬝ᵥ (((Z h)ᴴ * Z h) *ᵥ extend g h)).re := square_mulVec _ _
  rw [quad_eq (K h), quad_eq Kp] at hJ
  rw [hout, square_add, h1, h2, hcross, quad_eq, Matrix.sub_mulVec, dotProduct_sub,
    Complex.sub_re, hJ]
  ring
end CPhysLiteralOutputSquare140
