import CPhysZeroActualLowerCrosszero177
import CPhysZeroPhysicalScaledCongruence176
import CPhysZeroFixedCorrection169Application
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroScaledFullSeparation185
open CPhysZeroFixedCorrection169Application
open CPhysZeroActualLowerCrosszero177

theorem eval_block (t : ℝ) : Block (evalMatrix t) := by
  intro i j hij
  simp only [evalMatrix, polynomialMatrix, if_neg hij, Polynomial.eval_zero]

theorem cross_fixedQ (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1) : Cross (fixedQ h) := by
  unfold Cross transform
  rw [(fixed_family h hh0 hh1).2.1]
  exact block_smul _ (eval_block _)

theorem scaled_top_block (a q c : ℝ) :
    Block (c • ((a • basis).transpose * (q • (1 : Mat24)) * (a • basis))) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Matrix.mul_one, Matrix.one_mul]
  rw [gram]
  exact block_smul _ (block_diagonal _)

theorem scaled_mixed_block (a h c : ℝ) (Q D : Mat24)
    (hQ : Cross Q) (hD : Block D) :
    Block (c • (-((a • basis).transpose * Q * (h • (basis * D))))) := by
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
    ← smul_neg, smul_smul]
  have he : basis.transpose * Q * (basis * D) = transform Q * D := by
    simp only [transform, Matrix.mul_assoc]
  rw [he]
  simpa only [neg_one_smul] using
    block_smul (c * (h * a)) (block_smul (-1 : ℝ) (block_mul hQ hD))

theorem block_transposed {A : Mat24} (hA : Block A) : Block A.transpose := by
  intro i j hij
  exact hA j i (Ne.symm hij)

theorem scaled_reversed_mixed_block (a h c : ℝ) (Q D : Mat24)
    (hsym : Q.transpose = Q) (hQ : Cross Q) (hD : Block D) :
    Block (c • (-((h • (basis * D)).transpose * Q * (a • basis)))) := by
  have he : c • (-((h • (basis * D)).transpose * Q * (a • basis))) =
      (c • (-((a • basis).transpose * Q * (h • (basis * D))))).transpose := by
    simp only [Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose, hsym, Matrix.mul_assoc]
  rw [he]
  exact block_transposed (scaled_mixed_block a h c Q D hQ hD)

theorem scaled_lower_block (h c : ℝ) (A D : Mat24)
    (hA : Cross A) (hD : Block D) (hDt : D.transpose = D) :
    Block (c • ((h • (basis * D)).transpose * A * (h • (basis * D)))) := by
  simp only [Matrix.transpose_smul, Matrix.transpose_mul, hDt,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have he : D * basis.transpose * A * (basis * D) = D * transform A * D := by
    simp only [transform, Matrix.mul_assoc]
  rw [he]
  exact block_smul _ (block_mul (block_mul hD hA) hD)

theorem literal_zero_scaled_full_separation
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (i j : Fin (24 + 24)) :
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
  let tag : Fin (24 + 24) → Fin 8 :=
    Fin.addCases CPhysZeroFixedCorrection169Application.blockIndex
      CPhysZeroFixedCorrection169Application.blockIndex;
  tag i ≠ tag j → (c • (S.transpose * E * S)) i j = 0 := by
  intro ρ k h O D Rh Kp V U Qp E S c tag hij
  have hh := CPhysHalfAngleChart144.half_angle_chart t ht0 ht1
  have hD : Block D := block_diagonal _
  have hDt : D.transpose = D := by
    ext a b
    simp only [D, Matrix.transpose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hQ : Cross (fixedQ h) := cross_fixedQ h hh.1 hh.2.1
  have hsym : (fixedQ h).transpose = fixedQ h := (fixed_family h hh.1 hh.2.1).1
  have hU : Cross (U - Qp) := by
    intro a b hab
    exact literal_zero_actual_lower_crosszero t ht0 ht1 a b hab
  have hA := scaled_top_block (1-t)⁻¹ ((99/100:ℝ)*p h) c
  have hB := scaled_mixed_block (1-t)⁻¹ h c (fixedQ h) D hQ hD
  have hL := scaled_reversed_mixed_block (1-t)⁻¹ h c (fixedQ h) D hsym hQ hD
  have hC := scaled_lower_block h c (U-Qp) D hU hD hDt
  have he := CPhysZeroPhysicalScaledCongruence176.diagonal_congruence c
    (((99/100:ℝ)*p h) • (1:Mat24)) (fixedQ h) (U-Qp)
    ((1-t)⁻¹ • O) (h • (O*D))
  change (c • ((CPhysZeroPhysicalScaledCongruence176.block ((1-t)⁻¹ • O) 0 0
    (h • (O*D))).transpose * E *
    CPhysZeroPhysicalScaledCongruence176.block ((1-t)⁻¹ • O) 0 0 (h • (O*D)))) i j = 0
  rw [he]
  revert hij
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
    simp only [tag, CPhysZeroPhysicalScaledCongruence176.block,
      Fin.addCases_left, Fin.addCases_right] <;> intro hab
  · exact hA a b hab
  · exact hB a b hab
  · exact hL a b hab
  · exact hC a b hab
end CPhysZeroScaledFullSeparation185
