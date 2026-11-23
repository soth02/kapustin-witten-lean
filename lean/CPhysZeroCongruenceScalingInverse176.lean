import CPhysZeroFixedCorrection169Application
import CPhysZeroCoupledBlockExpansion578
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroCongruenceScalingInverse176

noncomputable def diag48 (A B : Mat24) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  fun i j => Fin.addCases
    (fun ri : Fin 24 => Fin.addCases (fun cj : Fin 24 => A ri cj)
      (fun _ : Fin 24 => 0) j)
    (fun ri : Fin 24 => Fin.addCases (fun _ : Fin 24 => 0)
      (fun cj : Fin 24 => B ri cj) j) i

theorem diag48_mul (A B C D : Mat24) :
    diag48 A B * diag48 C D = diag48 (A * C) (B * D) := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [diag48, Matrix.mul_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add]

theorem diag48_one : diag48 (1 : Mat24) (1 : Mat24) = 1 := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [diag48, Fin.addCases_left, Fin.addCases_right, Matrix.one_apply]
  all_goals simp [Fin.ext_iff, Fin.coe_castAdd, Fin.coe_natAdd] <;> split_ifs <;> (first | rfl | omega)

theorem basis_inverse_right :
    CPhysZeroFixedCorrection169Application.basis *
      (CPhysZeroFixedCorrection169Application.gramInv *
        CPhysZeroFixedCorrection169Application.basis.transpose) = 1 := by
  rw [← Matrix.mul_assoc]
  exact CPhysZeroCertificateBasis163.literal_basis_gram.2.1

theorem basis_inverse_left :
    (CPhysZeroFixedCorrection169Application.gramInv *
        CPhysZeroFixedCorrection169Application.basis.transpose) *
      CPhysZeroFixedCorrection169Application.basis = 1 := by
  exact Matrix.mul_eq_one_comm.mp basis_inverse_right

theorem reciprocal_diagonal (d : Fin 24 → ℝ) (hd : ∀ i, d i ≠ 0) :
    Matrix.diagonal d * Matrix.diagonal (fun i => (d i)⁻¹) = (1 : Mat24) ∧
    Matrix.diagonal (fun i => (d i)⁻¹) * Matrix.diagonal d = (1 : Mat24) := by
  constructor <;> rw [Matrix.diagonal_mul_diagonal]
  · rw [show (fun i => d i * (d i)⁻¹) = fun _ => (1 : ℝ) from
      funext fun i => mul_inv_cancel₀ (hd i), Matrix.diagonal_one]
  · rw [show (fun i => (d i)⁻¹ * d i) = fun _ => (1 : ℝ) from
      funext fun i => inv_mul_cancel₀ (hd i), Matrix.diagonal_one]

theorem literal_zero_congruence_scaling_inverse
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
  let ρ : ℝ := 1 + t ^ 2;
  let β : ℝ := 1 - t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / ρ;
  let O : Mat24 := CPhysZeroFixedCorrection169Application.basis;
  let D : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t);
  let block48 : Mat24 → Mat24 → Mat24 → Mat24 →
      Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    fun A B C D i j => Fin.addCases
      (fun ri : Fin 24 => Fin.addCases
        (fun cj : Fin 24 => A ri cj) (fun cj : Fin 24 => B ri cj) j)
      (fun ri : Fin 24 => Fin.addCases
        (fun cj : Fin 24 => C ri cj) (fun cj : Fin 24 => D ri cj) j) i;
  let Dinv : Mat24 := Matrix.diagonal (fun i : Fin 24 =>
    (if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
      (1 : ℝ) else 1 - t)⁻¹);
  let Oinv : Mat24 := CPhysZeroFixedCorrection169Application.gramInv * O.transpose;
  let S : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    block48 ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D));
  let Sinv : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    block48 ((1 - t) • Oinv) (0 : Mat24) (0 : Mat24) (h⁻¹ • (Dinv * Oinv));
  let c : ℝ := 2 * ρ ^ 2 * (1 + t) ^ 2 * k ^ 2;
  S * Sinv = (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) ∧
    Sinv * S = (1 : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ) ∧ 0 < c := by
  intro ρ β k h O D block48 Dinv Oinv S Sinv c
  have ha : 1 - t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hk : 0 < k := by dsimp [k]; positivity
  have hh : 0 < h := div_pos (mul_pos (by norm_num) ht0) hρ
  have hd : ∀ i : Fin 24,
      (if CPhysZeroFixedCorrection169Application.localIndex i = 0 then
        (1 : ℝ) else 1 - t) ≠ 0 := by
    intro i; split_ifs <;> first | exact one_ne_zero | exact ha
  have hDD : D * Dinv = 1 := (reciprocal_diagonal _ hd).1
  have hID : Dinv * D = 1 := (reciprocal_diagonal _ hd).2
  have hOO : O * Oinv = 1 := basis_inverse_right
  have hIO : Oinv * O = 1 := basis_inverse_left
  have hlower : (O * D) * (Dinv * Oinv) = 1 := by
    calc
      (O * D) * (Dinv * Oinv) = O * (D * Dinv) * Oinv := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hDD, Matrix.mul_one, hOO]
  have hreverse : (Dinv * Oinv) * (O * D) = 1 := by
    calc
      (Dinv * Oinv) * (O * D) = Dinv * (Oinv * O) * D := by
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hIO, Matrix.mul_one, hID]
  have htop : ((1 - t)⁻¹ • O) * ((1 - t) • Oinv) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul, hOO]
  have htoprev : ((1 - t) • Oinv) * ((1 - t)⁻¹ • O) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha, one_smul, hIO]
  have hbot : (h • (O * D)) * (h⁻¹ • (Dinv * Oinv)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ (ne_of_gt hh), one_smul, hlower]
  have hbotrev : (h⁻¹ • (Dinv * Oinv)) * (h • (O * D)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ (ne_of_gt hh), one_smul, hreverse]
  change diag48 ((1-t)⁻¹ • O) (h • (O * D)) *
      diag48 ((1-t) • Oinv) (h⁻¹ • (Dinv * Oinv)) = 1 ∧
    diag48 ((1-t) • Oinv) (h⁻¹ • (Dinv * Oinv)) *
      diag48 ((1-t)⁻¹ • O) (h • (O * D)) = 1 ∧ 0 < c
  rw [diag48_mul, diag48_mul, htop, hbot, htoprev, hbotrev, diag48_one]
  refine ⟨rfl, rfl, ?_⟩
  dsimp [c]
  positivity

end CPhysZeroCongruenceScalingInverse176
