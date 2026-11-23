import CPhysZeroFixedCorrection169Application
import CPhysOutputHermitianSymmetries134
import CPhysHalfAngleChart144
import CPhysZeroCoupledBlockExpansion578
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroPhysicalScaledCongruence176

noncomputable def block (A B C D : Mat24) : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
  fun i j => Fin.addCases
    (fun ri : Fin 24 => Fin.addCases (fun cj : Fin 24 => A ri cj)
      (fun cj : Fin 24 => B ri cj) j)
    (fun ri : Fin 24 => Fin.addCases (fun cj : Fin 24 => C ri cj)
      (fun cj : Fin 24 => D ri cj) j) i

theorem block_mul (A B C D E F G H : Mat24) :
    block A B C D * block E F G H =
      block (A * E + B * G) (A * F + B * H)
        (C * E + D * G) (C * F + D * H) := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_add, block,
      Fin.addCases_left, Fin.addCases_right, Matrix.add_apply]

theorem block_transpose (A B C D : Mat24) :
    (block A B C D).transpose = block A.transpose C.transpose B.transpose D.transpose := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Matrix.transpose_apply, block, Fin.addCases_left, Fin.addCases_right]

theorem block_smul (c : ℝ) (A B C D : Mat24) :
    c • block A B C D = block (c • A) (c • B) (c • C) (c • D) := by
  ext i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    simp only [Matrix.smul_apply, block, Fin.addCases_left, Fin.addCases_right]

theorem coupled_as_block (A Q U : Mat24) :
    CPhysZeroCoupledBlockExpansion578.coupled A Q U = block A (-Q) (-Q) U := rfl

theorem diagonal_congruence (c : ℝ) (A Q U P T : Mat24) :
    c • ((block P 0 0 T).transpose *
      CPhysZeroCoupledBlockExpansion578.coupled A Q U * block P 0 0 T) =
      block (c • (P.transpose * A * P)) (c • (-(P.transpose * Q * T)))
        (c • (-(T.transpose * Q * P))) (c • (T.transpose * U * T)) := by
  rw [block_transpose, coupled_as_block, block_mul, block_mul, block_smul]
  simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
    zero_add, Matrix.mul_neg, Matrix.neg_mul, neg_zero, add_zero, zero_add]

theorem chart_identity (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    CPhysZeroFixedCorrection169Application.heightChart (2 * t / (1 + t^2)) = t := by
  have hs := (CPhysHalfAngleChart144.half_angle_chart t ht0 ht1).2.2.2.1
  have hr : 1 + t^2 ≠ 0 := by positivity
  have hd : 1 + (1 - t^2) / (1 + t^2) ≠ 0 := by
    have hb : 0 < 1 - t^2 := by nlinarith
    positivity
  unfold CPhysZeroFixedCorrection169Application.heightChart
  rw [hs]
  field_simp
  <;> ring

theorem basis_gram :
    CPhysZeroFixedCorrection169Application.basis.transpose *
      CPhysZeroFixedCorrection169Application.basis =
        Matrix.diagonal CPhysZeroCertificateBasis163.gammaR :=
  CPhysZeroCertificateBasis163.literal_basis_gram.1

theorem gamma_nonzero (i : Fin 24) : CPhysZeroCertificateBasis163.gammaR i ≠ 0 := by
  rw [CPhysZeroCertificateBasis163.gammaR_cast]
  change (CPhysZeroCertificateBasis163.gammaZ i : ℝ) ≠ 0
  exact_mod_cast CPhysZeroCertificateBasis163.gammaZ_ne i

theorem fixed_derivative_gram (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    let h : ℝ := 2 * t / (1 + t^2)
    let O : Mat24 := CPhysZeroFixedCorrection169Application.basis
    let Qp : Mat24 := fun i j => deriv (fun u : ℝ =>
      CPhysZeroFixedCorrection169Application.fixedQ u i j) h
    O.transpose * Qp * O =
      ((1+t^2)^2 / (2*(1-t^2)*t^2)) •
        (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
          CPhysZeroFixedCorrection169Application.evalMatrix t) := by
  intro h O Qp
  have hc := CPhysHalfAngleChart144.half_angle_chart t ht0 ht1
  have hf := CPhysZeroFixedCorrection169Application.fixed_family _ hc.1 hc.2.1
  have hd : Qp = CPhysZeroFixedCorrection169Application.fixedQprime h := by
    ext i j
    exact (hf.2.2 i j).deriv
  rw [hd]
  unfold CPhysZeroFixedCorrection169Application.fixedQprime
  rw [show CPhysZeroFixedCorrection169Application.heightChart h = t from chart_identity t ht0 ht1]
  exact CPhysZeroFixedCorrection169.gram_reconstruction _ _ _ _ basis_gram rfl gamma_nonzero

theorem literal_zero_scaled_coupled_matrix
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
  let Γ : Mat24 := Matrix.diagonal CPhysZeroCertificateBasis163.gammaR;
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
    block48 ((1 - t)⁻¹ • O) (0 : Mat24) (0 : Mat24) (h • (O * D));
  let c : ℝ := 2 * ρ ^ 2 * (1 + t) ^ 2 * k ^ 2;
  let Ahat : Mat24 := (2 * (99 / 100 : ℝ) * (1 + t) ^ 4 * k ^ 2) • Γ;
  let Bhat : Mat24 := (-4 * ρ * (1 + t) ^ 2 * k ^ 2 / (1 - t)) •
    (CPhysZeroFixedCorrection169Application.evalMatrix t * D);
  let Chat : Mat24 := ((1 - t) ^ 2)⁻¹ •
    (D * (O.transpose * ((8 * t ^ 2 * β ^ 2 * k ^ 2) • U) * O -
      (4 * β * k ^ 2 * ρ ^ 2) •
        (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
          CPhysZeroFixedCorrection169Application.evalMatrix t)) * D);
  c • (S.transpose * E * S) = block48 Ahat Bhat Bhat.transpose Chat := by
  intro ρ β k h O D block48 Γ Rh Kp V U Qp E S c Ahat Bhat Chat
  have hc := CPhysHalfAngleChart144.half_angle_chart t ht0 ht1
  have hh0 : 0 < h := hc.1
  have hh1 : h < 1 := hc.2.1
  have hp : p h = β^2 / ρ^2 := hc.2.2.1
  have htheta : CPhysZeroFixedCorrection169Application.heightChart h = t :=
    chart_identity t ht0 ht1
  have hf := CPhysZeroFixedCorrection169Application.fixed_family h hh0 hh1
  have hQ : (CPhysZeroFixedCorrection169Application.fixedQ h).transpose =
      CPhysZeroFixedCorrection169Application.fixedQ h := hf.1
  have hgQ : O.transpose * CPhysZeroFixedCorrection169Application.fixedQ h * O =
      t⁻¹ • CPhysZeroFixedCorrection169Application.evalMatrix t := by
    simpa only [htheta] using hf.2.1
  have hgQp : O.transpose * Qp * O =
      (ρ^2/(2*β*t^2)) • (t • CPhysZeroFixedCorrection169Application.primeMatrix t -
        CPhysZeroFixedCorrection169Application.evalMatrix t) :=
    fixed_derivative_gram t ht0 ht1
  have hg : O.transpose * O = Γ := basis_gram
  have hD : D.transpose = D := by
    ext i j
    simp only [D, Matrix.transpose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hr : ρ ≠ 0 := by dsimp [ρ]; positivity
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have ht : t ≠ 0 := ne_of_gt ht0
  have hb : β ≠ 0 := by dsimp [β]; nlinarith
  have hcoefA : c * ((1-t)⁻¹ * ((99/100:ℝ)*p h) * (1-t)⁻¹) =
      2*(99/100:ℝ)*(1+t)^4*k^2 := by
    rw [hp]
    dsimp [c, β, ρ]
    field_simp
    <;> ring
  have hcoefB : c * (-(h * (1-t)⁻¹)) * t⁻¹ =
      -4*ρ*(1+t)^2*k^2/(1-t) := by
    dsimp [c, h]
    field_simp
    <;> ring
  have hcoefU : c * (h*h) = ((1-t)^2)⁻¹ * (8*t^2*β^2*k^2) := by
    dsimp [c, h, β, ρ]
    field_simp
    <;> ring
  have hcoefQ : c * (h*h) * (ρ^2/(2*β*t^2)) =
      ((1-t)^2)⁻¹ * (4*β*k^2*ρ^2) := by
    dsimp [c, h, β, ρ]
    field_simp
    <;> ring
  have hA : c • (((1-t)⁻¹ • O).transpose *
      (((99/100:ℝ)*p h) • (1:Mat24)) * ((1-t)⁻¹ • O)) = Ahat := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_one, Matrix.one_mul]
    rw [hg]
    have he : c * ((1-t)⁻¹ * (((99/100:ℝ)*p h) * (1-t)⁻¹)) =
        2*(99/100:ℝ)*(1+t)^4*k^2 := by
      simpa only [mul_assoc] using hcoefA
    rw [he]
  have hB : c • (-(((1-t)⁻¹ • O).transpose *
      CPhysZeroFixedCorrection169Application.fixedQ h * (h • (O*D)))) = Bhat := by
    simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc, ← smul_neg, smul_smul]
    rw [← Matrix.mul_assoc (CPhysZeroFixedCorrection169Application.fixedQ h) O D,
      ← Matrix.mul_assoc O.transpose (CPhysZeroFixedCorrection169Application.fixedQ h * O) D,
      ← Matrix.mul_assoc O.transpose (CPhysZeroFixedCorrection169Application.fixedQ h) O, hgQ]
    simp only [Matrix.smul_mul, ← smul_neg, smul_smul]
    change (c * (h * (1-t)⁻¹) * t⁻¹) •
      (-(CPhysZeroFixedCorrection169Application.evalMatrix t * D)) = _
    rw [smul_neg, ← neg_smul]
    have he : -(c * (h * (1-t)⁻¹) * t⁻¹) =
        -4*ρ*(1+t)^2*k^2/(1-t) := by
      rw [show -(c * (h * (1-t)⁻¹) * t⁻¹) =
        c * (-(h * (1-t)⁻¹)) * t⁻¹ by ring]
      exact hcoefB
    rw [he]
  have hL : c • (-((h • (O*D)).transpose *
      CPhysZeroFixedCorrection169Application.fixedQ h * ((1-t)⁻¹ • O))) =
        Bhat.transpose := by
    rw [← hB]
    simp only [Matrix.transpose_smul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose, hQ, Matrix.mul_assoc]
  have hC : c • ((h • (O*D)).transpose * (U-Qp) * (h • (O*D))) = Chat := by
    simp only [Matrix.transpose_smul, Matrix.transpose_mul, hD, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have he : D * O.transpose * (U-Qp) * (O*D) =
        D * (O.transpose * U * O - O.transpose * Qp * O) * D := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [he, hgQp]
    simp only [Chat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_sub, smul_smul, Matrix.mul_assoc]
    have hcoefQt : c * (h*h) * (ρ^2/(2*β*t^2) * t) =
        ((1-t)^2)⁻¹ * (4*β*k^2*ρ^2 * t) := by
      simpa only [mul_assoc] using congrArg (fun x : ℝ => x*t) hcoefQ
    rw [hcoefQt, hcoefQ, hcoefU]
  change c • ((block ((1-t)⁻¹ • O) 0 0 (h • (O*D))).transpose *
    CPhysZeroCoupledBlockExpansion578.coupled (((99/100:ℝ)*p h) • 1)
      (CPhysZeroFixedCorrection169Application.fixedQ h) (U-Qp) *
      block ((1-t)⁻¹ • O) 0 0 (h • (O*D))) = block Ahat Bhat Bhat.transpose Chat
  rw [diagonal_congruence, hA, hB, hL, hC]

end CPhysZeroPhysicalScaledCongruence176
