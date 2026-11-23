import Defs
import Sparse
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace IR307
open CPhysUnit557ModeBlockCompression275
open CPhysLow074Mode2Rows02_03Clearing240.R02
noncomputable def rf : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i
noncomputable def base (z : ℝ) : Matrix (Fin 48) (Fin 48) ℝ :=
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let d : ℝ := 1 + z ^ 2;
    let b : ℝ := 1 - z ^ 2;
    let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
    let e : ℝ := 4 * z - d;
    let Pclear : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      (9 * d ^ 20) • rho (CPhysOutputHermitianSymmetries134.lift (ZPN209.litN (2 * z) b)) +
      (4 * α * z ^ 2 * k ^ 2 * d ^ 18) •
        (CPhysUnitLambda145.ModeM * CPhysUnitLambda145.ModeM + (2 : ℝ) • Λ + 1) +
      ((α / 4 - δ) * k ^ 2 * d ^ 20) • 1 +
      (48 * z ^ 2 * k * d ^ 20) •
        rho (Complex.I • ((1 - Complex.I • Gc) * CPhysOutputHermitianSymmetries134.lift L)) -
      (144 * z ^ 2 * b ^ 2 * d ^ 20) •
        rho (CPhysOutputHermitianSymmetries134.lift L * CPhysOutputHermitianSymmetries134.lift L); Pclear
theorem pc_eq (z : ℝ) : pc z =
    (let d : ℝ := 1 + z ^ 2; let b : ℝ := 1 - z ^ 2; let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
      base z + (4 * z ^ 2 * k ^ 2 * d ^ 9 * (2 * d ^ 2 - 16 * z ^ 2)) • aa z +
      (8 * z ^ 3 * b ^ 2 * k ^ 2 * d ^ 8) • bb z -
      (16 * z ^ 4 * k ^ 2 * d ^ 9) • (lm * aa z + aa z * lm) -
      (16 * z ^ 4 * b ^ 2 * k ^ 2 / (556 / 557 : ℝ)) • (aa z * aa z)) := by rfl
theorem lift_im (A : Mat24) (i j : Fin 24) : ((CPhysOutputHermitianSymmetries134.lift A) i j).im = 0 := by rfl
theorem lift_product_im (A B : Mat24) (i j : Fin 24) : ((CPhysOutputHermitianSymmetries134.lift A * CPhysOutputHermitianSymmetries134.lift B) i j).im = 0 := by
  simp [CPhysOutputHermitianSymmetries134.lift, Matrix.mul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.mul_im]
theorem mixed_linear (j : Fin 24) : (Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 2 j).im = L 2 j := by
  simp [CPhysOutputHermitianSymmetries134.lift, Matrix.mul_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.mul_im, Complex.mul_re, Matrix.one_apply, apply_ite, ite_mul, mul_ite, Finset.sum_add_distrib, mul_add, add_mul]
theorem mc_real (j : Fin 24) : (((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 2 j).re = L 2 j := by
  simpa using mixed_linear j
theorem base_ir (z : ℝ) (j : Fin 24) : base z (Fin.natAdd 24 (2 : Fin 24)) (Fin.castAdd 24 j) =
    (let d : ℝ := 1 + z ^ 2; let k : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4;
      (-16 * (556 / 557 : ℝ) * z ^ 2 * k ^ 2 * d ^ 18 + 48 * z ^ 2 * k * d ^ 20) * (if j = 1 then 1 else 0)) := by
  have hij : Fin.natAdd 24 (2 : Fin 24) ≠ Fin.castAdd 24 j := by
    intro h
    have hh := congrArg Fin.val h
    change 26 = j.val at hh
    omega
  simp only [base, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Fin.addCases_left, Fin.addCases_right, mode_square_ir, lambda_ir, gr2, g3r2]
  change _ + _ + _ + (48 * z ^ 2 * (3 + 10 * z ^ 2 + 3 * z ^ 4) * (1 + z ^ 2) ^ 20) * (Complex.I * ((1 - Complex.I • CPhysOutputHermitianSymmetries134.lift G) * CPhysOutputHermitianSymmetries134.lift L) 2 j).im - _ = _
  simp [lift_im, lift_product_im, mixed_linear, mc_real, Matrix.one_apply, L_row_R, hij]
  <;> split_ifs <;> simp_all <;> ring
end IR307
