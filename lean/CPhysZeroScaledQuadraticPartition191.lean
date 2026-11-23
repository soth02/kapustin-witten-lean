import CPhysZeroPartitionFinite191
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroScaledQuadraticPartition191
theorem literal_zero_scaled_quadratic_partition
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (x : Fin (24 + 24) → ℝ) :
  let rho : ℝ := 1 + t ^ 2;
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
  let h : ℝ := 2 * t / rho;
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
  let c : ℝ := 2 * rho ^ 2 * (1 + t) ^ 2 * k ^ 2;
  let Z : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
    c • (S.transpose * E * S);
  let kappa0 : Fin 8 → Fin (24 + 24) := ![0, 1, 2, 3, 24, 25, 26, 27];
  let kappa1 : Fin 4 → Fin (24 + 24) := ![4, 5, 28, 29];
  let kappa2 : Fin 4 → Fin (24 + 24) := ![6, 7, 30, 31];
  let kappa3 : Fin 8 → Fin (24 + 24) := ![8, 9, 10, 11, 32, 33, 34, 35];
  let kappa4 : Fin 4 → Fin (24 + 24) := ![12, 13, 36, 37];
  let kappa5 : Fin 8 → Fin (24 + 24) := ![14, 15, 16, 17, 38, 39, 40, 41];
  let kappa6 : Fin 4 → Fin (24 + 24) := ![18, 19, 42, 43];
  let kappa7 : Fin 8 → Fin (24 + 24) := ![20, 21, 22, 23, 44, 45, 46, 47];
  (∑ i : Fin (24 + 24), ∑ j : Fin (24 + 24),
    (1600 : ℝ) * Z i j * x i * x j) =
    (∑ a : Fin 8, ∑ b : Fin 8,
      (1600 : ℝ) * Z (kappa0 a) (kappa0 b) * x (kappa0 a) * x (kappa0 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4,
      (1600 : ℝ) * Z (kappa1 a) (kappa1 b) * x (kappa1 a) * x (kappa1 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4,
      (1600 : ℝ) * Z (kappa2 a) (kappa2 b) * x (kappa2 a) * x (kappa2 b)) +
    (∑ a : Fin 8, ∑ b : Fin 8,
      (1600 : ℝ) * Z (kappa3 a) (kappa3 b) * x (kappa3 a) * x (kappa3 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4,
      (1600 : ℝ) * Z (kappa4 a) (kappa4 b) * x (kappa4 a) * x (kappa4 b)) +
    (∑ a : Fin 8, ∑ b : Fin 8,
      (1600 : ℝ) * Z (kappa5 a) (kappa5 b) * x (kappa5 a) * x (kappa5 b)) +
    (∑ a : Fin 4, ∑ b : Fin 4,
      (1600 : ℝ) * Z (kappa6 a) (kappa6 b) * x (kappa6 a) * x (kappa6 b)) +
    (∑ a : Fin 8, ∑ b : Fin 8,
      (1600 : ℝ) * Z (kappa7 a) (kappa7 b) * x (kappa7 a) * x (kappa7 b)) := by
  intro rho k h O D Rh Kp V U Qp E S c Z
    kappa0 kappa1 kappa2 kappa3 kappa4 kappa5 kappa6 kappa7
  exact CPhysZeroPartitionFinite191.quadratic_partition Z
    (fun i j hij => CPhysZeroScaledFullSeparation185.literal_zero_scaled_full_separation
      t ht0 ht1 i j hij) x
end CPhysZeroScaledQuadraticPartition191
