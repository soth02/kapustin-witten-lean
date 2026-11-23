import CPhysZeroCertificateCoordinateBounds169
import CPhysZeroCorrectionWeightedPolynomialBound170
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroFixedCorrectionQuadraticBound174
open KWCPhys363
/-- Real finite sums, rather than a Pi norm. -/
theorem quadratic_eq_dot {n : Type*} [Fintype n] (H : Matrix n n ℝ) (r : n → ℝ) :
    (∑ i, ∑ j, r i * H i j * r j) = dotProduct r (H.mulVec r) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Congruence transport with both diagonal factors, with no symmetry of H. -/
theorem quadratic_transport {n : Type*} [Fintype n] [DecidableEq n]
    (O H : Matrix n n ℝ) (d : n → ℝ) (a : ℝ) (r : n → ℝ) :
    let D := Matrix.diagonal d
    let y := (D * O.transpose).mulVec r
    (∑ i, ∑ j, r i * (O * D * (a • H) * D * O.transpose) i j * r j) =
      a * (∑ i, ∑ j, y i * H i j * y j) := by
  intro D y
  rw [quadratic_eq_dot, quadratic_eq_dot]
  have hd : D.transpose = D := by
    ext i j
    by_cases hij : i = j
    · subst j
      rfl
    · simp [D, Matrix.transpose_apply, Matrix.diagonal_apply, hij, Ne.symm hij]
  have he : O * D * (a • H) * D * O.transpose =
      (O * D) * (a • H) * (O * D).transpose := by
    rw [Matrix.transpose_mul, hd, Matrix.mul_assoc]
  rw [he, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hy : (O * D).transpose.mulVec r = y := by
    rw [Matrix.transpose_mul, hd]
  rw [hy, Matrix.smul_mulVec_assoc]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem kernel_sum_le_total (nu y : R24) :
    (∑ i, if nu i = 0 then (y i)^2 else 0) ≤ ∑ i, (y i)^2 := by
  apply Finset.sum_le_sum
  intro i hi
  split_ifs
  · exact le_rfl
  · exact sq_nonneg _

theorem literal_fixed_Q_quadratic_bound :
    let H1 : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![CPhysZeroCorrectionBlock1PoleDivisibility165.h00, 0, 0, 0],
        ![0, (Polynomial.C (31/256 : ℝ) + Polynomial.X * (Polynomial.C (11/128 : ℝ) + Polynomial.X * (Polynomial.C (-1517/128 : ℝ) + Polynomial.X * (Polynomial.C (559/16 : ℝ) + Polynomial.X * (Polynomial.C (-3987/256 : ℝ) + Polynomial.X * (Polynomial.C (-8047/256 : ℝ) + Polynomial.X * (Polynomial.C (1355/128 : ℝ) + Polynomial.X * (Polynomial.C (1813/64 : ℝ) + Polynomial.X * (Polynomial.C (-1981/128 : ℝ) + Polynomial.X * 0))))))))), 0, 0],
        ![0, 0, 0, 0], ![0, 0, 0, 0]];
    let Hs : Fin 8 → Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![CPhysZeroCorrectionBlock0PoleDivisibility165.H0, H1,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H, H1,
        CPhysZeroCorrectionBlock7PoleDivisibility165.H7];
    let b : Fin 24 → Fin 8 :=
      ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3,
        4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7];
    let l : Fin 24 → Fin 4 :=
      ![0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3,
        0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3];
    let Hp : Matrix (Fin 24) (Fin 24) (Polynomial ℝ) :=
      fun i j => if b i = b j then Hs (b i) (l i) (l j) else 0;
    let O : Mat24 := fun i j => CPhysZeroCertificateBasis163.colsR j i;
    let Γinv : Mat24 := Matrix.diagonal
      (fun i => (CPhysZeroCertificateBasis163.gammaR i)⁻¹);
    let Heval : ℝ → Mat24 := fun t i j => (Hp i j).eval t;
    let Q : ℝ → Mat24 := fun t =>
      O * Γinv * (t⁻¹ • Heval t) * Γinv * O.transpose;
    ∃ C : ℝ, 0 < C ∧
      ∀ t : ℝ, (1 / 2 : ℝ) ≤ t → t < 1 → ∀ r : R24,
        |∑ i : Fin 24, ∑ j : Fin 24, r i * Q t i j * r j| ≤
          C * ((1 - t) ^ 2 * (∑ i : Fin 24, (r i) ^ 2) +
            (∑ i : Fin 24, (G.mulVec r i) ^ 2)) := by
  intro H1 Hs b l Hp O Γinv Heval Q
  obtain ⟨M, hM, hpoly⟩ :=
    CPhysZeroCorrectionWeightedPolynomialBound170.literal_weighted_correction_quadratic_bound
  refine ⟨2 * M, by positivity, ?_⟩
  intro t ht ht1 r
  let y : R24 := (Γinv * O.transpose).mulVec r
  have htpos : 0 < t := by linarith
  have hinv0 : 0 ≤ t⁻¹ := le_of_lt (inv_pos.mpr htpos)
  have hinv2 : t⁻¹ ≤ 2 := by
    have hh := mul_le_mul_of_nonneg_right ht hinv0
    have he : t * t⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt htpos)
    nlinarith
  have htrans : (∑ i, ∑ j, r i * Q t i j * r j) =
      t⁻¹ * (∑ i, ∑ j, y i * (Hp i j).eval t * y j) :=
    quadratic_transport O (Heval t)
      (fun i => (CPhysZeroCertificateBasis163.gammaR i)⁻¹) t⁻¹ r
  have hb := hpoly t (le_of_lt htpos) (le_of_lt ht1) y
  have hc := CPhysZeroCertificateCoordinateBounds169.literal_zero_basis_coordinate_bounds r
  have htotal : (∑ i, (y i)^2) ≤ ∑ i, (r i)^2 := hc.2.2.1
  have hrange : (∑ i, if CPhysZeroCertificateBasis163.nuR i = 0 then 0 else (y i)^2) ≤
      ∑ i, (G.mulVec r i)^2 := hc.2.2.2
  have hkernel := (kernel_sum_le_total CPhysZeroCertificateBasis163.nuR y).trans htotal
  have hweight : 0 ≤ (1 - t)^2 := sq_nonneg _
  have hsum : (1 - t)^2 * (∑ i, if CPhysZeroCertificateBasis163.nuR i = 0 then (y i)^2 else 0) +
      (∑ i, if CPhysZeroCertificateBasis163.nuR i = 0 then 0 else (y i)^2) ≤
      (1 - t)^2 * (∑ i, (r i)^2) + (∑ i, (G.mulVec r i)^2) :=
    add_le_add (mul_le_mul_of_nonneg_left hkernel hweight) hrange
  have hphys0 : 0 ≤ (1 - t)^2 * (∑ i, (r i)^2) + (∑ i, (G.mulVec r i)^2) := by
    positivity
  rw [htrans, abs_mul, abs_of_nonneg hinv0]
  calc t⁻¹ * |∑ i, ∑ j, y i * (Hp i j).eval t * y j|
      ≤ t⁻¹ * (M * ((1 - t)^2 * (∑ i, (r i)^2) + (∑ i, (G.mulVec r i)^2))) := by
        apply mul_le_mul_of_nonneg_left _ hinv0
        exact hb.trans (mul_le_mul_of_nonneg_left hsum (le_of_lt hM))
    _ ≤ 2 * (M * ((1 - t)^2 * (∑ i, (r i)^2) + (∑ i, (G.mulVec r i)^2))) :=
      mul_le_mul_of_nonneg_right hinv2 (mul_nonneg (le_of_lt hM) hphys0)
    _ = (2 * M) * ((1 - t)^2 * (∑ i, (r i)^2) + (∑ i, (G.mulVec r i)^2)) := by ring

end CPhysZeroFixedCorrectionQuadraticBound174
