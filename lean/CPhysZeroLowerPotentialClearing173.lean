import CPhysZeroCurrentDerivativeClearing168
import CPhysZeroRationalCoefficientBridge163
import CPhysHalfAngleChart144
set_option autoImplicit false
open KWCPhys363
open scoped Matrix
namespace CPhysZeroLowerPotentialClearing173
theorem literal_zero_lower_potential_half_angle
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
  let r : ℝ := 1 + t ^ 2
  let b : ℝ := 1 - t ^ 2
  let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3
  let h : ℝ := 2 * t / r
  let Rt : Mat24 := CPhysZeroCurrentDerivativeClearing168.numerator t
  let Wt : Mat24 := X * Rt
  let Wtp : Mat24 := X * CPhysZeroCurrentDerivativeClearing168.numeratorp t
  let d : ℝ := 2 * t * r * k
  let dp : ℝ := (2 + 6 * t ^ 2) * k + 2 * t * r * (12 * t ^ 3 + 20 * t)
  let Rh : Mat24 := CPhysOutputHermitianSymmetries134.R h
  let Kp : Mat24 := fun i j =>
    deriv (fun u : ℝ =>
      (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h
  let V : Mat24 := (1 / 4 : ℝ) • (1 : Mat24) +
    (p h)⁻¹ • (G.transpose * G) + ((h ^ 2)⁻¹ : ℝ) • (1 : Mat24)
  let U : Mat24 := Rh.transpose * Rh - Kp - (1 / 100 : ℝ) • V
  (8 * t ^ 2 * b ^ 2 * k ^ 2) • U =
    (2 : ℝ) • (Rt.transpose * Rt) - b • (d • Wtp - dp • Wt) -
      ((1 / 100 : ℝ) * (2 * t ^ 2 * b ^ 2 * k ^ 2 +
        2 * b ^ 2 * k ^ 2 * r ^ 2)) • (1 : Mat24) -
      ((8 / 100 : ℝ) * t ^ 2 * k ^ 2 * r ^ 2) • (G.transpose * G) := by
  intro r b k h Rt Wt Wtp d dp Rh Kp V U
  have hc := CPhysHalfAngleChart144.half_angle_chart t ht0 ht1
  dsimp only at hc
  have hp : p h = b ^ 2 / r ^ 2 := hc.2.2.1
  have ht : t ≠ 0 := ht0.ne'
  have hr : r ≠ 0 := by show 1 + t ^ 2 ≠ 0; positivity
  have hb : b ≠ 0 := by
    show 1 - t ^ 2 ≠ 0
    have : 0 < 1 - t ^ 2 := by nlinarith
    exact this.ne'
  have hR : (2 * t * b * k) • Rh = Rt :=
    (CPhysZeroRationalCoefficientBridge163.literal_R_K_half_angle t ht0 ht1).1
  have hgram : (8 * t ^ 2 * b ^ 2 * k ^ 2) • (Rh.transpose * Rh) =
      (2 : ℝ) • (Rt.transpose * Rt) := by
    rw [← hR, Matrix.transpose_smul, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_smul]
    congr 1
    ring
  have hd : (8 * t ^ 2 * b * k ^ 2) • Kp = d • Wtp - dp • Wt :=
    CPhysZeroCurrentDerivativeClearing168.literal_K_derivative_half_angle t ht0 ht1
  have hder : (8 * t ^ 2 * b ^ 2 * k ^ 2) • Kp =
      b • (d • Wtp - dp • Wt) := by
    rw [← hd, smul_smul]
    congr 1
    ring
  have hv : (8 * t ^ 2 * b ^ 2 * k ^ 2) • ((1 / 100 : ℝ) • V) =
      ((1 / 100 : ℝ) * (2 * t ^ 2 * b ^ 2 * k ^ 2 +
        2 * b ^ 2 * k ^ 2 * r ^ 2)) • (1 : Mat24) +
      ((8 / 100 : ℝ) * t ^ 2 * k ^ 2 * r ^ 2) • (G.transpose * G) := by
    dsimp only [V]
    rw [hp]
    simp only [smul_add, smul_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [h]
    field_simp [ht, hr, hb]
    <;> ring
  dsimp only [U]
  rw [smul_sub, smul_sub, hgram, hder, hv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply]
  ring
end CPhysZeroLowerPotentialClearing173
