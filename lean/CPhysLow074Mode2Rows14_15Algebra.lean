import CPhysLow074Mode2Rows14_15Core
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysLow074Mode2Rows14_15Clearing240
noncomputable def d (z : ℝ) := 1 + z ^ 2
noncomputable def b (z : ℝ) := 1 - z ^ 2
noncomputable def k (z : ℝ) := 3 + 10 * z ^ 2 + 3 * z ^ 4
noncomputable def scale (z : ℝ) := 16 * z ^ 2 * b z ^ 2 * k z ^ 2
theorem chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    p (2 * z / d z) = b z ^ 2 / d z ^ 2 ∧
    s (2 * z / d z) = b z / d z ∧
    q (2 * z / d z) = k z / (3 * d z ^ 2) := by
  have hd : 0 < d z := by unfold d; positivity
  have hb : 0 < b z := by unfold b; nlinarith
  have hp : p (2 * z / d z) = b z ^ 2 / d z ^ 2 := by
    unfold p b d
    field_simp
    <;> ring
  refine ⟨hp, ?_, ?_⟩
  · unfold s
    rw [hp, ← div_pow, Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hb hd)]
  · unfold q k d
    field_simp
    <;> ring
noncomputable def PA (z : ℝ) (i j : Fin 24) : ℝ :=
  (8 * scale z + b z ^ 2 * k z ^ 2 * d z ^ 2) * (1 : Mat24) i j -
  scale z * (G * G) i j + 96 * z ^ 2 * b z ^ 2 * k z * d z ^ 2 * (G * L + L * G) i j -
  576 * z ^ 2 * b z ^ 4 * d z ^ 2 * (L * L) i j +
  36 * b z ^ 2 * d z ^ 2 *
    (b z ^ 4 * C4 i j + 4 * z ^ 2 * b z ^ 2 * C2 i j +
      8 * z ^ 3 * b z * C1 i j + 16 * z ^ 4 * C0 i j)
noncomputable def PB (z : ℝ) (i j : Fin 24) : ℝ :=
  -6 * scale z * G i j + 384 * z ^ 2 * b z ^ 2 * k z * d z ^ 2 * L i j
theorem scale_A (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 24) :
    scale z * Areal (2 * z / d z) i j = PA z i j := by
  have hd : d z ≠ 0 := ne_of_gt (by unfold d; positivity)
  have hb : b z ≠ 0 := ne_of_gt (by unfold b; nlinarith)
  have hk : k z ≠ 0 := ne_of_gt (by unfold k; positivity)
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  simp only [Areal, N_form, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [a, hp, hs, hq, PA, Matrix.add_apply, scale]
  dsimp only [d, b, k] at hd hb hk ⊢
  field_simp [hz0.ne', hd, hb, hk]
  <;> ring
theorem scale_B (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) (i j : Fin 24) :
    scale z * Bimag (2 * z / d z) i j = PB z i j := by
  have hd : d z ≠ 0 := ne_of_gt (by unfold d; positivity)
  have hb : b z ≠ 0 := ne_of_gt (by unfold b; nlinarith)
  have hk : k z ≠ 0 := ne_of_gt (by unfold k; positivity)
  obtain ⟨hp, hs, hq⟩ := chart z hz0 hz1
  simp only [Bimag, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    a, hp, hq, PB, scale]
  dsimp only [d, b, k] at hd hb hk ⊢
  field_simp [hz0.ne', hd, hb, hk]
  <;> ring
theorem chart_member : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
theorem chart_nonmember_zero : ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < 1) := by norm_num
theorem chart_nonmember_one : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1) := by norm_num
end CPhysLow074Mode2Rows14_15Clearing240
