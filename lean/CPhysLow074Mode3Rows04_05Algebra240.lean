import CPhysLiteralSignedPotentialQuadratic223
import CPhysMeridianQuarticNormalForm237
import Cert074
import Mathlib.Tactic.FinCases
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007
open scoped Matrix BigOperators
namespace CPhysLow074Mode3Rows04_05Clearing240
noncomputable def d (z : ℝ) : ℝ := 1 + z ^ 2
noncomputable def b (z : ℝ) : ℝ := 1 - z ^ 2
noncomputable def k (z : ℝ) : ℝ := 3 + 10 * z ^ 2 + 3 * z ^ 4
noncomputable def hchart (z : ℝ) : ℝ := 2 * z / d z
noncomputable def scale (z : ℝ) : ℝ := 16 * z ^ 2 * b z ^ 2 * k z ^ 2
theorem d_pos (z : ℝ) : 0 < d z := by unfold d; positivity
theorem k_pos (z : ℝ) : 0 < k z := by unfold k; positivity
theorem b_pos (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) : 0 < b z := by
  unfold b
  nlinarith
theorem p_chart (z : ℝ) : p (hchart z) = (b z / d z) ^ 2 := by
  unfold p hchart b d
  field_simp
  <;> ring
theorem s_chart (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    s (hchart z) = b z / d z := by
  rw [s, p_chart, Real.sqrt_sq (div_nonneg (b_pos z hz0 hz1).le (d_pos z).le)]
theorem q_chart (z : ℝ) : q (hchart z) = k z / (3 * d z ^ 2) := by
  unfold q hchart k d
  field_simp
  <;> ring
theorem chart_member : 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 := by norm_num
theorem chart_zero_nonmember : ¬ (0 < (0 : ℝ) ∧ (0 : ℝ) < 1) := by norm_num
theorem chart_one_nonmember : ¬ (0 < (1 : ℝ) ∧ (1 : ℝ) < 1) := by norm_num

noncomputable def diagPoly (z : ℝ) : ℝ :=
  256 * z ^ 2 * b z ^ 2 * k z ^ 2 + b z ^ 2 * k z ^ 2 * d z ^ 2 -
  192 * z ^ 2 * b z ^ 2 * k z * d z ^ 2 + 576 * z ^ 2 * b z ^ 4 * d z ^ 2 +
  36 * b z ^ 2 * d z ^ 2 * (2 * b z ^ 4 + 32 * b z ^ 2 * z ^ 2 + 256 * z ^ 4)
noncomputable def imagPoly (z : ℝ) : ℝ :=
  128 * z ^ 2 * b z ^ 2 * k z ^ 2 - 576 * z ^ 2 * b z ^ 2 * k z * d z ^ 2
noncomputable def c0Poly (z : ℝ) : ℝ := 6144 * z ^ 4 * b z ^ 2 * d z ^ 2
noncomputable def c1Poly (z : ℝ) : ℝ := 3072 * z ^ 3 * b z ^ 3 * d z ^ 2

theorem scalar_diag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * ((9 + (1 + a (hchart z)) ^ 2) / p (hchart z) +
      1 / (4 * hchart z ^ 2) + 6 - 10 * hchart z ^ 2 / p (hchart z) +
      (2 * s (hchart z) ^ 4 + 8 * s (hchart z) ^ 2 * hchart z ^ 2 +
        16 * hchart z ^ 4) / (hchart z ^ 2 * q (hchart z) ^ 2)) = diagPoly z := by
  have hd := ne_of_gt (d_pos z)
  have hb := ne_of_gt (b_pos z hz0 hz1)
  have hk := ne_of_gt (k_pos z)
  have hz := ne_of_gt hz0
  simp only [a, p_chart, q_chart, s_chart z hz0 hz1]
  unfold hchart scale diagPoly
  field_simp
  <;> simp only [b, d, k]
  <;> ring
theorem scalar_imag (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * (6 * (1 + a (hchart z)) / p (hchart z) + 2 -
      6 * hchart z ^ 2 / p (hchart z)) = imagPoly z := by
  have hd := ne_of_gt (d_pos z)
  have hb := ne_of_gt (b_pos z hz0 hz1)
  have hk := ne_of_gt (k_pos z)
  have hz := ne_of_gt hz0
  simp only [a, p_chart, q_chart]
  unfold hchart scale imagPoly
  field_simp
  <;> simp only [b, d, k]
  <;> ring
theorem scalar_c0 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * ((32 / 3 : ℝ) * hchart z ^ 4 /
      (hchart z ^ 2 * q (hchart z) ^ 2)) = c0Poly z := by
  have hd := ne_of_gt (d_pos z)
  have hk := ne_of_gt (k_pos z)
  have hz := ne_of_gt hz0
  rw [q_chart]
  unfold hchart scale c0Poly
  field_simp
  <;> ring
theorem scalar_c1 (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    scale z * ((32 / 3 : ℝ) * s (hchart z) * hchart z ^ 3 /
      (hchart z ^ 2 * q (hchart z) ^ 2)) = c1Poly z := by
  have hd := ne_of_gt (d_pos z)
  have hk := ne_of_gt (k_pos z)
  have hz := ne_of_gt hz0
  rw [q_chart, s_chart z hz0 hz1]
  unfold hchart scale c1Poly
  field_simp
  <;> ring
end CPhysLow074Mode3Rows04_05Clearing240
