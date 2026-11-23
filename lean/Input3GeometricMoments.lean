import Input3UniformTestSeries
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3GeometricMoments

/-- Uniform exponential moments, including the radius-zero term. -/
theorem profile (m : ℕ) (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) :
    let f := fun k : ℕ => (1+(k:ℝ))^m * Real.exp (-2*a*(k:ℝ))
    Summable f ∧ ∑' k, f k ≤ (m.factorial:ℝ)*(Real.exp 1)^2*(a⁻¹)^(m+1) := by
  intro f
  let r := Real.exp (-a)
  let D := (m.factorial:ℝ)*(a⁻¹)^m*Real.exp a
  have hr : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hR := hasSum_geometric_of_lt_one hr.le hr1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmajor (k : ℕ) : f k ≤ D*r^k := by
    have h := Real.pow_div_factorial_le_exp (a*(1+(k:ℝ))) (by positivity) m
    rw [div_le_iff₀ (by positivity : (0:ℝ)<m.factorial),mul_pow] at h
    have hp : (1+(k:ℝ))^m ≤ (m.factorial:ℝ)*(a⁻¹)^m*Real.exp (a*(1+(k:ℝ))) := by
      rw [inv_pow]
      apply (mul_le_mul_left (by positivity : 0<a^m)).mp
      calc
        a^m*(1+(k:ℝ))^m ≤ Real.exp (a*(1+(k:ℝ)))*(m.factorial:ℝ) := h
        _ = _ := by field_simp [ha.ne']; ring
    refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans_eq ?_
    dsimp [D,r]
    rw [←Real.exp_nat_mul]
    simp only [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hmaj := hR.summable.mul_left D
  have hs := Summable.of_nonneg_of_le (fun k : ℕ => show 0 ≤ f k by dsimp [f]; positivity)
    hmajor hmaj
  refine ⟨hs,(hs.tsum_le_tsum hmajor hmaj).trans ?_⟩
  rw [tsum_mul_left,hR.tsum_eq]
  have hge : (1-r)⁻¹ ≤ Real.exp a * a⁻¹ := by
    rw [←one_div,←div_eq_mul_inv,div_le_div_iff₀ (by linarith) ha]
    have he : Real.exp a * r = 1 := by dsimp [r]; rw [←Real.exp_add]; simp
    nlinarith only [Real.add_one_le_exp a,he]
  have he : Real.exp a ≤ Real.exp 1 := Real.exp_le_exp.2 ha1
  calc
    _ ≤ D * (Real.exp a * a⁻¹) := mul_le_mul_of_nonneg_left hge hD
    _ = (m.factorial:ℝ)*(Real.exp a)^2*(a⁻¹)^(m+1) := by dsimp [D]; ring
    _ ≤ _ := by gcongr

end Input3GeometricMoments
