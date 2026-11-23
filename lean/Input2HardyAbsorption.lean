import Input2AngularGraphTests
set_option autoImplicit false
noncomputable section
namespace Input2AngularGraph

theorem absorption_scale (C : ℝ) (hC : 0≤C) :
    ∃ ε : ℝ, 0<ε ∧ 3*C^2*ε^2≤1/2 := by
  let ε := (4*(C+1))⁻¹
  have h4 : 0<4*(C+1) := by positivity
  have hε : 0<ε := inv_pos.mpr h4
  have ha : C*ε≤1/4 := by
    rw [show C*ε=C/(4*(C+1)) from (div_eq_mul_inv ..).symm,div_le_iff₀ h4]
    linarith
  have hb := pow_le_pow_left₀ (mul_nonneg hC hε.le) ha 2
  rw [mul_pow] at hb
  exact ⟨ε,hε,by nlinarith⟩

theorem absorb (C ε P Q U V W : ℝ) (_hC : 0≤C) (hsmall : 3*C^2*ε^2≤1/2)
    (hP : 0≤P) (hQ : 0<Q) (hU : 0≤U) (hV : 0≤V) (hW : 0≤W)
    (h : Q*W^2 ≤ C^2*(3*(P*U^2+Q*V^2+Q*(ε^2*W^2)))) :
    W≤Real.sqrt (6*C^2*(P+Q)/Q)*(V+U) := by
  have hs := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hQ.le (sq_nonneg W))
  have h1 : Q*W^2 ≤ 6*C^2*(P*U^2+Q*V^2) := by linarith only [h,hs]
  have hu : U^2≤(V+U)^2 := pow_le_pow_left₀ hU (by linarith) 2
  have hv : V^2≤(V+U)^2 := pow_le_pow_left₀ hV (by linarith) 2
  have h2 := add_le_add (mul_le_mul_of_nonneg_left hu hP) (mul_le_mul_of_nonneg_left hv hQ.le)
  rw [←add_mul] at h2
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  apply (sq_le_sq₀ hW (by positivity : 0≤Real.sqrt (6*C^2*(P+Q)/Q)*(V+U))).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),div_mul_eq_mul_div,le_div_iff₀ hQ]
  linarith only [h3]

end Input2AngularGraph
