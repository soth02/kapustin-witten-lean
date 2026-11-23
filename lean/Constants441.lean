import Bridge416
set_option autoImplicit false
noncomputable section
namespace KWEnergyStepC3P7Grade441

-- Exact arithmetic of written T4: E=eta+2dp/a, r=RQ/(2a), G=yQ*gradE.
-- L bounds the rescaled Laplacian. Neither analytic hypothesis is proved here.
theorem t4_constants (E r G L : ℝ) (hE : 0 ≤ E) (hr : 0 ≤ r)
    (hLap : L ≤ (6 * E + 7 * (5 / 4) * r) / 9)
    (hPoisson : G / 4 ≤ 3 * E + (5 / 2) * L) :
    G ≤ 19 * E + 10 * r := by
  linarith

theorem t4_sharp_arithmetic (E r G L : ℝ)
    (hLap : L ≤ (6 * E + 7 * (5 / 4) * r) / 9)
    (hPoisson : G / 4 ≤ 3 * E + (5 / 2) * L) :
    G ≤ (56 / 3) * E + (175 / 18) * r := by
  linarith

-- Nonzero arithmetic fixture only, not a ScalarData witness.
theorem t4_arithmetic_live :
    (0 : ℝ) < 1 / 4 ∧ (0 : ℝ) < 1 / 8 ∧
    (1 / 4 : ℝ) ≤ (6 * (1 / 4) + 7 * (5 / 4) * (1 / 8)) / 9 ∧
    (5 : ℝ) / 4 ≤ 3 * (1 / 4) + (5 / 2) * (1 / 4) := by
  norm_num

theorem mutant_drop_poisson :
    ¬ (∀ E r G L : ℝ, 0 ≤ E → 0 ≤ r →
      L ≤ (6 * E + 7 * (5 / 4) * r) / 9 → G ≤ 19 * E + 10 * r) := by
  intro h
  have hh := h 1 1 30 0 (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh

theorem mutant_drop_laplacian :
    ¬ (∀ E r G L : ℝ, 0 ≤ E → 0 ≤ r →
      G / 4 ≤ 3 * E + (5 / 2) * L → G ≤ 19 * E + 10 * r) := by
  intro h
  have hh := h 1 1 30 2 (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh

-- Constant tests are at the scalar arithmetic seam, not ScalarData.
theorem mutant_constant_18 :
    ¬ (∀ E r G L : ℝ, 0 ≤ E → 0 ≤ r →
      L ≤ (6 * E + 7 * (5 / 4) * r) / 9 →
      G / 4 ≤ 3 * E + (5 / 2) * L → G ≤ 18 * E + 10 * r) := by
  intro h
  have hh := h 1 0 (56 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh

theorem mutant_constant_9 :
    ¬ (∀ E r G L : ℝ, 0 ≤ E → 0 ≤ r →
      L ≤ (6 * E + 7 * (5 / 4) * r) / 9 →
      G / 4 ≤ 3 * E + (5 / 2) * L → G ≤ 19 * E + 9 * r) := by
  intro h
  have hh := h 0 1 (175 / 18) (35 / 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hh
end KWEnergyStepC3P7Grade441