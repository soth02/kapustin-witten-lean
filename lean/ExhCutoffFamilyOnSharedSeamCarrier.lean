import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Seamm272  -- joint copy (ops 2026-10-06): the accepted original KWSeamm280.X3, identical text (Seamm272.lean:24)

set_option autoImplicit false
open scoped ContDiff Topology
open Filter


namespace KWCutoff366
open KWSeamm280

noncomputable def bump : ContDiffBump (0 : X3) :=
  ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def radius (n : ℕ) : ℝ := (n : ℝ) + 1
noncomputable def scale (n : ℕ) : X3 →L[ℝ] X3 :=
  (radius n)⁻¹ • ContinuousLinearMap.id ℝ X3
noncomputable def chi (n : ℕ) (x : X3) : ℝ := bump (scale n x)

theorem bump_smooth : ContDiff ℝ ∞ (bump : X3 → ℝ) := bump.contDiff

theorem radius_pos (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

theorem scale_apply (n : ℕ) (x : X3) : scale n x = (radius n)⁻¹ • x := by
  simp [scale]

theorem norm_scale (n : ℕ) (x : X3) : ‖scale n x‖ = ‖x‖ / radius n := by
  rw [scale_apply, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (radius_pos n)]
  exact (div_eq_inv_mul _ _).symm

theorem chi_smooth (n : ℕ) : ContDiff ℝ ∞ (chi n) :=
  bump_smooth.comp (scale n).contDiff

theorem chi_range (n : ℕ) (x : X3) : 0 ≤ chi n x ∧ chi n x ≤ 1 :=
  ⟨bump.nonneg, bump.le_one⟩

theorem chi_one (n : ℕ) (x : X3) (hx : ‖x‖ ≤ radius n) : chi n x = 1 := by
  apply bump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, norm_scale]
  change ‖x‖ / radius n ≤ 1
  exact (div_le_one (radius_pos n)).2 hx

theorem chi_zero (n : ℕ) (x : X3) (hx : 2 * radius n ≤ ‖x‖) : chi n x = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, norm_scale]
  change 2 ≤ ‖x‖ / radius n
  exact (le_div_iff₀ (radius_pos n)).2 hx

theorem chi_at_origin (n : ℕ) : chi n 0 = 1 :=
  chi_one n 0 (by simpa using (radius_pos n).le)

theorem chi_derivative (n : ℕ) (x v : X3) :
    fderiv ℝ (chi n) x v = (radius n)⁻¹ * fderiv ℝ (bump : X3 → ℝ) (scale n x) v := by
  have h := ((bump_smooth.differentiable (by simp) (scale n x)).hasFDerivAt.comp x
    (scale n).hasFDerivAt).fderiv
  have hv := congrArg (fun L : X3 →L[ℝ] ℝ => L v) h
  simpa [chi, scale, ContinuousLinearMap.comp_apply] using hv

theorem derivative_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n x (j : Fin 3),
    |fderiv ℝ (chi n) x (Pi.single j 1)| ≤ C / radius n := by
  obtain ⟨C, hC⟩ := (bump.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (bump_smooth.continuous_fderiv (by simp))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hC0, ?_⟩
  intro n x j
  rw [chi_derivative, abs_mul, abs_inv, abs_of_pos (radius_pos n)]
  have hb : |fderiv ℝ (bump : X3 → ℝ) (scale n x) (Pi.single j 1)| ≤ C := by
    calc
      _ = ‖fderiv ℝ (bump : X3 → ℝ) (scale n x) (Pi.single j 1)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (bump : X3 → ℝ) (scale n x)‖ * ‖(Pi.single j (1 : ℝ) : X3)‖ :=
        (fderiv ℝ (bump : X3 → ℝ) (scale n x)).le_opNorm (Pi.single j (1 : ℝ))
      _ ≤ C := by simpa [Pi.norm_single] using hC (scale n x)
  calc
    _ ≤ (radius n)⁻¹ * C := mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (radius_pos n).le)
    _ = C / radius n := (div_eq_inv_mul _ _).symm

theorem chi_tendsto (x : X3) : Tendsto (fun n => chi n x) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  apply chi_one
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold radius
  linarith

theorem cutoff_family : ∃ χ : ℕ → KWSeamm280.X3 → ℝ,
    (∀ n, ContDiff ℝ ∞ (χ n)) ∧
    (∀ n x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
    (∃ C : ℝ, ∀ n x (j : Fin 3),
      |fderiv ℝ (χ n) x (Pi.single j 1)| ≤ C / ((n : ℝ) + 1)) ∧
    (∀ x, Filter.Tendsto (fun n => χ n x) Filter.atTop (𝓝 1)) ∧
    (∀ (n : ℕ) x, 2 * ((n : ℝ) + 1) < ‖x‖ → χ n x = 0) := by
  obtain ⟨C, _, hC⟩ := derivative_bound
  exact ⟨chi, chi_smooth, chi_range, ⟨C, hC⟩, chi_tendsto,
    fun n x hx => chi_zero n x hx.le⟩

end KWCutoff366
