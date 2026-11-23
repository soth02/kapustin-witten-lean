import Definitions608R277
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ContDiff Pointwise
namespace Input2InteriorNormalizedKernels062
open KWSeamm280

theorem normalized_interior_kernels
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2}) :
    ∃ r : ℝ, 0 < r ∧
      IsCompact (K + Metric.closedBall (0 : X3) r) ∧
      K + Metric.closedBall (0 : X3) r ⊆ {x : X3 | 0 < x 2} ∧
      Tendsto (fun n : ℕ => r / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) ∧
      ∃ rho : ℕ → X3 → ℝ, ∀ n : ℕ,
        ContDiff ℝ ∞ (rho n) ∧ HasCompactSupport (rho n) ∧
        Integrable (rho n) (volume : Measure X3) ∧
        (∀ x : X3, 0 ≤ rho n x) ∧
        (∫ x, rho n x ∂(volume : Measure X3)) = 1 ∧
        tsupport (rho n) = Metric.closedBall (0 : X3) (r / ((n : ℝ) + 1)) ∧
        K + tsupport (rho n) ⊆ K + Metric.closedBall (0 : X3) r := by
  -- Height is continuous; compactness gives a uniform positive lower bound h on K
  -- (IsCompact.exists_forall_le' also covers K = ∅).
  have hcont : Continuous (fun x : X3 => x 2) := continuous_apply 2
  obtain ⟨h, hh0, hh⟩ := hK.exists_forall_le' hcont.continuousOn (fun b hb => hKpos hb)
  have hr : 0 < h / 2 := half_pos hh0
  -- The fixed enlargement K + closedBall 0 (h/2) stays in positive height.
  have hpos : K + Metric.closedBall (0 : X3) (h / 2) ⊆ {x : X3 | 0 < x 2} := by
    rintro _ ⟨x, hx, z, hz, rfl⟩
    have hz' : ‖z‖ ≤ h / 2 := mem_closedBall_zero_iff.mp hz
    have h2 : ‖z 2‖ ≤ h / 2 := (norm_le_pi_norm z 2).trans hz'
    rw [Real.norm_eq_abs] at h2
    have hx2 : h ≤ x 2 := hh x hx
    have hz2 : -(h / 2) ≤ z 2 := (neg_abs_le (z 2)).trans' (neg_le_neg h2)
    show 0 < (x + z) 2
    rw [Pi.add_apply]
    linarith
  have hscale : ∀ n : ℕ, 0 < h / 2 / ((n : ℝ) + 1) := fun n => by positivity
  have hle : ∀ n : ℕ, h / 2 / ((n : ℝ) + 1) ≤ h / 2 := fun n => by
    apply div_le_self hr.le
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  refine ⟨h / 2, hr, hK.add (isCompact_closedBall 0 (h / 2)), hpos, ?_, ?_⟩
  · -- radius limit: (h/2) * (1/(n+1)) → (h/2) * 0 = 0
    have hlim := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (h / 2)
    rw [mul_zero] at hlim
    refine hlim.congr (fun n => ?_)
    rw [mul_one_div]
  · -- mass-one normalized Mathlib bumps with outer radius h/2/(n+1), on actual volume
    let f : ℕ → ContDiffBump (0 : X3) := fun n =>
      ⟨h / 2 / ((n : ℝ) + 1) / 2, h / 2 / ((n : ℝ) + 1),
        half_pos (hscale n), half_lt_self (hscale n)⟩
    refine ⟨fun n => (f n).normed (volume : Measure X3), fun n =>
      ⟨(f n).contDiff_normed, (f n).hasCompactSupport_normed, (f n).integrable_normed,
        fun x => (f n).nonneg_normed x, (f n).integral_normed, (f n).tsupport_normed_eq, ?_⟩⟩
    rw [(f n).tsupport_normed_eq]
    exact Set.add_subset_add subset_rfl (Metric.closedBall_subset_closedBall (hle n))

end Input2InteriorNormalizedKernels062
