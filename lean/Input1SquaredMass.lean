import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace Input1SquaredMass
variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}

theorem squared (f : α → F) : eLpNorm f 2 μ ^ (2:ℕ) = ∫⁻ x, ‖f x‖ₑ^2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num [ENNReal.rpow_two]

theorem mass_lt_top_iff (f : α → F) : (∫⁻ x, ‖f x‖ₑ^2 ∂μ) < ⊤ ↔ eLpNorm f 2 μ < ⊤ := by
  rw [← squared]
  constructor
  · intro h
    exact lt_top_iff_ne_top.mpr (fun e => by simp [e] at h)
  · intro h
    rw [pow_two]
    exact ENNReal.mul_lt_top h h

theorem memLp_iff (f : α → F) : MemLp f 2 μ ↔
    AEStronglyMeasurable f μ ∧ (∫⁻ x, ‖f x‖ₑ^2 ∂μ) < ⊤ := by
  rw [mass_lt_top_iff]
  rfl

theorem tendsto_iff {ι : Type*} {l : Filter ι} (f : ι → α → F) :
    Tendsto (fun i => eLpNorm (f i) 2 μ) l (𝓝 0) ↔
    Tendsto (fun i => ∫⁻ x, ‖f i x‖ₑ^2 ∂μ) l (𝓝 0) := by
  simp_rw [← squared]
  constructor
  · intro h
    have hh : Tendsto (fun i => eLpNorm (f i) 2 μ ^ (2:ℝ)) l (𝓝 ((0:ℝ≥0∞)^(2:ℝ))) :=
      ((ENNReal.continuous_rpow_const).tendsto 0).comp h
    simpa only [ENNReal.rpow_two, zero_pow (by decide : 2 ≠ 0)] using hh
  · intro h
    have hh : Tendsto (fun i => (eLpNorm (f i) 2 μ ^ (2:ℕ)) ^ ((2:ℕ):ℝ)⁻¹) l
        (𝓝 ((0:ℝ≥0∞) ^ ((2:ℕ):ℝ)⁻¹)) := ((ENNReal.continuous_rpow_const).tendsto 0).comp h
    simpa only [Function.comp_def, ENNReal.pow_rpow_inv_natCast two_ne_zero,
      ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < ((2:ℕ):ℝ)⁻¹)] using hh

end Input1SquaredMass
