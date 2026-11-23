import Input3ZeroScalarMass

open GmOffDiagSym159 Input3SeparatedKernel MeasureTheory Set MWLitSpectralMassBounds155
open scoped Interval
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalMass

def density (y s : ℝ) : M24 := s⁻¹ • coeff 0 y s 0

private theorem scalar (r : ℝ) (A : M24) : (r : ℂ) • A = r • A :=
  (RCLike.real_smul_eq_coe_smul (K := ℂ) r A).symm

theorem plus {y s : ℝ} (h : s ≤ y) :
    density y s = low y s 1 • Ec (-1) + low y s 2 • Ec (-2) := by
  simp only [density,coeff,if_pos h,mult,if_true,kPlus_zero,scalar,smul_add,smul_smul,low,pow_one]

theorem minus {y s : ℝ} (h : y < s) :
    density y s = -(high y s 1 • Ec 1 + high y s 2 • Ec 2) := by
  simp only [density,coeff,if_neg (not_le.mpr h),mult,if_true,kMinus_zero,scalar,smul_neg,smul_add,smul_smul,high,pow_one]

private theorem smul_integrable {a b : ℝ} {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b) (A : M24) :
    IntervalIntegrable (fun s => f s • A) volume a b := ⟨hf.1.smul_const A,hf.2.smul_const A⟩

/-- Integrating the actual value Fourier mode against ds/s, including both source ends,
recovers the Written 920 four-projector mass at the evaluation height. -/
theorem value_mass {y : ℝ} (hy : 0 < y) (hy4 : y < 4) :
    IntervalIntegrable (density y) volume 0 4 ∧
    (∫ s in (0:ℝ)..4, density y s) = massRow Ec 0 y := by
  obtain ⟨l₁,l₂,el₁,el₂⟩ := lower hy
  obtain ⟨h₁,h₂,eh₁,eh₂⟩ := upper hy hy4
  have el : density y =ᵐ[volume.restrict (Ι 0 y)] (fun s => low y s 1 • Ec (-1) + low y s 2 • Ec (-2)) := by
    rw [uIoc_of_le hy.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using plus hs.2
  have eh : density y =ᵐ[volume.restrict (Ι y 4)] (fun s => -(high y s 1 • Ec 1 + high y s 2 • Ec 2)) := by
    rw [uIoc_of_le hy4.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using minus hs.1
  have il₁ := smul_integrable l₁ (Ec (-1)); have il₂ := smul_integrable l₂ (Ec (-2))
  have ih₁ := smul_integrable h₁ (Ec 1); have ih₂ := smul_integrable h₂ (Ec 2)
  have L : IntervalIntegrable (density y) volume 0 y := (il₁.add il₂).congr el.symm
  have H : IntervalIntegrable (density y) volume y 4 := (ih₁.add ih₂).neg.congr eh.symm
  refine ⟨L.trans H,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals L H,intervalIntegral.integral_congr_ae_restrict el,
     intervalIntegral.integral_congr_ae_restrict eh,intervalIntegral.integral_neg,
     intervalIntegral.integral_add il₁ il₂,intervalIntegral.integral_add ih₁ ih₂]
  simp only [intervalIntegral.integral_smul_const,el₁,el₂,eh₁,eh₂,massRow_zero,comb]
  module

end Input3PhysicalMass
