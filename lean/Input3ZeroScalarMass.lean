import MWLitSpectralMassBounds155
import Input3PhysicalWeakPDE
import Mathlib.Analysis.SpecialFunctions.Integrals

open MeasureTheory Set
open scoped Interval
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalMass

def low (y s : ℝ) (a : ℕ) := s⁻¹ * (s/y)^a
def high (y s : ℝ) (a : ℕ) := s⁻¹ * (y/s)^a

theorem low_one_ae {y : ℝ} (hy : 0 < y) :
    (low y · 1) =ᵐ[volume.restrict (Ι 0 y)] (fun _ => y⁻¹) := by
  rw [uIoc_of_le hy.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  simp [low,div_eq_mul_inv,← mul_assoc,hs.1.ne']

theorem low_two_ae {y : ℝ} (hy : 0 < y) :
    (low y · 2) =ᵐ[volume.restrict (Ι 0 y)] (fun s => s / y^2) := by
  rw [uIoc_of_le hy.le]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  unfold low; field_simp [hy.ne',hs.1.ne']; ring

theorem lower {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable (low y · 1) volume 0 y ∧ IntervalIntegrable (low y · 2) volume 0 y ∧
    (∫ s in (0:ℝ)..y, low y s 1) = 1 ∧ (∫ s in (0:ℝ)..y, low y s 2) = 1/2 := by
  have hc : Continuous (fun s : ℝ => s/y^2) := continuous_id.div_const _
  refine ⟨intervalIntegrable_const.congr (low_one_ae hy).symm,(hc.intervalIntegrable ..).congr (low_two_ae hy).symm,?_,?_⟩
  · rw [intervalIntegral.integral_congr_ae_restrict (low_one_ae hy),intervalIntegral.integral_const]
    simp [smul_eq_mul,hy.ne']
  · rw [intervalIntegral.integral_congr_ae_restrict (low_two_ae hy),intervalIntegral.integral_div,integral_id]
    field_simp [hy.ne']; ring

theorem upper {y : ℝ} (hy : 0 < y) (hy4 : y < 4) :
    IntervalIntegrable (high y · 1) volume y 4 ∧ IntervalIntegrable (high y · 2) volume y 4 ∧
    (∫ s in y..4, high y s 1) = 1-y/4 ∧ (∫ s in y..4, high y s 2) = (1-(y/4)^2)/2 := by
  have hp {s : ℝ} (hs : s ∈ [[y,4]]) : s ≠ 0 := by
    rw [uIcc_of_le hy4.le] at hs; exact (hy.trans_le hs.1).ne'
  have hC (n : ℕ) : ContinuousOn (high y · n) [[y,4]] := continuousOn_id.inv₀ (fun _ h => hp h) |>.mul
    ((continuousOn_const.div continuousOn_id (fun _ h => hp h)).pow n)
  have hi (n : ℕ) : IntervalIntegrable (high y · n) volume y 4 := (hC n).intervalIntegrable
  refine ⟨hi 1,hi 2,?_,?_⟩
  · have hd (s : ℝ) (hs : s ∈ [[y,4]]) : HasDerivAt (fun t : ℝ => -y/t) (high y s 1) s := by
      convert (hasDerivAt_const s (-y)).div (hasDerivAt_id s) (hp hs) using 1; simp [high]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi 1)]
    field_simp [hy.ne']; ring
  · have hd (s : ℝ) (hs : s ∈ [[y,4]]) : HasDerivAt (fun t : ℝ => -(y^2/2)/t^2) (high y s 2) s := by
      convert (hasDerivAt_const s (-(y^2/2))).div ((hasDerivAt_id s).pow 2) (pow_ne_zero _ (hp hs)) using 1; simp [high]; field_simp [hp hs]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi 2)]
    field_simp [hy.ne']; ring

end Input3PhysicalMass
