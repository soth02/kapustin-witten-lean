import Input3SeparatedKernel
import GmOffDiagJump166
import GmKernelContinuity251
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open MeasureTheory Set intervalIntegral
open scoped Interval
open GmOffDiagSym159 GmKernelContinuity251
noncomputable section

namespace Input3ModeJump

/-- Split at the source, with the upper-branch convention at equality used by 159. -/
theorem split_at_source {a s b : ℝ} (has : a ≤ s) (hsb : s ≤ b) (f g : ℝ → ℂ)
    (hf : IntervalIntegrable f volume a s) (hg : IntervalIntegrable g volume s b) :
    (∫ y in a..b, if s ≤ y then g y else f y) =
      (∫ y in a..s, f y) + ∫ y in s..b, g y := by
  have hn : ∀ᵐ y : ℝ ∂volume, y ≠ s := by simp [ae_iff]
  have hl : f =ᵐ[volume.restrict (Ι a s)] (fun y => if s ≤ y then g y else f y) := by
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    filter_upwards [hn] with y hy hys
    rw [uIoc_of_le has] at hys
    simp [not_le.mpr (lt_of_le_of_ne hys.2 hy)]
  have hr : g =ᵐ[volume.restrict (Ι s b)] (fun y => if s ≤ y then g y else f y) := by
    apply (ae_restrict_iff' measurableSet_uIoc).mpr
    exact ae_of_all _ fun y hy => by
      rw [uIoc_of_le hsb] at hy
      simp [hy.1.le]
  rw [← integral_add_adjacent_intervals (hf.congr hl) (hg.congr hr),
    ← integral_congr_ae_restrict hl, ← integral_congr_ae_restrict hr]

private theorem slice {K : ℝ × ℝ → M24}
    (hK : ContinuousOn K (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) {s : ℝ} (hs : 0 < s)
    (k l : Fin 24) : ContinuousOn (fun t : ℝ => K (t,s) k l) (Ioi 0) := by
  have h := hK.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun t : ℝ => (t,s)) (Ioi 0) (Ioi 0 ×ˢ Ioi 0) from fun t ht => ⟨ht,hs⟩)
  exact (continuous_apply l).continuousOn.comp ((continuous_apply k).continuousOn.comp h
    (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)

/-- The actual row-four entry divided by field height, before the delta mass is added. -/
def slope (K : (Fin 3 → ℤ) → ℝ → ℝ → M24) (n : Fin 3 → ℤ) (s : ℝ)
    (k l : Fin 24) (y : ℝ) : ℂ :=
  ((y⁻¹ : ℝ) : ℂ) * mult 4 (K n y s) n y k l

private theorem slope_cont (K : (Fin 3 → ℤ) → ℝ → ℝ → M24) (n : Fin 3 → ℤ)
    (hK : ContinuousOn (fun p : ℝ × ℝ => mult 4 (K n p.1 p.2) n p.1)
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) {s : ℝ} (hs : 0 < s) (k l : Fin 24) :
    ContinuousOn (slope K n s k l) (Ioi 0) := by
  exact (Complex.continuous_ofReal.continuousOn.comp
    (continuousOn_id.inv₀ fun _ h => (ne_of_gt h)) (fun _ _ => mem_univ _)).mul
    (slice hK hs k l)

theorem weak_mode_of_deriv (n : Fin 3 → ℤ) {a s b : ℝ} (ha : 0 < a) (has : a < s)
    (hsb : s < b) (k l : Fin 24)
    (hminus : ∀ y, 0 < y → HasDerivAt (fun t => kMinus n t s k l) (slope kMinus n s k l y) y)
    (hplus : ∀ y, 0 < y → HasDerivAt (fun t => kPlus n t s k l) (slope kPlus n s k l y) y)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    -(∫ y in a..b, Input3SeparatedKernel.coeff 0 y s n k l * deriv φ y) =
      (∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * Input3SeparatedKernel.coeff 4 y s n k l * φ y) +
        (1 : M24) k l * φ s := by
  have hs := ha.trans has
  have left : [[a,s]] ⊆ Ioi 0 := by
    rw [uIcc_of_le has.le]
    exact fun t ht => lt_of_lt_of_le ha ht.1
  have right : [[s,b]] ⊆ Ioi 0 := by
    rw [uIcc_of_le hsb.le]
    exact fun t ht => lt_of_lt_of_le hs ht.1
  have dv : ∀ t, HasDerivAt φ (deriv φ t) t :=
    fun t => (hφ.differentiable (by norm_num) t).hasDerivAt
  have cv := hφ.continuous
  have cd := hφ.continuous_deriv (by norm_num)
  have sl := (slope_cont kMinus n (mult_kMinus_continuousOn251 4 n) hs k l).mono left
  have sr := (slope_cont kPlus n (mult_kPlus_continuousOn251 4 n) hs k l).mono right
  have kl := (slice (kMinus_continuousOn251 n) hs k l).mono left
  have kr := (slice (kPlus_continuousOn251 n) hs k l).mono right
  have ibl := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y hy => hminus y (left hy))
    (fun y _ => dv y) sl.intervalIntegrable (cd.intervalIntegrable a s)
  have ibr := intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y hy => hplus y (right hy))
    (fun y _ => dv y) sr.intervalIntegrable (cd.intervalIntegrable s b)
  have ksplit := split_at_source has.le hsb.le _ _
    ((kl.mul cd.continuousOn).intervalIntegrable (μ := volume))
    ((kr.mul cd.continuousOn).intervalIntegrable (μ := volume))
  have dsplit := split_at_source has.le hsb.le _ _
    ((sl.mul cv.continuousOn).intervalIntegrable (μ := volume))
    ((sr.mul cv.continuousOn).intervalIntegrable (μ := volume))
  have eqk (y : ℝ) : Input3SeparatedKernel.coeff 0 y s n k l * deriv φ y =
      (if s ≤ y then kPlus n y s k l * deriv φ y else kMinus n y s k l * deriv φ y) := by
    by_cases hy : s ≤ y <;> simp [Input3SeparatedKernel.coeff, mult, hy]
  have eqd (y : ℝ) : ((y⁻¹ : ℝ) : ℂ) * Input3SeparatedKernel.coeff 4 y s n k l * φ y =
      (if s ≤ y then slope kPlus n s k l y * φ y else slope kMinus n s k l y * φ y) := by
    by_cases hy : s ≤ y <;> simp [Input3SeparatedKernel.coeff, slope, hy]
  simp_rw [eqk, eqd]
  rw [ksplit, dsplit, ibl, ibr, hφa, hφb, mul_zero, mul_zero, zero_sub, sub_zero]
  have jump : kPlus n s s k l - kMinus n s s k l = (1 : M24) k l :=
    congrFun (congrFun (GmOffDiagJump166.jump166 n s hs) k) l
  rw [← jump, sub_mul]
  ring

end Input3ModeJump
