import Estimate
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory

namespace Input2PoleCritical414

theorem critical_kernel {b d : ℝ} (hb : 0 < b) (hbd : b ≤ d) :
    (∫ s in b..d, (s ^ (-(1 / 2 : ℝ))) ^ 2) = Real.log (d / b) := by
  calc
    _ = ∫ s in b..d, s⁻¹ := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs0 := hb.trans_le ((uIcc_of_le hbd) ▸ hs).1
      change (s ^ (-(1 / 2 : ℝ))) ^ 2 = s⁻¹
      rw [← Real.rpow_mul_natCast hs0.le]
      norm_num [Real.rpow_neg_one]
    _ = _ := integral_inv_of_pos hb (hb.trans_le hbd)

theorem log_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {w g : ℝ → E} {d G : ℝ} (hd : 0 < d) (hG : 0 ≤ G)
    (hg : ContinuousOn g (Ioc 0 d))
    (hw : ∀ s ∈ Ioc 0 d, HasDerivAt w (((1 / 2 : ℝ) / s) • w s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖ ^ 2) ≤ G ^ 2)
    {b : ℝ} (hb : b ∈ Ioc 0 d) :
    ‖w b‖ ≤ Real.sqrt b * ((Real.sqrt d)⁻¹ * ‖w d‖ + G * Real.sqrt (Real.log (d / b))) := by
  have hi : Icc b d ⊆ Ioc 0 d := fun s hs => ⟨hb.1.trans_le hs.1, hs.2⟩
  have hc : ContinuousOn (fun s : ℝ => s ^ (-(1/2 : ℝ))) (Icc b d) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hb.1.trans_le hs.1).ne')
  let I : ℝ := ∫ s in b..d, s ^ (-(1/2 : ℝ)) * ‖g s‖
  have hcs := DecayPos.integral_cauchy_sq hb.2 hc ((hg.mono hi).norm)
  rw [critical_kernel hb.1 hb.2] at hcs
  have hl : 0 ≤ Real.log (d / b) := Real.log_nonneg ((one_le_div hb.1).2 hb.2)
  have hbound : I^2 ≤ Real.log (d / b) * G^2 :=
    hcs.trans (mul_le_mul_of_nonneg_left (he b hb) hl)
  have hrem : I ≤ G * Real.sqrt (Real.log (d / b)) := by
    have hs := Real.sq_sqrt hl
    have hn := mul_nonneg hG (Real.sqrt_nonneg (Real.log (d / b)))
    have heq : (G * Real.sqrt (Real.log (d / b)))^2 = Real.log (d / b) * G^2 := by
      rw [mul_pow, hs]
      ring
    nlinarith
  have hvar := DecayPos.variation hb.1 hb.2 hg hw
  have hn := norm_sub_le (d^(-(1/2 : ℝ)) • w d)
    (∫ s in b..d, s^(-(1/2 : ℝ)) • g s)
  rw [← hvar] at hn
  have hnorm : ‖∫ s in b..d, s^(-(1/2 : ℝ)) • g s‖ ≤ I := by
    have ht := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s => s^(-(1/2 : ℝ)) • g s) hb.2
    refine ht.trans_eq ?_
    apply intervalIntegral.integral_congr
    intro s hs
    change ‖s^(-(1/2 : ℝ)) • g s‖ = s^(-(1/2 : ℝ)) * ‖g s‖
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg
      (hb.1.trans_le ((uIcc_of_le hb.2) ▸ hs).1).le _)]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hb.1.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hd.le _)] at hn
  have hmul := mul_le_mul_of_nonneg_left
    (hn.trans (add_le_add_left (hnorm.trans hrem) _)) (Real.sqrt_nonneg b)
  have hinv : Real.sqrt b * b^(-(1/2 : ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hb.1]
    norm_num
  rw [← mul_assoc, hinv, one_mul] at hmul
  simpa only [Real.rpow_neg hd.le, ← Real.sqrt_eq_rpow] using hmul

end Input2PoleCritical414
