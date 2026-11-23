import Cutoff

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
namespace KWDecayNeg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem cutoff_uniform {lam delta a b G : ℝ} {v g : ℝ → E}
    (hlam : lam < -(1 / 2 : ℝ)) (ha : 0 < a) (hab : a ≤ b) (hbd : b ≤ delta)
    (hG : 0 ≤ G) (hv : Equation lam delta v g) (hg : ContinuousOn g (Ioc 0 delta))
    (hgb : SquareBound delta (G ^ 2) g) :
    ‖(b ^ (-lam) : ℝ) • v b - (a ^ (-lam) : ℝ) • v a‖ ≤
      Real.sqrt (b ^ (1 - 2 * lam) / (1 - 2 * lam)) * G := by
  have hD : 0 < 1 - 2 * lam := by linarith
  have hgn : IntervalIntegrable (fun s => ‖g s‖ ^ 2) volume a delta :=
    (((hg.mono (show Icc a delta ⊆ Ioc 0 delta from
      fun s hs => ⟨ha.trans_le hs.1, hs.2⟩)).norm.pow 2).intervalIntegrable_of_Icc (hab.trans hbd))
  have hgm : (∫ s in a..b, ‖g s‖ ^ 2) ≤ G ^ 2 := by
    apply (intervalIntegral.integral_mono_interval le_rfl hab hbd
      (ae_of_all _ (fun s => sq_nonneg ‖g s‖)) hgn).trans
    exact hgb a ⟨ha, hab.trans hbd⟩
  have hgroot : Real.sqrt (∫ s in a..b, ‖g s‖ ^ 2) ≤ G := Real.sqrt_le_iff.mpr ⟨hG, hgm⟩
  have hw : (∫ s in a..b, (s ^ (-lam) : ℝ) ^ 2) ≤ b ^ (1 - 2 * lam) / (1 - 2 * lam) := by
    have he : (∫ s in a..b, (s ^ (-lam) : ℝ) ^ 2) = ∫ s in a..b, s ^ (-2 * lam) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hab] at hs
      have ht := Real.rpow_mul_natCast (ha.trans_le hs.1).le (-lam) 2
      convert ht.symm using 1 <;> ring
    rw [he, integral_rpow (Or.inl (by linarith : -1 < -2 * lam))]
    have hexp : -2 * lam + 1 = 1 - 2 * lam := by ring
    rw [hexp]
    apply div_le_div_of_nonneg_right _ hD.le
    linarith [Real.rpow_nonneg ha.le (1 - 2 * lam)]
  exact (finite_norm_bound ha hab hbd hv hg).trans
    (mul_le_mul (Real.sqrt_le_sqrt hw) hgroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem rate_factor {lam b : ℝ} (hb : 0 < b) (hD : 0 < 1 - 2 * lam) :
    Real.sqrt (b ^ (1 - 2 * lam) / (1 - 2 * lam)) =
      b ^ (-lam) * (Real.sqrt b / Real.sqrt (1 - 2 * lam)) := by
  rw [Real.sqrt_div (Real.rpow_nonneg hb.le _) ]
  have he : Real.sqrt (b ^ (1 - 2 * lam)) = b ^ (-lam) * Real.sqrt b := by
    apply (Real.sqrt_eq_iff_eq_sq (Real.rpow_nonneg hb.le _) (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt hb.le]
    have ht := Real.rpow_mul_natCast hb.le (-lam) 2
    have ht' : (b ^ (-lam)) ^ 2 = b ^ (-2 * lam) := by
      convert ht.symm using 1 <;> ring
    rw [ht']
    have hr := Real.rpow_add hb (-2 * lam) 1
    norm_num at hr
    convert hr using 1 <;> ring
  rw [he]
  ring

end KWDecayNeg
