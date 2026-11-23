import Endpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
namespace KWDecayNeg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem eliminate_homogeneous {lam delta b H M : ℝ} {v : ℝ → E}
    (hlam : lam < -(1 / 2 : ℝ)) (hb : b ∈ Ioc 0 delta)
    (hc : ContinuousOn v (Ioc 0 delta)) (hv : SquareBound delta M v)
    (hcut : ∀ a ∈ Ioc 0 b,
      ‖(b ^ (-lam) : ℝ) • v b - (a ^ (-lam) : ℝ) • v a‖ ≤ H) :
    ‖(b ^ (-lam) : ℝ) • v b‖ ≤ H := by
  by_contra hh
  have hd : 0 < ‖(b ^ (-lam) : ℝ) • v b‖ - H := sub_pos.mpr (lt_of_not_ge hh)
  let d : ℝ := ‖(b ^ (-lam) : ℝ) • v b‖ - H
  have hlow : ∀ a ∈ Ioo 0 b, d ≤ a ^ (-lam) * ‖v a‖ := by
    intro a ha
    have ht := norm_sub_norm_le ((b ^ (-lam) : ℝ) • v b) ((a ^ (-lam) : ℝ) • v a)
    have hh' := hcut a ⟨ha.1, ha.2.le⟩
    have hna : ‖(a ^ (-lam) : ℝ) • v a‖ = a ^ (-lam) * ‖v a‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.1.le _)]
    rw [hna] at ht
    dsimp [d]
    linarith
  have hlow' : ∀ a ∈ Ioo 0 b, a ^ lam ≤ ‖v a‖ / d := by
    intro a ha
    have hp : 0 < a ^ (-lam) := Real.rpow_pos_of_pos ha.1 _
    have he : a ^ lam * a ^ (-lam) = 1 := by
      rw [← Real.rpow_add ha.1]
      simp
    apply (le_div_iff₀ hd).mpr
    apply (mul_le_mul_right hp).mp
    calc
      a ^ lam * d * a ^ (-lam) = d := by
        calc
          _ = (a ^ lam * a ^ (-lam)) * d := by ring
          _ = d := by rw [he, one_mul]
      _ ≤ a ^ (-lam) * ‖v a‖ := hlow a ha
      _ = ‖v a‖ * a ^ (-lam) := mul_comm _ _
  have hi := (square_integrable (show 0 < delta from hb.1.trans_le hb.2) hc hv).mono_set
    (show Ioo 0 b ⊆ Ioc 0 delta from fun s hs => ⟨hs.1, hs.2.le.trans hb.2⟩)
  have hpcont : ContinuousOn (fun s : ℝ => s ^ (2 * lam)) (Ioo 0 b) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl hs.1.ne')
  have hpow : IntegrableOn (fun s : ℝ => s ^ (2 * lam)) (Ioo 0 b) := by
    apply (hi.div_const (d ^ 2)).mono' (hpcont.aestronglyMeasurable measurableSet_Ioo)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with a ha
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.1.le _)]
    have hh' := pow_le_pow_left₀ (Real.rpow_nonneg ha.1.le lam) (hlow' a ha) 2
    have he : a ^ (2 * lam) = (a ^ lam) ^ 2 := by
      simpa [mul_comm] using Real.rpow_mul_natCast ha.1.le lam 2
    simpa only [he, div_pow] using hh'
  exact negative_power_not_integrable hlam hb.1 hpow

end KWDecayNeg
