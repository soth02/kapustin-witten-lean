import DecayPos
import Cauchy

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory

namespace DecayPos
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem decay {v g : ℝ → E} {lam d G : ℝ}
    (hl : 1 / 2 < lam) (hd : 0 < d) (hG : 0 ≤ G)
    (hg : ContinuousOn g (Ioc 0 d))
    (hv : ∀ s ∈ Ioc 0 d, HasDerivAt v ((lam / s) • v s + g s) s)
    (he : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖g s‖^2) ≤ G^2)
    {b : ℝ} (hb : b ∈ Ioc 0 d) :
    ‖v b‖ ≤ b ^ lam * (d ^ (-lam) * ‖v d‖) +
      G / Real.sqrt (2*lam-1) * Real.sqrt b := by
  have hi : Icc b d ⊆ Ioc 0 d := fun s hs => ⟨hb.1.trans_le hs.1, hs.2⟩
  have hw : ContinuousOn (fun s : ℝ => s ^ (-lam)) (Icc b d) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hb.1.trans_le hs.1).ne')
  have hgn := (hg.mono hi).norm
  let I : ℝ := ∫ s in b..d, s ^ (-lam) * ‖g s‖
  let K : ℝ := ∫ s in b..d, s ^ (-2*lam)
  let H : ℝ := ∫ s in b..d, ‖g s‖^2
  have hI : 0 ≤ I := intervalIntegral.integral_nonneg hb.2
    (fun s hs => mul_nonneg (Real.rpow_nonneg (hb.1.trans_le hs.1).le _) (norm_nonneg _))
  have hK : 0 ≤ K := intervalIntegral.integral_nonneg hb.2
    (fun s hs => Real.rpow_nonneg (hb.1.trans_le hs.1).le _)
  have hcs := integral_cauchy_sq hb.2 hw hgn
  have hpow : (∫ s in b..d, (s ^ (-lam))^2) = K := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : 0 ≤ s := (hb.1.trans_le ((uIcc_of_le hb.2) ▸ hs).1).le
    convert (Real.rpow_mul_natCast hs0 (-lam) 2).symm using 1 <;> norm_num <;> ring
  rw [hpow] at hcs
  have hIG : I^2 ≤ K*G^2 := hcs.trans (mul_le_mul_of_nonneg_left (he b hb) hK)
  have hk : 0 < 2*lam-1 := by linarith
  have hker := kernel_integral hl hb.1 hb.2
  have hbound : I^2 ≤ b^(1-2*lam)/(2*lam-1)*G^2 :=
    hIG.trans (mul_le_mul_of_nonneg_right hker (sq_nonneg G))
  have hbp : 0 < b^lam := Real.rpow_pos_of_pos hb.1 _
  have hcancel : (b^lam)^2 * b^(1-2*lam) = b := by
    rw [← Real.rpow_mul_natCast hb.1.le, ← Real.rpow_add hb.1]
    convert Real.rpow_one b using 1 <;> ring
  have hrem : b^lam * I ≤ G / Real.sqrt (2*lam-1) * Real.sqrt b := by
    have hs := Real.sq_sqrt hk.le
    have hsb := Real.sq_sqrt hb.1.le
    have hsp := Real.sqrt_pos.2 hk
    have hmult := mul_le_mul_of_nonneg_left hbound (sq_nonneg (b^lam))
    have hsq : (b^lam * I)^2 ≤ G^2 * b / (2*lam-1) := by
      calc
        (b^lam * I)^2 ≤ (b^lam)^2 * (b^(1-2*lam)/(2*lam-1)*G^2) := by
          nlinarith [hmult]
        _ = G^2 * b / (2*lam-1) := by
          rw [div_mul_eq_mul_div, ← mul_div_assoc, ← mul_assoc, hcancel]
          ring
    have hr : (G / Real.sqrt (2*lam-1) * Real.sqrt b)^2 =
        G^2 * b / (2*lam-1) := by
      rw [mul_pow, div_pow, hs, hsb]
      ring
    have hn : 0 ≤ G / Real.sqrt (2*lam-1) * Real.sqrt b :=
      mul_nonneg (div_nonneg hG hsp.le) (Real.sqrt_nonneg _)
    nlinarith
  have hvar := variation hb.1 hb.2 hg hv
  have hn := norm_sub_le (d^(-lam) • v d) (∫ s in b..d, s^(-lam) • g s)
  rw [← hvar] at hn
  have hnorm : ‖∫ s in b..d, s^(-lam) • g s‖ ≤ I := by
    have ht := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s => s^(-lam) • g s) hb.2
    refine ht.trans_eq ?_
    apply intervalIntegral.integral_congr
    intro s hs
    change ‖s^(-lam) • g s‖ = s^(-lam) * ‖g s‖
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg
      (hb.1.trans_le ((uIcc_of_le hb.2) ▸ hs).1).le _)]
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hb.1.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hd.le _)] at hn
  have hmul := mul_le_mul_of_nonneg_left (hn.trans (add_le_add_left hnorm _)) hbp.le
  have hinv : b^lam * b^(-lam) = 1 := by
    rw [← Real.rpow_add hb.1, add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, hinv, one_mul, mul_add] at hmul
  linarith

end DecayPos
