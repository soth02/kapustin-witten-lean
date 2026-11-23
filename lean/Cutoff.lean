import Endpoint
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
namespace KWDecayNeg
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem finite_norm_bound {lam delta a b : ℝ} {v g : ℝ → E}
    (ha : 0 < a) (hab : a ≤ b) (hbd : b ≤ delta)
    (hv : Equation lam delta v g) (hg : ContinuousOn g (Ioc 0 delta)) :
    ‖(b ^ (-lam) : ℝ) • v b - (a ^ (-lam) : ℝ) • v a‖ ≤
      Real.sqrt (∫ s in a..b, (s ^ (-lam) : ℝ) ^ 2) *
        Real.sqrt (∫ s in a..b, ‖g s‖ ^ 2) := by
  have hs : Icc a b ⊆ Ioc 0 delta := fun s hs => ⟨ha.trans_le hs.1, hs.2.trans hbd⟩
  have hp : ContinuousOn (fun s : ℝ => s ^ (-lam)) (Icc a b) :=
    continuousOn_id.rpow_const (fun s hs' => Or.inl (hs hs').1.ne')
  have hgn : ContinuousOn (fun s => ‖g s‖) (Icc a b) := (hg.mono hs).norm
  have hpm : AEStronglyMeasurable (fun s : ℝ => s ^ (-lam)) (volume.restrict (Ioc a b)) :=
    (hp.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hgm : AEStronglyMeasurable (fun s => ‖g s‖) (volume.restrict (Ioc a b)) :=
    (hgn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hpi : IntegrableOn (fun s : ℝ => (s ^ (-lam)) ^ 2) (Ioc a b) :=
    ((hp.pow 2).intervalIntegrable_of_Icc hab).1
  have hgi : IntegrableOn (fun s => ‖g s‖ ^ 2) (Ioc a b) :=
    ((hgn.pow 2).intervalIntegrable_of_Icc hab).1
  have hpl : MemLp (fun s : ℝ => s ^ (-lam)) 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq hpm).mpr hpi
  have hgl : MemLp (fun s => ‖g s‖) 2 (volume.restrict (Ioc a b)) :=
    (memLp_two_iff_integrable_sq hgm).mpr hgi
  have hpn : 0 ≤ᵐ[volume.restrict (Ioc a b)] (fun s : ℝ => s ^ (-lam)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    exact Real.rpow_nonneg (ha.trans_le hs'.1.le).le _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hpn
    (ae_of_all _ (fun s => norm_nonneg (g s)))
    (by simpa using hpl) (by simpa using hgl)
  rw [finite_variation ha hab hbd hv hg]
  apply (intervalIntegral.norm_integral_le_integral_norm hab).trans
  have hn : (∫ s in a..b, ‖(s ^ (-lam) : ℝ) • g s‖) =
      ∫ s in Ioc a b, (s ^ (-lam) : ℝ) * ‖g s‖ := by
    rw [intervalIntegral.integral_of_le hab]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs'
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (ha.trans_le hs'.1.le).le _)]
  rw [hn]
  simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow,
    intervalIntegral.integral_of_le hab] using hh

end KWDecayNeg
