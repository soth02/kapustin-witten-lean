import CPhysOriginalAnDensityContinuity109
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
open MeasureTheory
namespace CPhysOriginalAnLintegralSplit119
theorem original_An_lintegral_split
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    ∫⁻ t : ℝ, KWCPhys363.An n (KWCPhys363.prof v n t) =
      (∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / 4)) +
        ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (KWCPhys363.p h *
                KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) h) +
              KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n t) h) /
                KWCPhys363.p h +
              KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / h ^ 2) := by
  -- the quarter-mass density on the open chart U = univ ×ˢ Ioo 0 1
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
  let f1 : ℝ × ℝ → ℝ := fun th =>
    KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2) / 4
  have hsq : Continuous KWCPhys363.square := by
    unfold KWCPhys363.square
    exact continuous_finset_sum _ (fun k _ => ((continuous_apply k).norm).pow 2)
  have hE : ContinuousOn
      (fun th : ℝ × ℝ => KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2) S :=
    (CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn
      v hv n).continuousOn
  have hf1 : ContinuousOn f1 S := (hsq.comp_continuousOn hE).div_const 4
  have hS : MeasurableSet S := MeasurableSet.univ.prod measurableSet_Ioo
  -- joint a.e.-measurability for the product of volume with the restricted height measure
  have hjoint : AEMeasurable (fun th : ℝ × ℝ => ENNReal.ofReal (f1 th))
      ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1))) := by
    have hprod : (volume : Measure ℝ).prod (volume.restrict (Set.Ioo (0 : ℝ) 1)) =
        ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict S := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod]
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hf1.aemeasurable hS)
  have hout : AEMeasurable (fun t : ℝ => ∫⁻ h in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal
        (KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / 4)) volume :=
    hjoint.lintegral_prod_right'
  -- per log-radius: split the height lintegral
  have hslice : ∀ t : ℝ, KWCPhys363.An n (KWCPhys363.prof v n t) =
      (∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / 4)) +
        ∫⁻ h in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal
            (KWCPhys363.p h *
                KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) h) +
              KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n t) h) /
                KWCPhys363.p h +
              KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / h ^ 2) := by
    intro t
    have hct : ContinuousOn (fun h : ℝ => f1 (t, h)) (Set.Ioo (0 : ℝ) 1) := by
      refine hf1.comp (Continuous.prodMk continuous_const continuous_id).continuousOn ?_
      intro h hh
      exact ⟨Set.mem_univ t, hh⟩
    have hmeas : AEMeasurable (fun h : ℝ => ENNReal.ofReal (f1 (t, h)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ENNReal.measurable_ofReal.comp_aemeasurable (hct.aemeasurable measurableSet_Ioo)
    unfold KWCPhys363.An
    rw [← lintegral_add_left' hmeas]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    have hp : 0 < KWCPhys363.p h := by
      unfold KWCPhys363.p
      nlinarith [hh.1, hh.2]
    have hh2 : 0 < h ^ 2 := pow_pos hh.1 2
    have hsq0 : ∀ w : KWCPhys363.C24, 0 ≤ KWCPhys363.square w := fun w => by
      unfold KWCPhys363.square
      exact Finset.sum_nonneg (fun k _ => by positivity)
    have h1 : 0 ≤ f1 (t, h) := div_nonneg (hsq0 _) (by norm_num)
    have h2 : 0 ≤ KWCPhys363.p h *
          KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) h) +
        KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n t) h) /
          KWCPhys363.p h +
        KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / h ^ 2 := by
      have a1 := mul_nonneg hp.le (hsq0 (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) h))
      have a2 := div_nonneg (hsq0 (KWCPhys363.angular n (KWCPhys363.prof v n t) h)) hp.le
      have a3 := div_nonneg (hsq0 (KWCPhys363.extend (KWCPhys363.prof v n t) h)) hh2.le
      linarith
    rw [← ENNReal.ofReal_add h1 h2]
    congr 1
    show KWCPhys363.AnDensity n (KWCPhys363.prof v n t) h = _
    unfold KWCPhys363.AnDensity
    simp only [f1]
    ring
  simp_rw [hslice]
  exact lintegral_add_left' hout _
end CPhysOriginalAnLintegralSplit119
