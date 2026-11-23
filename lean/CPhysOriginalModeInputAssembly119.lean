import CPhysOriginalShiftedRadialSplit118
import CPhysOriginalAnLintegralSplit119
import CPhysOriginalRadialHeightFubiniCtl536

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace CPhysOriginalModeInputAssembly119
theorem original_mode_input_density_assembly
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    (∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
        (ENNReal.ofReal (KWCPhys363.square
            (KWCPhys363.radialDeriv v n t h -
              (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) h)) +
          ENNReal.ofReal
            (KWCPhys363.p h *
                KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) h) +
              KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n t) h) /
                KWCPhys363.p h +
              KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) h) / h ^ 2))) =
      ∫⁻ t : ℝ, (KWCPhys363.Rad v n t + KWCPhys363.An n (KWCPhys363.prof v n t)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  let U : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
  let A : ℝ × ℝ → ℝ := fun th =>
    KWCPhys363.square (KWCPhys363.radialDeriv v n th.1 th.2)
  let B : ℝ × ℝ → ℝ := fun th =>
    KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2)
  let J : ℝ × ℝ → ℝ := fun th =>
    (∑ k : Fin 24,
      starRingEnd ℂ (KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2 k) *
        KWCPhys363.radialDeriv v n th.1 th.2 k).re
  let S : ℝ × ℝ → ℝ := fun th => KWCPhys363.square
    (KWCPhys363.radialDeriv v n th.1 th.2 -
      (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2)
  let T : ℝ × ℝ → ℝ := fun th =>
    KWCPhys363.p th.2 *
        KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n th.1) th.2) +
      KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n th.1) th.2) /
        KWCPhys363.p th.2 + B th / th.2 ^ 2
  have hpoint : S = fun th => A th - J th + B th / 4 := by
    funext th
    exact CPhysOriginalShiftedRadialSplit118.square_sub_half_smul _ _
  obtain ⟨hA, hB⟩ : Integrable A μ ∧ Integrable B μ :=
    CPhysOriginalRadialProfileSquareIntegrable118.original_radial_and_profile_square_integrable
      v hv n
  obtain ⟨hJ, _⟩ : Integrable J μ ∧ (∫ th, J th ∂μ) = 0 :=
    CPhysOriginalRadialHeightFubiniCtl536.original_consumer v hv n
  have hS : Integrable S μ := by
    rw [hpoint]
    exact (hA.sub hJ).add (hB.div_const 4)
  have hsq : Continuous KWCPhys363.square := by
    unfold KWCPhys363.square
    exact continuous_finset_sum _ (fun k _ => ((continuous_apply k).norm).pow 2)
  have hE : ContinuousOn
      (fun th : ℝ × ℝ => KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2) U :=
    (CPhysOriginalFourierJointInterior093.original_profile_joint_interior_contDiffOn
      v hv n).continuousOn
  have hBcont : ContinuousOn B U := hsq.comp_continuousOn hE
  have hTpoint : T = fun th =>
      KWCPhys363.AnDensity n (KWCPhys363.prof v n th.1) th.2 - B th / 4 := by
    funext th
    dsimp [T, B, KWCPhys363.AnDensity]
    ring
  have hTcont : ContinuousOn T U := by
    rw [hTpoint]
    exact (CPhysOriginalAnDensityContinuity109.original_anDensity_joint_continuousOn_interior
      v hv n).sub (hBcont.div_const 4)
  have hμ : μ = ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict U := by
    dsimp [μ, U]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hTm : AEMeasurable (fun th => ENNReal.ofReal (T th)) μ := by
    rw [hμ]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (hTcont.aemeasurable (MeasurableSet.univ.prod measurableSet_Ioo))
  have hSm : AEMeasurable (fun th => ENNReal.ofReal (S th)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hS.aestronglyMeasurable.aemeasurable
  have hAm : AEMeasurable (fun th => ENNReal.ofReal (A th)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hA.aestronglyMeasurable.aemeasurable
  have hRad : AEMeasurable (fun t => KWCPhys363.Rad v n t) volume :=
    hAm.lintegral_prod_right'
  change (∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal (S (t, h)) + ENNReal.ofReal (T (t, h))) = _
  rw [← lintegral_prod (fun th => ENNReal.ofReal (S th) + ENNReal.ofReal (T th))
      (hSm.add hTm), lintegral_add_left' hSm,
    lintegral_prod (fun th => ENNReal.ofReal (S th)) hSm,
    lintegral_prod (fun th => ENNReal.ofReal (T th)) hTm]
  rw [CPhysOriginalShiftedRadialSplit118.original_shifted_radial_square_split v hv n,
    add_assoc, ← CPhysOriginalAnLintegralSplit119.original_An_lintegral_split v hv n]
  exact (lintegral_add_left' hRad _).symm
end CPhysOriginalModeInputAssembly119
