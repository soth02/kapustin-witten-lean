import CPhysOriginalModeInputAssembly119
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ENNReal
namespace CPhysOriginalInputDensityTonelli143
theorem original_input_density_tonelli
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) :
    let ρ : ℤ → ℝ → ℝ → ℝ≥0∞ := fun n u z =>
      ENNReal.ofReal (KWCPhys363.square
        (KWCPhys363.radialDeriv v n u z -
          (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n u) z)) +
        ENNReal.ofReal
          (KWCPhys363.p z *
              KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n u) z) +
            KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n u) z) /
              KWCPhys363.p z +
            KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n u) z) / z ^ 2)
    (∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1, ∑' n : ℤ, ρ n t h) =
      ∑' n : ℤ, ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1, ρ n t h := by
  intro ρ
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod
    ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))
  have hm : ∀ n : ℤ, AEMeasurable (fun th : ℝ × ℝ => ρ n th.1 th.2) μ := by
    intro n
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
    simpa only [ρ, S, T, B] using hSm.add hTm
  have hsum : AEMeasurable (fun th : ℝ × ℝ => ∑' n : ℤ, ρ n th.1 th.2) μ :=
    AEMeasurable.ennreal_tsum hm
  calc
    (∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1, ∑' n : ℤ, ρ n t h) =
        ∫⁻ th, ∑' n : ℤ, ρ n th.1 th.2 ∂μ :=
      (lintegral_prod _ hsum).symm
    _ = ∑' n : ℤ, ∫⁻ th, ρ n th.1 th.2 ∂μ := lintegral_tsum hm
    _ = ∑' n : ℤ, ∫⁻ t : ℝ, ∫⁻ h in Set.Ioo (0 : ℝ) 1, ρ n t h := by
      congr 1
      funext n
      exact lintegral_prod _ (hm n)
end CPhysOriginalInputDensityTonelli143
