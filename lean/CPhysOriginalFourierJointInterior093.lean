import CPhysOriginalFourierLogRadius078
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Matrix

namespace CPhysOriginalFourierJointInterior093

/-- Joint smoothness on the open height chart, at every finite log-radius.
The order is inner infinity; no endpoint regularity is asserted. -/
theorem original_profile_joint_interior_contDiffOn
    (v : KWA3StaticSlices.SliceCorrection)
    (hv : KWA3SliceCore.SliceCore v) (n : ℤ) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun th : ℝ × ℝ =>
        KWCPhys363.extend (KWCPhys363.prof v n th.1) th.2)
      ((Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  let S : Set (ℝ × ℝ) := (Set.univ : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1
  have hp : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun th : ℝ × ℝ => 1 - th.2 ^ 2) S :=
    (contDiff_const.sub (contDiff_snd.pow 2)).contDiffOn
  have hs : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun th : ℝ × ℝ => Real.sqrt (1 - th.2 ^ 2)) S := by
    apply hp.sqrt
    intro th hth
    have hh : 0 < th.2 ∧ th.2 < 1 := hth.2
    have hsq : th.2 ^ 2 < 1 := by nlinarith [sq_nonneg (th.2 - 1)]
    exact ne_of_gt (sub_pos.mpr hsq)
  have hpoint : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun th : ℝ × ℝ =>
        (![Real.sqrt (1 - th.2 ^ 2), 0, th.2] : KWCPhys363.Cartesian)) S := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · simpa using hs
    · simpa using (contDiffOn_const : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun _ : ℝ × ℝ => (0 : ℝ)) S)
    · simpa using (contDiff_snd.contDiffOn : ContDiffOn ℝ (∞ : WithTop ℕ∞)
        (fun th : ℝ × ℝ => th.2) S)
  have he : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun th : ℝ × ℝ => Real.exp th.1) :=
    Real.contDiff_exp.comp contDiff_fst
  have hz := he.contDiffOn.smul hpoint
  have hF0 := CPhysCartesianFourierAverage066.fourier_average_contDiff v hv n 0
  dsimp only at hF0
  have hw : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun th : ℝ × ℝ => Real.exp (th.1 / 2)) :=
    Real.contDiff_exp.comp (contDiff_fst.div_const 2)
  have hmain := hw.contDiffOn.smul (hF0.comp_contDiffOn hz)
  apply hmain.congr
  intro th hth
  have hh : th.2 ∈ Set.Ioc (0 : ℝ) 1 := ⟨hth.2.1, le_of_lt hth.2.2⟩
  simp only [KWCPhys363.extend, dif_pos hh]
  have hid := CPhysOriginalFourierLogRadius078.profile_dilation_identity
    v hv n th.1 ⟨th.2, hh⟩
  simpa only [KWCPhys363.spherePoint, Real.cos_zero, Real.sin_zero,
    mul_one, mul_zero, Complex.coe_smul, Function.comp_apply] using hid

end CPhysOriginalFourierJointInterior093
