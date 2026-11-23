import Input3ClassicalDirections
import Input3SourceTranslate

open MeasureTheory Set Input3SmoothPeriodicTests Input3PeriodicCubeFTC
open GmOffDiagSym159 Input3ModeJump Input3TangentialDerivative
open Input3InfiniteGreen Input3FullWeak
open scoped ContDiff BigOperators Interval Matrix
set_option autoImplicit false
noncomputable section
namespace Input3SmoothPhysical

/-- Unweighted height integral of the original, translated physical value row. -/
def sourceIntegral (F : Family) (z : Space) (a s b : ℝ) : M24 := fun k l =>
  ∫ y in a..b, sourceRead 0 F y s z k l

/-- The zeroth order coefficient is integrated with the factor 1/y in the normalized operator. -/
def sourcePotential (F : Family) (z : Space) (a s b : ℝ) : M24 := fun k l =>
  ∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * sourceRead 0 F y s z k l

def weakOperator (F : Family) (z : Space) (a s b : ℝ) : M24 :=
  -sourceIntegral (heightDerivative F) z a s b -
    (∑ j : Fin 3, Jc j * sourceIntegral (jointPD j F) z a s b) -
    Ac * sourcePotential F z a s b

theorem translate_joint (F : Family) (hF : ContDiff ℝ ∞ F) (z : Space) (j : Fin 3) :
    jointPD j (translate F z) = translate (jointPD j F) z := by
  funext ⟨y,r⟩
  rw [← line_deriv _ (translate_smooth F hF z)]
  change deriv (fun t => F (y,line r j t + z)) 0 = jointPD j F (y,r+z)
  have he (t : ℝ) : line r j t + z = line (r+z) j t := by unfold line; abel
  simpa only [he] using line_deriv F hF y (r+z) j

theorem physical_reads {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun r => F (y,r))) (z : Space) (k l : Fin 24) :
    (derivativeRead (profiles (translate F z)) s k l =ᵐ[volume.restrict (Ι a b)]
       fun y => sourceRead 0 (heightDerivative F) y s z k l) ∧
    (∀ j, tangentRead (profiles (translate F z)) j s k l =ᵐ[volume.restrict (Ι a b)]
       fun y => sourceRead 0 (jointPD j F) y s z k l) ∧
    ((fun y => weighted 0 (profiles (translate F z)) s y k l) =ᵐ[volume.restrict (Ι a b)]
       fun y => ((y⁻¹ : ℝ) : ℂ) * sourceRead 0 F y s z k l) := by
  have hG := translate_smooth F hF z
  have hp := translate_periodic F hP z
  refine ⟨?_,fun j => ?_,?_⟩
  · rw [derivative_read _ hG hp, translate_derivative F hF z]
    exact shift_read_ae 0 _ (smooth_height hF).continuous (periodic_height hF hP) ha has hsb hb z k l
  · rw [tangent_read _ hG hp, translate_joint F hF z]
    exact shift_read_ae 0 _ (smooth_jointPD j hF).continuous (periodic_joint j F hF hP) ha has hsb hb z k l
  · have H := shift_read_ae 0 F hF.continuous hP ha has hsb hb z k l
    filter_upwards [H] with y hy
    simp only [weighted, original_read 0 _ hG hp, hy]

theorem operator_eq {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun r => F (y,r))) (z : Space) :
    weakOperator F z a s b =
    -heightIntegral (profiles (translate F z)) a s b -
    (∑ j : Fin 3, Jc j * tangentIntegral (profiles (translate F z)) j a s b) -
    Ac * integrated 0 (profiles (translate F z)) a s b := by
  have H := physical_reads ha has hsb hb F hF hP z
  have HH : heightIntegral (profiles (translate F z)) a s b = sourceIntegral (heightDerivative F) z a s b := by
    ext k l; exact intervalIntegral.integral_congr_ae_restrict (H k l).1
  have HT (j : Fin 3) : tangentIntegral (profiles (translate F z)) j a s b = sourceIntegral (jointPD j F) z a s b := by
    ext k l; exact intervalIntegral.integral_congr_ae_restrict ((H k l).2.1 j)
  have HV : integrated 0 (profiles (translate F z)) a s b = sourcePotential F z a s b := by
    ext k l; exact intervalIntegral.integral_congr_ae_restrict (H k l).2.2
  simp only [weakOperator,HH,HT,HV]

/-- Distributional first-order Green identity, with the original smooth test on the
period-six cell, evaluated at the caller's horizontal and vertical source coordinates. -/
theorem physical_green {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun r => F (y,r)))
    (hFa : ∀ r, F (a,r) = 0) (hFb : ∀ r, F (b,r) = 0) (z : Space) :
    weakOperator F z a s b = F (s,z) • (1 : M24) := by
  have hG := translate_smooth F hF z
  have hp := translate_periodic F hP z
  obtain ⟨A,hA⟩ := test (translate F z) hG hp a b (fun r => hFa (r+z)) (fun r => hFb (r+z))
  have T : Test a b (profiles (translate F z)) A := hA
  rw [operator_eq ha has hsb hb F hF hP z, full_green ha has hsb hb T, reconstruct _ hG hp]
  simp [translate]

theorem physical_integrability {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun r => F (y,r)))
    (hFa : ∀ r, F (a,r) = 0) (hFb : ∀ r, F (b,r) = 0) (z : Space) (k l : Fin 24) :
    IntervalIntegrable (fun y => sourceRead 0 (heightDerivative F) y s z k l) volume a b ∧
    (∀ j, IntervalIntegrable (fun y => sourceRead 0 (jointPD j F) y s z k l) volume a b) ∧
    IntervalIntegrable (fun y => ((y⁻¹ : ℝ) : ℂ) * sourceRead 0 F y s z k l) volume a b := by
  have hG := translate_smooth F hF z
  have hp := translate_periodic F hP z
  obtain ⟨A,hA⟩ := test (translate F z) hG hp a b (fun r => hFa (r+z)) (fun r => hFb (r+z))
  have T : Test a b (profiles (translate F z)) A := hA
  obtain ⟨h,t,v⟩ := full_integrability ha has hsb hb T k l
  obtain ⟨H,D,V⟩ := physical_reads ha has hsb hb F hF hP z k l
  exact ⟨h.congr H, fun j => (t j).congr (D j), v.congr V⟩

/-- The same weak identity in the original forcing coordinates of 920. -/
theorem physical_packed_green {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    (F : Family) (hF : ContDiff ℝ ∞ F) (hP : ∀ y, Periodic (fun r => F (y,r)))
    (hFa : ∀ r, F (a,r) = 0) (hFb : ∀ r, F (b,r) = 0) (z : Space) (v : KWFmu370.St) :
    cR (KWXprimeU0.M 3) *ᵥ (weakOperator F z a s b *ᵥ complexFlat (MWLitCpackElaboration1201.Cpack1201 v)) =
      F (s,z) • complexFlat v := by
  have hG := translate_smooth F hF z
  have hp := translate_periodic F hP z
  obtain ⟨A,hA⟩ := test (translate F z) hG hp a b (fun r => hFa (r+z)) (fun r => hFb (r+z))
  have T : Test a b (profiles (translate F z)) A := hA
  rw [operator_eq ha has hsb hb F hF hP z]
  simpa only [reconstruct _ hG hp,translate,zero_add] using full_packed_green ha has hsb hb T v

end Input3SmoothPhysical
