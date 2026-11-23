import Input3MovingTorus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory Set CubeOrthogonality1160 Input3HolderRadial
set_option autoImplicit false
noncomputable section
namespace Input3MovingPathFTC

theorem rectangle (h : ℝ × Space → ℝ) (hc : Continuous h) :
    Integrable h (((volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Q 3))) := by
  rw [Measure.prod_restrict]
  let a : Space := fun _ => -3
  let b : Space := fun _ => 3
  apply (hc.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_Icc (a:=a) (b:=b)))).mono_set
  intro p hp
  exact ⟨⟨hp.1.1.le,hp.1.2⟩,⟨fun k => (hp.2 k).1.le,fun k => (hp.2 k).2.le⟩⟩

theorem average (h : ℝ × Space → ℝ) (hc : Continuous h) {B : ℝ}
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, (∫ r in Q 3,h (t,r))≤B) :
    IntegrableOn (fun r => ∫ t in Ioc (0:ℝ) 1,h (t,r)) (Q 3) ∧
    (∫ r in Q 3, ∫ t in Ioc (0:ℝ) 1,h (t,r))≤B := by
  have hi := rectangle h hc
  refine ⟨hi.integral_prod_right,?_⟩
  rw [←integral_integral_swap (f:=fun t r => h (t,r)) hi]
  have hB : IntegrableOn (fun _ : ℝ => B) (Ioc (0:ℝ) 1) := integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
  apply (integral_mono_ae hi.integral_prod_left hB ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono hb)).trans_eq
  simp [Real.volume_real_Ioc_of_le (by norm_num : (0:ℝ)≤1)]

theorem line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F D : ℝ → E) (hc : Continuous D) (hd : ∀ t, HasDerivAt F (D t) t) :
    ‖F 0-F 1‖ ≤ ∫ t in Ioc (0:ℝ) 1, ‖D t‖ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1)] at h
  rw [norm_sub_rev,←h]
  exact norm_integral_le_integral_norm _

end Input3MovingPathFTC
