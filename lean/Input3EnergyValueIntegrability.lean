import Input3HeightPowerIntegral
import Input3WeightedHeightScalars
open Set MeasureTheory KWTargetPerturbation KWMW268 KWMW272 KWOneSided419
open Input3OneSidedCut (scale smooth_scale)
open Input3WeightedRawDescent (scale_pos scale_times_height height_power)
set_option autoImplicit false
noncomputable section
namespace Input3ForcedFlux

theorem cap_power_integrable (k : ℕ) (e : ℝ) (he : -1<e) :
    IntegrableOn (fun p : Point => (rS1 (p 3))^e) (Q0box k) := by
  have hC : Continuous (fun y : ℝ => (scale y)^e) := continuous_iff_continuousAt.mpr
    (fun y => ((Real.contDiffAt_rpow_const_of_ne (p:=e) (scale_pos y).ne').comp y (smooth_scale y)).continuousAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).exists_bound_of_continuousOn hC.continuousOn
  apply ((height_power k e he).const_mul B).mono'
    ((((rS1_contDiff (n:=1)).continuous.measurable.comp (measurable_pi_apply (3:Fin 4))).pow_const e).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (KWMW268Seam.Q0box_open k).measurableSet] with p hp
  change ‖(rS1 (p 3))^e‖ ≤ B*(p 3)^e
  rw [Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (rS1_pos hp.2.1) _),←scale_times_height hp.2.1,
    Real.mul_rpow (scale_pos _).le hp.2.1.le]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hB _ ⟨hp.2.1.le,hp.2.2.le⟩))
    (Real.rpow_nonneg hp.2.1.le _)

/-- Finite original one-sided energy, including the literal value part of 419, implies
unweighted L¹ on the full open physical box whenever the weight exceeds −1. -/
theorem energy_L1 {k : ℕ} {lam : ℝ} {u : MState k} (hl : -1<lam) (hu : u∈XlamS1 k lam) :
    IntegrableOn (lift k u) (Q0box k) := by
  let e := -2*lam-1
  let W := fun p : Point => (rS1 (p 3))^e
  have hm := (KWMW268Seam.Q0box_open k).measurableSet
  have hc := hu.2.1.continuousOn
  have hW : Measurable W := ((rS1_contDiff (n:=1)).continuous.measurable.comp
    (measurable_pi_apply (3:Fin 4))).pow_const e
  have hpos {p : Point} (hp : p∈Q0box k) : 0<W p := Real.rpow_pos_of_pos (rS1_pos hp.2.1) _
  have hE : IntegrableOn (fun p => W p * ‖T268 k u p‖^2) (Q0box k) := by
    refine ⟨hW.aestronglyMeasurable.mul ((hc.norm.pow 2).aestronglyMeasurable hm), ?_⟩
    apply (hasFiniteIntegral_iff_ofReal ?_).mpr
    · apply lt_of_le_of_lt _ hu.2.2
      apply setLIntegral_mono' hm
      intro p hp
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (hpos hp).le
    · filter_upwards [ae_restrict_mem hm] with p hp using mul_nonneg (hpos hp).le (sq_nonneg _)
  have hI := cap_power_integrable k (-e) (by dsimp [e];linarith)
  have H : IntegrableOn (T268 k u) (Q0box k) := by
    apply (hI.add hE).mono' (hc.aestronglyMeasurable hm)
    filter_upwards [ae_restrict_mem hm] with p hp
    change ‖T268 k u p‖ ≤ (rS1 (p 3))^(-e)+W p*‖T268 k u p‖^2
    rw [Real.rpow_neg (rS1_pos hp.2.1).le]
    change ‖T268 k u p‖ ≤ (W p)⁻¹ + W p*‖T268 k u p‖^2
    have hh := sq_nonneg (W p * ‖T268 k u p‖-1)
    apply (le_of_mul_le_mul_left (a:=W p) _ (hpos hp))
    rw [mul_add, mul_inv_cancel₀ (hpos hp).ne']
    nlinarith [mul_nonneg (hpos hp).le (norm_nonneg (T268 k u p))]
  exact H.congr (Filter.EventuallyEq.symm (Filter.eventuallyEq_of_mem (ae_restrict_mem hm) (fun p hp => KWC388.lift_eq_T268 k u hp)))

end Input3ForcedFlux
