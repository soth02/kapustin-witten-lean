import Input3CutEnergyPropagation
import Input3WeightedCriticalControl
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodSeparation (Space)
open Input3WeightedCriticalControl (U v)
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
set_option autoImplicit false
noncomputable section
namespace Input3CutEnergyControls

/-- Removing the energy requirement permits a smooth periodic homogeneous
solution with a true projected top trace but no linear floor vanishing. -/
theorem incoming (k : ℕ) :
    ContDiffOn ℝ 1 U Slab ∧ KWGraph545.PeriodicInterior k U ∧ KWXprimeU1.TraceBC U ∧
    EqOn (lphysSlab U) 0 (Q0box k) ∧
    ¬∃ C : ℝ, 0≤C ∧ ∀ x : Space, ∀ {s : ℝ}, 0<s → s≤1 → ‖U (pt x s)‖≤s*C := by
  obtain ⟨hr,hp,_,ht,he,hn⟩ := Input3WeightedCriticalControl.critical_state k
  refine ⟨hr,hp,ht,he,?_⟩
  have hv : 0<‖v‖ := norm_pos_iff.mpr (fun hz => hn (by intro p _;simp [U,hz]))
  rintro ⟨C,hC,hb⟩
  let s := ‖v‖/(1+C+‖v‖)
  have hD : 0<1+C+‖v‖ := by linarith
  have hs : 0<s := div_pos hv hD
  have hs1 : s≤1 := (div_le_one hD).mpr (by linarith)
  have h := hb 0 hs hs1
  rw [U,pt_height,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),←div_eq_inv_mul] at h
  have hvC := (div_le_iff₀ hs).mp (h.trans (mul_le_of_le_one_left hC hs1))
  have heq : s*(1+C+‖v‖)=‖v‖ := div_mul_cancel₀ _ hD.ne'
  nlinarith [mul_pos hs hv]

/-- The strip and both endpoint cautions are genuine: the accepted y² torus
field occurs at a weight used in 443, and the normalized partner cutoff includes height 3. -/
theorem original_carrier (k : ℕ) : KWConjB414.u2 k∈KWOneSided419.KsetS1 k (KWL0321.PhysLm0 k) (-15/16) ∧
    pt (0:Space) 3∈KWCut443.Qcut k ∧ ¬ (pt (0:Space) (7/2)∈KWCut443.Qcut k) := by
  refine ⟨KWOneSidedU2431.u2_KsetS1 k (by norm_num),?_,?_⟩
  · exact ⟨Input3AllPeriodRealization.center_in k (by constructor <;> norm_num), show (3:ℝ)≤3 from le_rfl⟩
  · intro h
    have H := h.2
    change (7/2:ℝ)≤3 at H
    norm_num at H

end Input3CutEnergyControls
