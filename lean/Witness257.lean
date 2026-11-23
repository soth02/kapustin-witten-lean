import Embed257
import Controls257
/-! Job 257: nonzero C2 witness and a faithfulness limit. `vB s` is nonzero only on the boundary slice
`y = 0`; the realization never reads it on the open slab, so `vB s ∈ Hmu mu ∩ Xlam lam` for every
weight. The carriers are sets of pointwise fields, not MW's quotient/closure spaces (limitation F1). -/
noncomputable section
open Set Filter MeasureTheory

namespace KWMW257W
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW257 KWMW257C

noncomputable def vB (s : KWA1BackgroundInteraction.State) : MState := fun m => if (m.2 : ℝ) = 0 then s else 0

theorem T_vB (s : KWA1BackgroundInteraction.State) (p : Point) (hp : p ∈ slab) : T257 (vB s) p = 0 := by
  have h : p 3 ∈ Icc (0:ℝ) 4 := ⟨hp.1.le, hp.2.le⟩
  simp only [T257, TV, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h, vB, proj]
  rw [if_neg (ne_of_gt hp.1)]

theorem vB_ne (s : KWA1BackgroundInteraction.State) (hs : s ≠ 0) : vB s ≠ 0 := by
  intro h
  have := congrFun h ((fun _ => 0), ⟨0, by norm_num, by norm_num⟩)
  simp [vB] at this; exact hs this

/-- F1 (compiled): a nonzero element of every `Hmu mu` (boundary-slice artifact). -/
theorem hmu_nonzero (mu : ℝ) : ∃ v ∈ Hmu mu, v ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_state_ne
  refine ⟨vB s, ?_, vB_ne s hs⟩
  have hF : EqOn (fun p : Point => (rP p) ^ (-mu) • T257 (vB s) p) (fun _ => 0) slab := by
    intro p hp; simp [T_vB s p hp]
  have hD : ∀ p ∈ slab, fderiv ℝ (fun p : Point => (rP p) ^ (-mu) • T257 (vB s) p) p = 0 := by
    intro p hp
    have hev : (fun p : Point => (rP p) ^ (-mu) • T257 (vB s) p) =ᶠ[nhds p] fun _ => 0 := by
      have ho : IsOpen slab := by
        have h1 : IsOpen {p : Point | 0 < p 3} := isOpen_lt continuous_const (continuous_apply 3)
        have h2 : IsOpen {p : Point | p 3 < 4} := isOpen_lt (continuous_apply 3) continuous_const
        exact h1.inter h2
      filter_upwards [ho.mem_nhds hp] with q hq using hF hq
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  refine ⟨?_, 0, le_refl 0, ⟨fun p hp => ?_, fun p hp q hq _ => ?_⟩, fun i => ⟨fun p hp => ?_, fun p hp q hq _ => ?_⟩⟩
  · exact (differentiableOn_const (0 : KWA1BackgroundInteraction.State)).congr (fun p hp => hF hp)
  · simp [hF hp]
  · simp [hF hp, hF hq]
  · simp [hD p hp]
  · simp [hD p hp, hD q hq]

/-- F1 (compiled): the same field lies in every `Xlam lam`. -/
theorem xlam_nonzero (lam : ℝ) : ∃ v ∈ Xlam lam, v ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_state_ne
  refine ⟨vB s, ⟨fun _ _ => 0, fun _ => testField_zero, ?_, ?_⟩, vB_ne s hs⟩
  · have : (∫⁻ p in box, ENNReal.ofReal (‖(0 : KWA1BackgroundInteraction.State) -
        (rP p) ^ (-(lam + 1/2)) • T257 (vB s) p‖ ^ 2)) = 0 := by
      have hb : MeasurableSet box := by
        have e : box = (⋂ j : Fin 3, ({p : Point | 0 ≤ p (Fin.castSucc j)} ∩ {p | p (Fin.castSucc j) < 1})) ∩
            ({p : Point | 0 < p 3} ∩ {p | p 3 < 4}) := by
          ext p; simp [box, Set.mem_iInter]
        rw [e]
        refine MeasurableSet.inter (MeasurableSet.iInter fun j => ?_) ?_
        · exact (measurableSet_le measurable_const (measurable_pi_apply _)).inter
            (measurableSet_lt (measurable_pi_apply _) measurable_const)
        · exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
            (measurableSet_lt (measurable_pi_apply _) measurable_const)
      rw [setLIntegral_congr_fun hb (Filter.Eventually.of_forall fun p hp => by
        simp [T_vB s p ⟨hp.2.1, hp.2.2⟩] : ∀ᵐ p ∂MeasureTheory.volume, p ∈ box → _ = (fun _ => (0:ENNReal)) p)]
      simp
    simp only [this]; exact tendsto_const_nhds
  · intro ε hε; exact ⟨0, fun n _ m _ => by simpa using hε⟩

end KWMW257W
