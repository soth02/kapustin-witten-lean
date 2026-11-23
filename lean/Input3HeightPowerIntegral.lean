import Input3CutEnergySlices
open Set MeasureTheory KWTargetPerturbation KWMW268 CubeOrthogonality1160
open Input3PhysicalKernel (pt pt_height)
set_option autoImplicit false
noncomputable section
namespace Input3WeightedRawDescent

theorem height_power (k : ℕ) (e : ℝ) (he : -1<e) :
    IntegrableOn (fun p : Point => (p 3)^e) (Q0box k) := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  apply (hm.integrableOn_comp_preimage E.measurableEmbedding).mp
  have eq (z : ℝ × (Fin 3→ℝ)) : E z=pt z.2 z.1 := Fin.insertNth_last' .. 
  have ep : E ⁻¹' Q0box k=Ioo (0:ℝ) 4 ×ˢ Q (a k) := by
    ext z
    change E z∈Q0box k ↔ z.1∈Ioo (0:ℝ) 4 ∧ z.2∈Q (a k)
    rw [eq]
    simp only [Q0box,mem_setOf_eq,pt_height,pt,Fin.snoc_castSucc,Q,mem_Ioo, and_comm]
    rfl
  rw [ep]
  change Integrable ((fun p : Point => (p 3)^e) ∘ E) (((volume:Measure ℝ).prod volume).restrict _)
  rw [← Measure.prod_restrict]
  have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0:ℝ)<4)).mpr he
  have hC := integrableOn_Q_of_continuous (a k) (continuous_const (y:=(1:ℝ)))
  simpa only [Function.comp_def,eq,pt_height,mul_one] using h.mul_prod hC

end Input3WeightedRawDescent
