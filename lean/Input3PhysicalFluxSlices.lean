import Input3PhysicalFluxBox
open Set Filter MeasureTheory KWTargetPerturbation KWMW268 KWMW272
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodSeparation (Space)
open CubeOrthogonality1160 (Q Q_eq)
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

private noncomputable abbrev Eprod :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm

private theorem assemble (z : ℝ × Space) : Eprod z=pt z.2 z.1 := Fin.insertNth_last' _ _

theorem integral_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (W : Point→E) (hw : ContinuousOn W Slab) {s t : ℝ}
    (hs : 0<s) (hst : s≤t) (ht : t<4) :
    (∫ p in ClosedBox k s t,W p)=∫ y in s..t,∫ x in Q (a k),W (pt x y) := by
  let B : Set Space := Icc (fun _ => -a k) (fun _ => a k)
  have eb : Q (a k) =ᵐ[volume] B := by rw [Q_eq,volume_pi];exact Measure.univ_pi_Ioo_ae_eq_Icc
  have pre : Eprod ⁻¹' ClosedBox k s t=Icc s t ×ˢ B := by
    ext z
    rw [mem_preimage,assemble]
    constructor
    · intro h
      refine ⟨⟨h.1 3,h.2 3⟩,⟨fun j => ?_,fun j => ?_⟩⟩
      · simpa only [low_front,pt,Fin.snoc_castSucc] using h.1 j.castSucc
      · simpa only [high_front,pt,Fin.snoc_castSucc] using h.2 j.castSucc
    · rintro ⟨h1,h2⟩
      refine ⟨fun i => Fin.lastCases h1.1 (fun j => ?_) i,fun i => Fin.lastCases h1.2 (fun j => ?_) i⟩
      · simpa only [low_front,pt,Fin.snoc_castSucc] using h2.1 j
      · simpa only [high_front,pt,Fin.snoc_castSucc] using h2.2 j
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have hi := (hm.integrableOn_comp_preimage Eprod.measurableEmbedding).mpr
    ((hw.mono (box_slab (k:=k) hs ht)).integrableOn_compact (isCompact_Icc (a:=low k s) (b:=high k t)))
  rw [pre] at hi
  rw [←hm.setIntegral_preimage_emb Eprod.measurableEmbedding W (ClosedBox k s t),pre]
  change (∫ z in Icc s t ×ˢ B, W (Eprod z) ∂(volume.prod volume))=_
  rw [setIntegral_prod (fun z => W (Eprod z)) hi,intervalIntegral.integral_of_le hst]
  simp only [assemble,←setIntegral_congr_set eb,integral_Icc_eq_integral_Ioc]

end Input3EnergyDivergence
