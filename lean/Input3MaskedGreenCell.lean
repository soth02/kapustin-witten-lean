import Input3MaskedGreenProduct
import Input3MaskedGreenRows
open Set Filter MeasureTheory CubeOrthogonality1160 Input3AllPeriodSeparation
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open GmOffDiagSym159 Input3SeparatedKernel
open Input3PhysicalKernel (pt pt_height)
open Input3ForcedFlux (forcingModes)
open Input3AllPeriod (branch)
open scoped Matrix Interval Topology
set_option autoImplicit false
noncomputable section
namespace Input3MaskedGreen

def truncated (b : ℝ) : Set Point := Q0box 0 ∩ {p | p 3<b}

theorem physical_integral (S : Finset Label) (m : Label→ℂ) (B : Label→M24) {G : Point→St}
    (hi : IntegrableOn G (Q0box 0)) {y b : ℝ} (hy : 0<y) (hyb : y≤b) (hb : b<4)
    (x : Space) (i : Fin 24) :
    (∫ p in truncated b, physical S m B G y x i p)=∫ s in (0:ℝ)..b,leftInner S m B G y s x i := by
  let E := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have he (z : ℝ×Space) : E z=pt z.2 z.1 := Fin.insertNth_last' .. 
  have hp (z : Space) (s : ℝ) : pt z s∈Q0box 0 ↔ z∈Q 3 ∧ s∈Ioo 0 4 := by
    simp only [Q0box,pt_height,pt,Fin.snoc_castSucc,Q,mem_setOf_eq,(show a 0=3 by norm_num [a])];rfl
  have pre : E ⁻¹' truncated b=Ioo (0:ℝ) b ×ˢ Q 3 := by
    ext z
    change E z∈Q0box 0 ∧ E z 3<b ↔ z.1∈Ioo 0 b ∧ z.2∈Q 3
    rw [he,hp,pt_height]
    exact ⟨fun h => ⟨⟨h.1.2.1,h.2⟩,h.1.1⟩,fun h => ⟨⟨h.2,⟨h.1.1,h.1.2.trans hb⟩⟩,h.1.2⟩⟩
  let W := physical S m B G y x i
  have hm := (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)).symm
  have ht : IntegrableOn W (truncated b) := (joint_integrable S m B hi ⟨hy,hyb.trans_lt hb⟩ x i).mono_set inter_subset_left
  have hI := (hm.integrableOn_comp_preimage E.measurableEmbedding).mpr ht
  rw [pre] at hI
  rw [←hm.setIntegral_preimage_emb E.measurableEmbedding W (truncated b),pre]
  change (∫ z in Ioo (0:ℝ) b ×ˢ Q 3, W (E z) ∂volume.prod volume)=_
  rw [setIntegral_prod (fun z => W (E z)) hI,intervalIntegral.integral_of_le (hy.le.trans hyb),integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  change (∫ z in Q 3, W (E (s,z)))=_
  simp_rw [he]
  unfold W physical leftInner innerSymbol
  simp_rw [pt_height]
  simp only [pt,Fin.snoc_castSucc]

theorem left_physical (S : Finset Label) (m : Label→ℂ) (B : Label→M24) (V G : Point→St)
    (hc : ContinuousOn G Slab) (hi : IntegrableOn G (Q0box 0))
    {y b : ℝ} (hy : 0<y) (hyb : y≤b) (hb : b<4)
    (hmode : ∀ n i, profile 0 V y n i =
      (∫ s in (0:ℝ)..y, (branch true 0 n y s).mulVec (forcingModes 0 n G s) i) +
      (∫ s in y..b, (branch false 0 n y s).mulVec (forcingModes 0 n G s) i))
    (x : Space) (i : Fin 24) :
    IntegrableOn (physical S m B G y x i) (Q0box 0) ∧
    (∑ n∈S, (m n*phase 3 n x)*(B n).mulVec (profile 0 V y n) i)=
      ∫ p in truncated b,physical S m B G y x i p := by
  exact ⟨joint_integrable S m B hi ⟨hy,hyb.trans_lt hb⟩ x i,
    (left_finite S m B V G hc hi hy hyb hb hmode x i).2.trans (physical_integral S m B hi hy hyb hb x i).symm⟩

end Input3MaskedGreen
