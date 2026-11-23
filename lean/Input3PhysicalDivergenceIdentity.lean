import Input3PhysicalFluxBox
open MeasureTheory Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545
open Input3PhysicalKernel (pt)
open Input3AllPeriodSeparation (Space)
open CubeOrthogonality1160 (Q)
set_option autoImplicit false
noncomputable section
namespace Input3EnergyDivergence

/-- A periodic flux can have individually discontinuous derivative rows. A
continuous representative of their sum suffices for the exact two-face identity. -/
theorem box_flux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : ℕ) (F : Fin 4→Point→E) (hf : ∀ i, DifferentiableOn ℝ (F i) Slab)
    (hp : ∀ (j : Fin 3) (p : Point), p∈Slab → F j.castSucc (p+Pi.single j.castSucc (2*a k))=F j.castSucc p)
    (W : Point→E) (hw : ContinuousOn W Slab)
    (he : ∀ p∈Q0box k, ∑ i, fderiv ℝ (F i) p (Pi.single i 1)=W p)
    {s t : ℝ} (hs : 0<s) (hst : s≤t) (ht : t<4) :
    (∫ p in ClosedBox k s t,W p) =
      (∫ x in Q (a k),F 3 (pt x t)) - ∫ x in Q (a k),F 3 (pt x s) := by
  let D := fun p : Point => ∑ i : Fin 4, fderiv ℝ (F i) p (Pi.single i 1)
  have hb := box_slab (k:=k) hs ht
  have ae : D =ᵐ[volume.restrict (ClosedBox k s t)] W := by
    rw [←Measure.restrict_congr_set (open_ae k s t)]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_Ioo))] with p hm
    exact he p (open_chart hs ht hm)
  have hi := ((hw.mono hb).integrableOn_compact isCompact_Icc).congr ae.symm
  have H := integral_divergence_of_hasFDerivWithinAt_off_countable' (n:=3) (low k s) (high k t)
    (corners k hst) F (fun i p => fderiv ℝ (F i) p) ∅ countable_empty
    (fun i => (hf i).continuousOn.mono hb)
    (fun p hx i => ((hf i p (open_chart hs ht hx.1).2).differentiableAt
      (Slab_open.mem_nhds (open_chart hs ht hx.1).2)).hasFDerivAt) hi
  change (∫ p in ClosedBox k s t,D p)=_ at H
  rw [integral_congr_ae ae] at H
  rw [H,Finset.sum_eq_single (Fin.last 3)]
  · have e := face_box k s t
    simp only [high_last,low_last,Fin.insertNth_last',pt,←setIntegral_congr_set e]
    rfl
  · intro i _ hin
    obtain ⟨j,rfl⟩ := Fin.eq_castSucc_of_ne_last hin
    apply sub_eq_zero.mpr
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    have hm := hb (face_mem hst j.castSucc hx)
    rw [low_front] at hm
    simp only [high_front,low_front]
    rw [opposite]
    exact hp j _ hm
  · simp

end Input3EnergyDivergence
