import Input3OriginalSlotBounds

open Set Filter KWTargetPerturbation KWXprimeU1 KWFmu370
open KWFprime255 (Fprime)
open Input3OriginalProjectors (Q)
open Input3ModeCommutation (Fchart output_ext)
open MWLitXprimeUniformSlotLimit755 (slots sum_slots bdd_slots rho_of_NN_le)
open MWLitLprimePhysicalLinearMap772 (Mop Jop B1op)
open MWLitLprimeCLM775 (Lprime)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

def readout (p : Point) (w : Fin 5 → St) := Jop (∑ i : Fin 4, Mop i ((p 3)⁻¹ • w i.succ)
  +(p 3)⁻¹ • B1op (w 0))

theorem continuous_readout (p : Point) : Continuous (readout p) := by
  apply Jop.toContinuousLinearMap.continuous.comp
  exact (continuous_finset_sum _ (fun i _ => (Mop i).toContinuousLinearMap.continuous.comp
    ((continuous_apply i.succ).const_smul _))).add
      ((B1op.toContinuousLinearMap.continuous.comp (continuous_apply 0)).const_smul _)

theorem original_readout (q : Xprime) {p : Point} (hp : p∈Q) :
    Fchart (Lprime q) p = readout p (fun j => slots q j p) := by
  rw [show Fchart (Lprime q) p = _ from MWLitLprimePhysicalLinearMap772.lphys_chart q p hp]
  unfold readout
  simp only [slots,Fin.cons_zero,Fin.cons_succ]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [MWLitXprimeLocalC1Identification760.fderiv_single _ i hp.2.1]

theorem member_from_limit (q : ℕ → Xprime) (M : ℝ) (hN : ∀ n, ‖q n‖≤M)
    (U : Point → St) (hc : ContDiffOn ℝ 1 U KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 U) (hT : TraceBC U)
    (hlim : ∀ j p, p∈Q → Tendsto (fun n => slots (q n) j p) atTop (𝓝 (fieldSlots U j p))) :
    ∃ v : Xprime, EqOn U (KWHmu396.Tq 0 0 v.val) Q ∧ ‖v‖≤M := by
  have hM := (norm_nonneg (q 0)).trans (hN 0)
  obtain ⟨hbb,hsum⟩ := KWXprimeX1358.x1_limit (fun n => slots (q n)) (fieldSlots U) M hM
    (fun n j => bdd_slots (q n) j) (fun n => by rw [sum_slots,←KWXprimeNorm295.norm_eq]; exact hN n) hlim
  have hb (j : Fin 5) : KWFprime255.RhoBound M (fieldSlots U j) :=
    rho_of_NN_le hM (hbb j) ((Finset.single_le_sum (f:=fun i => KWFprime255.NN (fieldSlots U i))
      (fun i _ => KWXprimeX1358.NN_nonneg_raw (hbb i)) (Finset.mem_univ j)).trans hsum)
  obtain ⟨v,hv,hm⟩ := KWX4Consumer368.candidate_for_X5 U hc hp hT ⟨M,hM,
    by simpa only [fieldSlots,Fin.cons_zero] using hb 0,
    fun i => by simpa only [fieldSlots,Fin.cons_succ] using hb i.succ⟩
  let r : Xprime := ⟨KWHmu396.mkH 0 0 v,hm⟩
  have he : EqOn U (KWHmu396.Tq 0 0 r.val) Q := by simpa only [r,KWHmu396.Tq_mk] using hv.symm
  refine ⟨r,he,?_⟩
  rw [KWXprimeNorm295.norm_eq,←sum_slots]
  exact (Finset.sum_congr rfl (fun i _ => KWFprime255.NN_congr (fieldSlots_chart r he i).symm)).le.trans hsum

theorem equation_from_limit (q : ℕ → Xprime) (v : Xprime) (f : Fprime)
    (hlim : ∀ j p, p∈Q → Tendsto (fun n => slots (q n) j p) atTop (𝓝 (slots v j p)))
    (hF : ∀ p∈Q, Tendsto (fun n => Fchart (Lprime (q n)) p) atTop (𝓝 (Fchart f p))) : Lprime v=f := by
  apply output_ext
  intro p hp
  have ht := (continuous_readout p).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr (fun j => hlim j p hp))
  rw [original_readout v hp]
  apply tendsto_nhds_unique ht
  simpa only [fun n => original_readout (q n) hp] using hF p hp

end Input3FiniteForcing
