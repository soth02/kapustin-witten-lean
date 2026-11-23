import Input3OriginalFiniteForcing
import MWLitXprimeSlabUniformCauchy763

open Set KWTargetPerturbation KWXprimeU1 KWFmu370
open Input3OriginalProjectors (Q)
open MWLitXprimeUniformSlotLimit755 (slots sum_slots bdd_slots rho_of_NN_le)
set_option autoImplicit false
noncomputable section
namespace Input3FiniteForcing

noncomputable def fieldSlots (U : Point → St) : Fin 5 → Point → St := Fin.cons U (RhoD U)

theorem fieldSlots_chart {U : Point → St} (q : Xprime) (h : EqOn U (KWHmu396.Tq 0 0 q.val) Q)
    (j : Fin 5) : EqOn (fieldSlots U j) (slots q j) Q := by
  refine Fin.cases ?_ (fun i => ?_) j
  · simpa only [fieldSlots,slots,Fin.cons_zero] using h
  · simpa only [fieldSlots,slots,Fin.cons_succ] using KWXprimeCore292.RhoD_congr h i

theorem slot_bound (q : Xprime) (M : ℝ) (hq : ‖q‖≤M) (j : Fin 5) : KWFprime255.RhoBound M (slots q j) := by
  apply rho_of_NN_le ((norm_nonneg q).trans hq) (bdd_slots q j)
  have hsum : ∑ i : Fin 5, KWFprime255.NN (slots q i)≤M := by
    rw [sum_slots,← KWXprimeNorm295.norm_eq]; exact hq
  exact (Finset.single_le_sum (f:=fun k => KWFprime255.NN (slots q k))
    (fun k _ => KWXprimeX1358.NN_nonneg_raw (bdd_slots q k)) (Finset.mem_univ j)).trans hsum

theorem witness_data (q : Xprime) (M : ℝ) (hq : ‖q‖≤M) :
    ∃ U : Point → St, ContDiffOn ℝ 1 U KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 U ∧
      EqOn U (KWHmu396.Tq 0 0 q.val) Q ∧ TraceBC U ∧
      ∀ j, ContinuousOn (fieldSlots U j) KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 (fieldSlots U j) ∧
        KWFprime255.RhoBound M (fieldSlots U j) := by
  obtain ⟨U,hc,hp,he,_,htr⟩ := q.property
  refine ⟨U,hc,hp,he,htr,fun j => ⟨?_,?_,RhoBound_congr (fieldSlots_chart q he j).symm (slot_bound q M hq j)⟩⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [fieldSlots,Fin.cons_zero] using hc.continuousOn
    · simpa only [fieldSlots,Fin.cons_succ] using MWLitXprimeSlabUniformCauchy763.RhoD_continuousOn hc i
  · refine Fin.cases ?_ (fun i => ?_) j
    · simpa only [fieldSlots,Fin.cons_zero] using hp
    · simpa only [fieldSlots,Fin.cons_succ] using MWLitXprimeSlabUniformCauchy763.periodicInterior_RhoD hp i

end Input3FiniteForcing
