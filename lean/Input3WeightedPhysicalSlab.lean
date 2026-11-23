import Input3WeightedRawSolution
open KWTargetPerturbation KWXprimeU1 KWFmu370 KWOneSided419 KWFprime255 MWLitLprimeCLM775
open Input3PhysicalKernel Input3Shell Input3OneSidedAction Input3FiniteForcing MWLitLprimePhysicalLinearMap772 Set
open Input3OriginalProjectors (Q)
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

theorem agreement {f g : Point → St} (hf : ContinuousOn f KWMW272.Slab) (hg : ContinuousOn g KWMW272.Slab)
    (Pf : KWGraph545.PeriodicInterior 0 f) (Pg : KWGraph545.PeriodicInterior 0 g) (h : EqOn f g Q) :
    EqOn f g KWMW272.Slab := by
  let F := fun p => f p-g p
  have hp : KWGraph545.PeriodicInterior 0 F := by intro p hp j;dsimp only [F];rw [Pf p hp j,Pg p hp j]
  have H := KWFprimeBoxSlab265.boxToSlab_holds F (0:ℝ) (hf.sub hg) hp
    (fun p hp => by simp only [F,h hp,sub_self,norm_zero,le_refl])
  intro p hp
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (H p hp))

theorem readout_eq (U : Point → St) {p : Point} (hp : p∈KWMW272.Slab) :
    readout p (fun i => fieldSlots U i p)=lphysSlab U p := by
  unfold Input3FiniteForcing.readout lphysSlab
  simp only [fieldSlots,Fin.cons_zero,Fin.cons_succ,RhoD,inv_smul_smul₀ hp.1.ne']

/-- One set of weight-independent physical integral formulas gives a periodic
solution of the literal 772 PDE everywhere in the slab. Its five actual scaled
slots have the stated uniform bound through the entire original chart. -/
theorem physical_solution {μ : ℝ} (hm : -1<μ) (hm' : μ<1) :
    ∃ C : ℝ, 0≤C ∧ ∀ f : Point → St, ContinuousOn f KWMW272.Slab →
      KWGraph545.PeriodicInterior 0 f → ChartBdd (normalized μ f) →
      ∃ U : Point → St, ContDiffOn ℝ 1 U KWMW272.Slab ∧ KWGraph545.PeriodicInterior 0 U ∧ TraceBC U ∧
        EqOn (lphysSlab U) f KWMW272.Slab ∧
        ∀ i : Fin 5, EqOn (rawRow i f) (fieldSlots U i) Q ∧
          ChartBdd (fun p => (weight μ p)⁻¹ • fieldSlots U i p) ∧
          NN (fun p => (weight μ p)⁻¹ • fieldSlots U i p)≤C*NN (normalized μ f) := by
  obtain ⟨C,hC,HC⟩ := raw_c5 hm hm'
  refine ⟨C,hC,?_⟩
  intro f hc hPer hb
  obtain ⟨U,hU,hP,hT,hi,hF⟩ := solution hm hm' f hc hPer hb
  have hsl : EqOn (lphysSlab U) f Q := fun p hp => (readout_eq U hp.2).symm.trans (hF p hp)
  refine ⟨U,hU,hP,hT,agreement (lphysSlab_continuousOn hU) hc (lphysSlab_periodicInterior hP) hPer hsl,?_⟩
  intro i
  have H := (HC i f (normalized_cont hc) (normalized_periodic μ hPer) hb).2
  have he : EqOn (fun p => (weight μ p)⁻¹ • rawRow i f p) (fun p => (weight μ p)⁻¹ • fieldSlots U i p) Q :=
    fun p hp => congrArg ((weight μ p)⁻¹ • ·) (hi i p hp)
  exact ⟨fun p hp => hi i p hp,bdd_of_rho (bounds H.1).1 (KWXprimeU1.RhoBound_congr he (bounds H.1).2),
    (NN_congr he).symm.le.trans H.2⟩

end Input3OneSidedRaw