import Input3WeightedPhysicalUniqueness

open Set KWTargetPerturbation KWFmu370 KWMW268 KWGraph545 KWXprimeU1
open Input3Shell Input3OneSidedAction Input3OneSidedRaw Input3FiniteForcing
open MWLitLprimePhysicalLinearMap772 (lphysSlab)
open Input3OriginalProjectors (Q)
set_option autoImplicit false
noncomputable section
namespace Input3WeightedUniqueness

theorem growth_of_chartBdd {μ : ℝ} {U : Point → St} (h : ChartBdd (fun p => (weight μ p)⁻¹ • U p)) :
    Growth 0 μ U := ⟨_,(bounds h).2.1⟩

/-- Any two original weighted representatives, even at different exponents, give the
same periodic solution throughout the slab if their Cartesian sources agree on the chart. -/
theorem section_compatibility {μ ν : ℝ} (hm : -1<μ) (hn : -1<ν) {U V : Point → St}
    (hU : ContDiffOn ℝ 1 U KWMW272.Slab) (hV : ContDiffOn ℝ 1 V KWMW272.Slab)
    (pU : PeriodicInterior 0 U) (pV : PeriodicInterior 0 V)
    (bU : ChartBdd (fun p => (weight μ p)⁻¹ • U p)) (bV : ChartBdd (fun p => (weight ν p)⁻¹ • V p))
    (tU : TraceBC U) (tV : TraceBC V) (hF : EqOn (lphysSlab U) (lphysSlab V) Q) : EqOn U V KWMW272.Slab :=
  physical_unique 0 hm hn U V hU hV pU pV (growth_of_chartBdd bU) (growth_of_chartBdd bV) tU tV hF

/-- The solved physical integral field for the prescribed raw datum simultaneously
agrees with every solution of that same datum satisfying any eligible growth rate. -/
theorem unique_physical_solution {μ : ℝ} (hm : -1<μ) (hm' : μ<1) :
    ∃ C : ℝ, 0≤C ∧ ∀ f : Point → St, ContinuousOn f KWMW272.Slab →
      PeriodicInterior 0 f → ChartBdd (normalized μ f) →
      ∃ U : Point → St, ContDiffOn ℝ 1 U KWMW272.Slab ∧ PeriodicInterior 0 U ∧ TraceBC U ∧
        EqOn (lphysSlab U) f KWMW272.Slab ∧
        (∀ i : Fin 5, EqOn (rawRow i f) (fieldSlots U i) Q ∧
          ChartBdd (fun p => (weight μ p)⁻¹ • fieldSlots U i p) ∧
          KWFprime255.NN (fun p => (weight μ p)⁻¹ • fieldSlots U i p)≤C*KWFprime255.NN (normalized μ f)) ∧
        ∀ ν : ℝ, -1<ν → ∀ V : Point→St, ContDiffOn ℝ 1 V KWMW272.Slab → PeriodicInterior 0 V →
          TraceBC V → Growth 0 ν V → EqOn (lphysSlab V) f Q → EqOn V U KWMW272.Slab := by
  obtain ⟨C,hC,H⟩ := physical_solution hm hm'
  refine ⟨C,hC,fun f hc hp hb => ?_⟩
  obtain ⟨U,hU,pU,tU,eU,rows⟩ := H f hc hp hb
  have bu : Growth 0 μ U := growth_of_chartBdd (rows 0).2.1
  exact ⟨U,hU,pU,tU,eU,rows,fun ν hn V hV pV tV bv eV =>
    physical_unique 0 hn hm V U hV hU pV pU bv bu tV tU
      (eV.trans ((eU.mono fun _ h => h.2).symm))⟩

end Input3WeightedUniqueness
