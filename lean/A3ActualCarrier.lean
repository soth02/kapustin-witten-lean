import A3CoreApproximation

noncomputable section
namespace KWA3ActualCarrier
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWA3SmoothEnergyRepresentative KWA3CutoffBounds KWA3CoreApproximation
open KWA3EnergyCarrier KWCoreEnergyFinite MeasureTheory Set Filter
open scoped Topology ENNReal

def actualJetRepresentative (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) : JetL2 :=
  (unweighted_energyJet_memLp u hu hf).toLp (energyJet 0 u)

theorem actualJet_represents (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    Represents 0 u (actualJetRepresentative u hu hf) :=
  (unweighted_energyJet_memLp u hu hf).coeFn_toLp

theorem cutoff_representatives_tendsto (u : Correction) (hu : SmoothCorrection u)
    (hf : FiniteEnergy u) :
    Tendsto (fun n => coreRepresentative 0 (cutField u n) (cutField_core u hu n))
      atTop (𝓝 (actualJetRepresentative u hu hf)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n => energyJet 0 (cutField u n))
    (fun n => KWCoreEnergyFinite.energyJet_memLp 0 _ (cutField_core u hu n))
    (energyJet 0 u) (unweighted_energyJet_memLp u hu hf)).mpr
  exact jetError_eLpNorm_zero u hu hf

/-- Membership in the actual original closure is proved by the explicit
cutoff sequence, rather than added as a realization assumption. -/
theorem actualJet_mem_carrier (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    actualJetRepresentative u hu hf ∈ EnergyCarrier 0 := by
  apply mem_closure_of_tendsto (cutoff_representatives_tendsto u hu hf)
  exact Filter.Eventually.of_forall (fun n =>
    ⟨cutField u n,cutField_core u hu n,coreRepresentative_represents 0 _ _⟩)

def actualCarrier (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) : EnergyCarrier 0 :=
  ⟨actualJetRepresentative u hu hf,actualJet_mem_carrier u hu hf⟩

theorem actualCarrier_represents (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    Represents 0 u (actualCarrier u hu hf).val := actualJet_represents u hu hf

theorem cutoff_coreElements_tendsto (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    Tendsto (fun n => coreElement 0 (cutField u n) (cutField_core u hu n))
      atTop (𝓝 (actualCarrier u hu hf)) := by
  apply tendsto_subtype_rng.mpr
  exact cutoff_representatives_tendsto u hu hf

theorem actualCarrier_enorm (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    ‖actualCarrier u hu hf‖ₑ=energy u := by
  change ‖(unweighted_energyJet_memLp u hu hf).toLp (energyJet 0 u)‖ₑ=_
  rw [Lp.enorm_toLp,energyJet_L2_energy,weightedEnergy,KWA3NormIntegrals.weightedCorrection_zero]

end KWA3ActualCarrier
