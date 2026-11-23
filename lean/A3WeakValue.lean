import A2EnergyL4
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
namespace KWA3WeakValue
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWA3EnergyCarrier KWCoreEnergyFinite KWA2EnergyL4 KWA2CoreL4
open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- The actual normalized weighted field, obtained from the existing L4 map.
This is not a smooth or unweighted physical representative. -/
def valueField (nu : ℝ) (X : EnergyCarrier nu) : Correction :=
  (fun p => (weightedValueMap nu X p).1, fun p => (weightedValueMap nu X p).2)

theorem valueField_value (nu : ℝ) (X : EnergyCarrier nu) :
    correctionValue (valueField nu X) = fun p => weightedValueMap nu X p := rfl

theorem valueField_memLp (nu : ℝ) (X : EnergyCarrier nu) :
    MemLp (correctionValue (valueField nu X)) 4 halfSpaceMeasure :=
  Lp.memLp (weightedValueMap nu X)

def stateCoefficient (V : State) (i : Slot) : ℝ :=
  if i.1 = 0 then V.1 i.2.1 i.2.2 else V.2 i.2.1 i.2.2

theorem stateCoefficient_continuous (i : Slot) : Continuous (fun V => stateCoefficient V i) := by
  unfold stateCoefficient
  split_ifs <;> fun_prop

theorem coefficient_value (u : Correction) (p : Point) (i : Slot) :
    coefficient u p i = stateCoefficient (correctionValue u p) i := rfl

/-- The Hardy slot and the value map represent the same field, proved on
the original carrier by two successive almost-everywhere subsequences. -/
theorem valueField_hardy (nu : ℝ) (X : EnergyCarrier nu) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ i : Slot,
      coefficient (valueField nu X) p i / p 3 = X.val p (0,i) := by
  obtain ⟨u,hu,ht⟩ := core_sequence nu X
  have hj := (carrierInclusion nu).continuous.continuousAt.tendsto.comp ht
  have hv := (weightedValueMap nu).continuous.continuousAt.tendsto.comp ht
  obtain ⟨a,ha,hja⟩ := (tendstoInMeasure_of_tendsto_Lp hj).exists_seq_tendsto_ae
  obtain ⟨b,hb,hvb⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hv.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂halfSpaceMeasure, ∀ n,
      coreRepresentative nu (u n) (hu n) p = energyJet nu (u n) p ∧
      weightedValueMap nu (coreElement nu (u n) (hu n)) p =
        correctionValue (weightedCorrection nu (u n)) p := by
    apply ae_all_iff.mpr
    intro n
    exact (coreRepresentative_represents nu (u n) (hu n)).and
      (weightedValueMap_represents nu (u n) (hu n))
  filter_upwards [hja,hvb,hall] with p hjp hvp hp
  intro i
  have hcl : Continuous (fun V : State => stateCoefficient V i / p 3) :=
    (stateCoefficient_continuous i).div_const (p 3)
  have hl := hcl.continuousAt.tendsto.comp hvp
  have hr := (continuous_apply (0,i)).continuousAt.tendsto.comp
    (hjp.comp hb.tendsto_atTop)
  have he : (fun n => stateCoefficient
      (weightedValueMap nu (coreElement nu (u (a (b n))) (hu (a (b n)))) p) i / p 3) =
      (fun n => coreRepresentative nu (u (a (b n))) (hu (a (b n))) p (0,i)) := by
    funext n
    rw [(hp (a (b n))).1,(hp (a (b n))).2,energyJet_hardy]
    rfl
  change Tendsto (fun n => stateCoefficient
      (weightedValueMap nu (coreElement nu (u (a (b n))) (hu (a (b n)))) p) i / p 3)
    atTop (𝓝 (coefficient (valueField nu X) p i / p 3)) at hl
  rw [he] at hl
  exact tendsto_nhds_unique hl hr

theorem valueField_hardy_mul (nu : ℝ) (X : EnergyCarrier nu) :
    ∀ᵐ p ∂halfSpaceMeasure, ∀ i : Slot,
      coefficient (valueField nu X) p i = p 3 * X.val p (0,i) := by
  have hopen : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  filter_upwards [valueField_hardy nu X,
    ae_restrict_mem hopen.measurableSet] with p hp hH
  intro i
  have hy : p 3 ≠ 0 := ne_of_gt (show 0 < p 3 from hH)
  exact (div_eq_iff hy).mp (hp i) |>.trans (mul_comm _ _)

/-- On an actual core field, the new representative is exactly its
normalized weighted field almost everywhere. -/
theorem valueField_core (nu : ℝ) (u : Correction) (hu : Core u) :
    correctionValue (valueField nu (coreElement nu u hu)) =ᵐ[halfSpaceMeasure]
      correctionValue (weightedCorrection nu u) :=
  weightedValueMap_represents nu u hu

end KWA3WeakValue
