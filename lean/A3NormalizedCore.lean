import A3EnergyCarrier
import A2WeightedCore

/-! Equality of the actual normalized core-jet carriers at all weights.
This changes the physical field by the weight. It is not the050 map that
preserves a physical field, and supplies no inverse or boundary theorem. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KWA3NormalizedCore
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA2CoreSobolev KWA2WeightedCore KWCoreEnergyFinite KWA3EnergyCarrier
open MeasureTheory Set

theorem weighted_zero (u:Correction) : weightedCorrection 0 u=u := by
  ext p i k <;> simp [weightedCorrection,weight]

/-- A core field vanishes outside the open half-space, so the totalized
weight at y=0 and y=-1 creates no exception to the inverse identity. -/
theorem core_weight_inverse (nu:ℝ) (u:Correction) (hu:Core u) :
    weightedCorrection nu (weightedCorrection (-nu) u)=u := by
  have hpw (p:Point) (hp:p∈halfSpace) :
      (weight nu (p 3))⁻¹*(weight (-nu) (p 3))⁻¹=1 := by
    have hy:0<p 3:=hp
    have hr:0<p 3/(1+p 3):=div_pos hy (by linarith)
    simp only [weight,Real.rpow_neg hr.le,inv_inv]
    exact inv_mul_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hr nu))
  have hout (p:Point) (hp:p∉halfSpace) : correctionValue u p=0 :=
    image_eq_zero_of_nmem_tsupport (fun h=>hp (hu.2.2 h))
  ext p i k
  · by_cases hp:p∈halfSpace
    · change (weight nu (p 3))⁻¹*((weight (-nu) (p 3))⁻¹*u.1 p i k)=_
      rw [←mul_assoc,hpw p hp,one_mul]
    · have hz:=congrArg (fun z:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields=>z.1 i k) (hout p hp)
      change u.1 p i k=0 at hz
      simp [weightedCorrection,hz]
  · by_cases hp:p∈halfSpace
    · change (weight nu (p 3))⁻¹*((weight (-nu) (p 3))⁻¹*u.2 p i k)=_
      rw [←mul_assoc,hpw p hp,one_mul]
    · have hz:=congrArg (fun z:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields=>z.2 i k) (hout p hp)
      change u.2 p i k=0 at hz
      simp [weightedCorrection,hz]

theorem normalized_jet (nu:ℝ) (u:Correction) (p:Point) :
    energyJet nu u p=energyJet 0 (weightedCorrection nu u) p := by
  simp only [energyJet,weighted_zero]

/-- Equality is of the literal sets of represented actual core jets,
not of a newly stipulated abstract model for the completion. -/
theorem core_jets_eq_zero (nu:ℝ) : coreJets nu=coreJets 0 := by
  ext X
  constructor
  · rintro ⟨u,hu,hX⟩
    refine ⟨weightedCorrection nu u,core_weighted nu u hu,?_⟩
    exact hX.trans (Filter.Eventually.of_forall (normalized_jet nu u))
  · rintro ⟨u,hu,hX⟩
    refine ⟨weightedCorrection (-nu) u,core_weighted (-nu) u hu,?_⟩
    apply hX.trans
    exact Filter.Eventually.of_forall (fun p=>by
      rw [normalized_jet nu,core_weight_inverse nu u hu])

theorem core_jets_eq (nu mu:ℝ) : coreJets nu=coreJets mu :=
  (core_jets_eq_zero nu).trans (core_jets_eq_zero mu).symm

theorem carrier_eq (nu mu:ℝ) : EnergyCarrier nu=EnergyCarrier mu := by
  unfold EnergyCarrier
  rw [core_jets_eq nu mu]

end KWA3NormalizedCore
