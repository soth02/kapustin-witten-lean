import A3ActualSourceHolderGeometry
import A3HolderWeight

noncomputable section
namespace KWA3ActualSourceHolderSlots
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWOrdinaryGeometryRegularity KWActualNormalizedSource KWActualSourceTransport
open KWActualLeadingSource KWActualRemainderJets KWOrdinaryFrameFields
open KWOrdinaryLeadingCancellation
open KWA3HolderSpace KWA3HolderWeight KWA3InitialHolderData
open KWA3ActualSourceHolderPolynomial KWA3ActualSourceHolderGeometry Set
open scoped ContDiff

theorem height_power_holder {Ω : Set Point} (hΩ : HeightPatch Ω)
    (a : ℝ) (ha : 0≤a) :
    WeightedHolderOn Ω 0 (1/3) (fun p=>(p 3)^a) := by
  obtain ⟨C,hC,h⟩ := scaledHolder_height_power hΩ a (1/3) ha (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  have he : normalizedField 0 (fun p:Point=>(p 3)^a)=(fun p:Point=>(p 3)^a) := by
    funext p
    simp [normalizedField]
  rwa [he]

/-- Eleven-slot assembly with literal functions. This is the finite
intermediate step; the actual supplier separately discharges each estimate
from I0, the scalar Schauder theorem and constructed geometry. -/
theorem normalized_input_holder (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (beta : ℝ) (hb : 0≤beta) (hb2 : beta<2) (s : Amplitude) (hg : ValidGeometry d s)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) (coefficients d s))
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K⊆ordinaryBoundary d)
    (eta : ℝ) (he : eta≤1)
    (hA : WeightedHolderOn (heightWindow K eta) 0 (1/3)
      (fun p=>heightWeight beta (p 3) • directionalJets d s (connectionCoefficients d s) p))
    (hB : WeightedHolderOn (heightWindow K eta) 0 (1/3) (leadingConnection d s))
    (hT : WeightedHolderOn (heightWindow K eta) 0 (1/3)
      (fun p=>triple (phaseC d p) (phaseS d p)))
    (ha : WeightedHolderOn (heightWindow K eta) (beta-1) (1/3) (connectionRemainder d s))
    (hh : WeightedHolderOn (heightWindow K eta) (beta-1) (1/3) (higgsRemainder d))
    (hHJ : WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (higgsRemainderJet d)) :
    WeightedHolderOn (heightWindow K eta) 0 (1/3) (normalizedInput d beta s) := by
  have hΩ := heightWindow_height K eta he
  have htau : WeightedHolderOn (heightWindow K eta) 0 (1/3) (fun p=>heightWeight beta (p 3)) :=
    height_power_holder hΩ (2-beta) (by linarith)
  have hy : WeightedHolderOn (heightWindow K eta) 0 (1/3) (fun p=>p 3) := by
    simpa only [Real.rpow_one] using height_power_holder hΩ 1 (by norm_num)
  have hz : WeightedHolderOn (heightWindow K eta) 0 (1/3)
      (fun p=>(p 3)^2/heightWeight beta (p 3)) := by
    apply weightedHolder_congr _ (height_power_holder hΩ beta hb)
    intro p hp
    exact (normalization_power beta (p 3) hp.2.1).2.symm
  obtain ⟨hC,hdiv⟩ := frame_structure_holder d s hc K hK eta he
  have scale_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : Point→E) (hf : WeightedHolderOn (heightWindow K eta) (beta-1) (1/3) f) :
      WeightedHolderOn (heightWindow K eta) 0 (1/3)
        (fun p=>(heightWeight beta (p 3)/p 3) • f p) := by
    apply weightedHolder_congr _ (holder_normalized hf)
    intro p hp
    change normalizedField (beta-1) f p = (heightWeight beta (p 3)/p 3) • f p
    rw [(normalization_power beta (p 3) hp.2.1).1]
    simp only [normalizedField,show -(beta-1)=1-beta by ring]
  have hdb := higgs_directional_holder d hd hs s hg K hK ho eta beta he hHJ
  have hdb' : WeightedHolderOn (heightWindow K eta) 0 (1/3)
      (fun p=>heightWeight beta (p 3) • directionalJets d s (higgsRemainder d) p) := by
    apply weightedHolder_congr _ (holder_normalized hdb)
    intro p hp
    simp only [normalizedField,heightWeight,show -(beta-2)=2-beta by ring]
  exact weightedHolder_prod htau (weightedHolder_prod hA (weightedHolder_prod hy
    (weightedHolder_prod hz (weightedHolder_prod hC (weightedHolder_prod hdiv
    (weightedHolder_prod hB (weightedHolder_prod hT (weightedHolder_prod (scale_first _ ha)
    (weightedHolder_prod (scale_first _ hh) hdb')))))))))

end KWA3ActualSourceHolderSlots


