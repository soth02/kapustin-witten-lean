import ActualFiniteJetPotential
import ActualFiniteJetSource
import ActualLocalC1Representative
import FiniteOrderRepresentativeAssembly

/-! One induction over all natural derivative orders for the ORIGINAL weak
KW field. Each stage constructs its source from the preceding representative
and transfers only source values; the original weak entry is retained. -/
noncomputable section
set_option autoImplicit false
namespace KWActualFiniteOrderBootstrap
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry KWA3SmoothCoreTools
open KWLocalizedWeakSource KWActualPotentialIdentification KWActualPotentialHolder
open KWActualLocalC1Representative KWActualFiniteJetPotential KWActualFiniteJetSource
open KWFiniteHolderJets KWFiniteOrderRepresentativeAssembly KWActualContinuousRepresentative
open KWA3LocalSmoothGluing MeasureTheory Set Filter
open scoped ContDiff Topology

def bootstrapExponent : ℕ → ℝ
  | 0 => 1/2
  | n+1 => bootstrapExponent n/2

theorem bootstrap_exponent_positive (n : ℕ) : 0<bootstrapExponent n := by
  induction n with
  | zero => norm_num [bootstrapExponent]
  | succ n ih => simpa only [bootstrapExponent] using half_pos ih

theorem bootstrap_exponent_lt_one (n : ℕ) : bootstrapExponent n<1 := by
  induction n with
  | zero => norm_num [bootstrapExponent]
  | succ n ih => simp only [bootstrapExponent]; linarith

/-- The finite-order conclusion is uniform in n as a theorem, not in its
local constants or neighborhood sizes. The exponent stays positive. -/
theorem actual_local_finite_jets (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (n : ℕ) (p : Point) (hp : p∈halfSpace) :
    ∃ U : Set Point, IsOpen U ∧ p∈U ∧ U⊆halfSpace ∧ ∃ v : Correction,
      FiniteHolderJets (bootstrapExponent n) n (correctionValue v) ∧
      correctionValue (physicalField d s nu X) =ᵐ[volume.restrict U] correctionValue v := by
  induction n with
  | zero =>
    obtain ⟨chi,U,hchi,hU,hpU,hUH,hplateau,_,_,hs⟩ :=
      actual_localized_source_data d s hg nu hnu X he p hp
    let v := potentialRepresentative chi (approximation d s) (physicalField d s nu X)
    have hv := potentialRepresentative_bounded_holder chi hchi
      (approximation d s) (physicalField d s nu X) hs
    have hc := KWActualPotentialHolder.potentialRepresentative_continuous chi hchi
      (approximation d s) (physicalField d s nu X) hs
    refine ⟨U,hU,hpU,hUH,v,⟨contDiff_zero.mpr hc,hv⟩,?_⟩
    exact second_potential_represents_original_on_plateau d s nu hnu X he chi hchi
      (physicalField d s nu X) halfSpace halfSpace_open.measurableSet hchi.2.2
      Filter.EventuallyEq.rfl hs U hU.measurableSet hplateau
  | succ n ih =>
    obtain ⟨U,hU,hpU,hUH,v,hv,hve⟩ := ih
    obtain ⟨chi,V,hchi,hcomp,hsupp,hV,hpV,hVU,hplateau,_⟩ :=
      smooth_plateau_inside p U (hU.mem_nhds hpU)
    have ht : scalarTest chi := ⟨hchi,hcomp,hsupp.trans hUH⟩
    have hj := localized_source_finite_jets (bootstrap_exponent_positive n).le
      (bootstrap_exponent_lt_one n).le n chi ht (approximation d s) v
      he.2.2.2.2.1 he.2.2.2.2.2.1 hv
    have hs8 : MemLp (localizedSource chi (approximation d s) v) 8 volume := by
      exact (jets_contDiff hj).continuous.memLp_of_hasCompactSupport
        (localizedSource_compact chi ht (approximation d s) v)
    refine ⟨V,hV,hpV,hVU.trans hUH,potentialRepresentative chi (approximation d s) v,?_,?_⟩
    · exact potentialRepresentative_finite_jet_gain (bootstrapExponent n)
        (bootstrap_exponent_positive n) (bootstrap_exponent_lt_one n) n chi ht
        (approximation d s) v hj
    · exact second_potential_represents_original_on_plateau d s nu hnu X he chi ht
        v U hU.measurableSet hsupp hve hs8 V hV.measurableSet hplateau

/-- The original local-smooth-representatives conclusion is now proved
from the actual weak entry, not from an assumed smoothing or gain clause. -/
theorem actual_local_smooth_representatives (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X) :
    LocalSmoothRepresentatives (physicalField d s nu X) := by
  obtain ⟨v,hv,hve⟩ := actual_global_continuous_representative d s hg nu hnu X he
  apply local_smooth_of_all_finite_orders (physicalField d s nu X) v hv hve
  intro n p hp
  obtain ⟨U,hU,hpU,hUH,w,hw,hwe⟩ := actual_local_finite_jets d s hg nu hnu X he n p hp
  exact ⟨U,hU,hpU,hUH,w,(jets_contDiff hw).contDiffOn,hwe⟩

end KWActualFiniteOrderBootstrap
