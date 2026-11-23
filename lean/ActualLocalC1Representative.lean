import ActualLocalC1RepresentativeTransfer
import ActualPotentialHolder
import CompactHolderSource

/-! The actual weak KW field has a local C¹ representative. The second
source is built from the explicit first potential only on its plateau.
The original carrier continues to supply every weak equation. -/
noncomputable section
set_option autoImplicit false
namespace KWActualLocalC1Representative
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EnergyCarrier KWA3PhysicalWeakField KWA3EuclideanInteriorEntry KWA3WeakProduct
open KWLocalizedWeakSource KWWeakClifford KWActualPotentialIdentification KWActualContinuousRepresentative
open KWActualPotentialHolder KWCompactHolderSource KWWeakActualField
open MeasureTheory Set Filter
open scoped ContDiff Topology

/-- The same original physical field gains one classical derivative on
every interior neighborhood. This does not assert smoothness or a boundary
regularity theorem. No Hölder premise about the raw representative is used. -/
theorem actual_local_C1_representative
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X) (p : Point) (hp : p∈halfSpace) :
    ∃W : Set Point, IsOpen W ∧ p∈W ∧ W⊆halfSpace ∧
      ∃v : Correction, ContDiff ℝ 1 (correctionValue v) ∧
        correctionValue (physicalField d s nu X) =ᵐ[volume.restrict W] correctionValue v := by
  obtain ⟨chi,W,hchi,hWo,hWp,hWH,hplateau,_,_,hs⟩ :=
    actual_localized_source_data d s hg nu hnu X he p hp
  let v₁ := potentialRepresentative chi (approximation d s) (physicalField d s nu X)
  obtain ⟨A,M,hA,hM,hb,hh⟩ := potentialRepresentative_bounded_holder chi hchi
    (approximation d s) (physicalField d s nu X) hs
  have hv₁ : correctionValue (physicalField d s nu X) =ᵐ[volume.restrict W] correctionValue v₁ :=
    second_potential_represents_original_on_plateau d s nu hnu X he chi hchi
      (physicalField d s nu X) halfSpace KWA3SmoothCoreTools.halfSpace_open.measurableSet hchi.2.2
      Filter.EventuallyEq.rfl hs W hWo.measurableSet hplateau
  obtain ⟨psi,V,hpsi,hpsic,hpsiW,hVo,hVp,hVW,hplateau₂,_⟩ :=
    smooth_plateau_inside p W (hWo.mem_nhds hWp)
  have hpsiTest : scalarTest psi := ⟨hpsi,hpsic,hpsiW.trans hWH⟩
  have hsource := actual_localized_source_holder psi hpsiTest (approximation d s) v₁
    he.2.2.2.2.1 he.2.2.2.2.2.1 A M hA hM hb hh
  obtain ⟨hsc,hss,C,hC,hsh⟩ := hsource
  have hs8 : MemLp (localizedSource psi (approximation d s) v₁) 8 volume :=
    hsc.memLp_of_hasCompactSupport hss
  refine ⟨V,hVo,hVp,hVW.trans hWH,potentialRepresentative psi (approximation d s) v₁,?_,?_⟩
  · exact potentialRepresentative_C1_of_vector_source_holder psi hpsiTest
      (approximation d s) v₁ hsc C hC hsh
  · exact second_potential_represents_original_on_plateau d s nu hnu X he psi hpsiTest
      v₁ W hWo.measurableSet hpsiW hv₁ hs8 V hVo.measurableSet hplateau₂

end KWActualLocalC1Representative
