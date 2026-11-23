import A3NormIntegrals
import A3SliceEnergy
import A3PrincipalCross
import A3PotentialCross

noncomputable section
namespace KWA3EnergyIdentity
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA2CoreSobolev KWA3StaticSlices KWA3SliceMeasure KWA3SliceEnergy
open KWA3StaticTimeSplit KWA3TransverseSymmetry KWA3PrincipalCross KWA3NormIntegrals
open KWA3OutputL2 KWA3StaticCore KWA1Operator MeasureTheory Filter
open KWA3PotentialCross
open scoped InnerProductSpace

theorem normalized_static_memLp (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    MemLp (fun p => pack (KWA3StaticTimeSplit.normalize (staticLinear d u p)))
      2 halfSpaceMeasure := by
  have h := normalizedMap.comp_memLp' (static_output_memLp d hs 0 u hu)
  simpa only [Function.comp_apply,weightedOutput_zero,normalizedMap_pack] using h

theorem transverse_memLp (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    MemLp (fun p => pack (transverseAt d u p)) 2 halfSpaceMeasure := by
  have h := (normalized_static_memLp d hs u hu).sub (packed_timeDerivative_memLp u hu)
  have he (p : Point) :
      pack (KWA3StaticTimeSplit.normalize (staticLinear d u p))-pack (timeDerivative u p)=
        pack (transverseAt d u p) := by
    rw [actual_static_time_split]
    ext i
    change timeDerivative u p i.1 i.2 + transverseAt d u p i.1 i.2 -
      timeDerivative u p i.1 i.2 = transverseAt d u p i.1 i.2
    ring
  change MemLp (fun p => pack (KWA3StaticTimeSplit.normalize (staticLinear d u p))-
    pack (timeDerivative u p)) 2 halfSpaceMeasure at h
  simpa only [he] using h

theorem transverse_density_integrable (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    Integrable (fun p => KWAlignedAugmentedSource.density (transverseAt d u p))
      halfSpaceMeasure := by
  have h := transverse_memLp d hs u hu
  simpa only [pack_norm_sq] using (memLp_two_iff_integrable_sq_norm h.1).mp h

theorem transverse_slice_integrable (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    Integrable (fun t : ℝ => ∫ z,
      KWAlignedAugmentedSource.density (transverse d (restrictCorrection u t) z)
        ∂spatialMeasure) := by
  have h := slice_integral_integrable _ (transverse_density_integrable d hs u hu)
  simpa only [transverseAt_restrict] using h

theorem transverse_cross_integrable (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    Integrable (fun p => pairing (timeDerivative u p) (transverseAt d u p))
      halfSpaceMeasure := by
  have ht := packed_timeDerivative_memLp u hu
  have hs' := transverse_memLp d hs u hu
  have h := L2.integrable_inner (𝕜 := ℝ) (ht.toLp _) (hs'.toLp _)
  apply h.congr
  filter_upwards [ht.coeFn_toLp,hs'.coeFn_toLp] with p hp hq
  rw [hp,hq,packed_inner]

theorem transverse_potential_principal (d : Data) (u : Correction) (p : Point) :
    transverseAt d u p=
      potential d (spatialPart p) (fieldValue (u.1 p) (u.2 p))+principalPart u p := by
  have h := actual_transverse_potential_split d (restrictCorrection u (p 0)) (spatialPart p)
  rw [←transverseAt_restrict,insertTime_spatialPart] at h
  simpa only [restrictCorrection,sliceJets_restrict,insertTime_spatialPart,principalPart] using h

theorem actual_cross_integral_zero (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    (∫ p, pairing (timeDerivative u p) (transverseAt d u p) ∂halfSpaceMeasure)=0 := by
  have he (p : Point) : pairing (timeDerivative u p) (transverseAt d u p)=
      crossIntegrand d u p+pairing (timeDerivative u p) (principalPart u p) := by
    rw [transverse_potential_principal]
    simp [crossIntegrand,pairing,mul_add,Finset.sum_add_distrib]
  simp_rw [he]
  rw [integral_add (potential_cross_integrable d hs u hu) (principal_cross_integrable u hu),
    potential_cross_zero d hs u hu,principal_cross_integral u hu,add_zero]

/-- Integral algebra before substitution of the independently proved actual
cross-term cancellation. Its temporary hypothesis is eliminated below. -/
theorem full_energy_identity_of_cross (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u)
    (hc : (∫ p, pairing (timeDerivative u p) (transverseAt d u p) ∂halfSpaceMeasure)=0) :
    (∫ p, KWAlignedAugmentedSource.density (staticLinear d u p) ∂halfSpaceMeasure)=
      (∫ p, timeDensity u p ∂halfSpaceMeasure)+
      ∫ p, KWAlignedAugmentedSource.density (transverseAt d u p) ∂halfSpaceMeasure := by
  have he (p : Point) : KWAlignedAugmentedSource.density (staticLinear d u p)=
      timeDensity u p+KWAlignedAugmentedSource.density (transverseAt d u p)+
        2*pairing (timeDerivative u p) (transverseAt d u p) := by
    rw [actual_static_density,density_add]
    rfl
  simp_rw [he]
  have ha : Integrable (fun p => timeDensity u p+
      KWAlignedAugmentedSource.density (transverseAt d u p)) halfSpaceMeasure :=
    (timeDensity_integrable u hu).add (transverse_density_integrable d hs u hu)
  rw [integral_add ha
      ((transverse_cross_integrable d hs u hu).const_mul 2),
    integral_add (timeDensity_integrable u hu) (transverse_density_integrable d hs u hu),
    integral_const_mul,hc]
  ring

/-- Full energy identity for the actual static eight-row operator. Its only
inputs are smoothness of the actual scalar background and compact-core membership. -/
theorem full_energy_identity (d : Data) (hs : ScalarSmooth d)
    (u : Correction) (hu : Core u) :
    (∫ p, KWAlignedAugmentedSource.density (staticLinear d u p) ∂halfSpaceMeasure)=
      (∫ p, timeDensity u p ∂halfSpaceMeasure)+
      ∫ p, KWAlignedAugmentedSource.density (transverseAt d u p) ∂halfSpaceMeasure :=
  full_energy_identity_of_cross d hs u hu (actual_cross_integral_zero d hs u hu)

end KWA3EnergyIdentity
