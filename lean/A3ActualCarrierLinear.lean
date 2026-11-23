import A3ActualCarrier

noncomputable section
namespace KWA3ActualCarrierLinear
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWA3SmoothEnergyRepresentative KWA3EnergyCarrier KWA3ActualCarrier
open KWA3SmoothCoreTools KWCoreEnergyFinite MeasureTheory Set Filter
open scoped Topology ENNReal

theorem actual_jet_sub_ae (u v : Correction) (hu : SmoothCorrection u)
    (hv : SmoothCorrection v) :
    energyJet 0 (u-v) =ᵐ[halfSpaceMeasure] (fun p => energyJet 0 u p-energyJet 0 v p) := by
  filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
  exact energyJet_sub_on u v hu hv p hp

theorem finiteEnergy_sub (u v : Correction) (hu : SmoothCorrection u)
    (hv : SmoothCorrection v) (hfu : FiniteEnergy u) (hfv : FiniteEnergy v) :
    FiniteEnergy (u-v) := by
  have hm : MemLp (energyJet 0 (u-v)) 2 halfSpaceMeasure :=
    (memLp_congr_ae (actual_jet_sub_ae u v hu hv)).mpr
      ((unweighted_energyJet_memLp u hu hfu).sub (unweighted_energyJet_memLp v hv hfv))
  have h := hm.2
  simpa only [energyJet_L2_energy,weightedEnergy,KWA3NormIntegrals.weightedCorrection_zero,
    FiniteEnergy] using h

/-- Literal field subtraction agrees with subtraction in the original
energy carrier. Finiteness of the difference is derived above. -/
theorem actualCarrier_sub (u v : Correction) (hu : SmoothCorrection u)
    (hv : SmoothCorrection v) (hfu : FiniteEnergy u) (hfv : FiniteEnergy v) :
    actualCarrier (u-v) (smooth_sub u v hu hv) (finiteEnergy_sub u v hu hv hfu hfv) =
      actualCarrier u hu hfu-actualCarrier v hv hfv := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [actualCarrier_represents (u-v) (smooth_sub u v hu hv)
      (finiteEnergy_sub u v hu hv hfu hfv),
    actualCarrier_represents u hu hfu,actualCarrier_represents v hv hfv,
    Lp.coeFn_sub (actualCarrier u hu hfu).val (actualCarrier v hv hfv).val,
    actual_jet_sub_ae u v hu hv] with p hh hu' hv' hs hj
  change (actualCarrier (u-v) (smooth_sub u v hu hv)
    (finiteEnergy_sub u v hu hv hfu hfv)).val p =
      ((actualCarrier u hu hfu).val-(actualCarrier v hv hfv).val) p
  rw [hh,hs,Pi.sub_apply,hu',hv',hj]

theorem actualCarrier_norm (u : Correction) (hu : SmoothCorrection u) (hf : FiniteEnergy u) :
    ‖actualCarrier u hu hf‖ = (energy u).toReal := by
  rw [←actualCarrier_enorm u hu hf]
  simp only [enorm_eq_nnnorm,ENNReal.coe_toReal,coe_nnnorm]

theorem actualCarrier_norm_le (u : Correction) (hu : SmoothCorrection u)
    (hf : FiniteEnergy u) (r : ℝ) (hr : energy u ≤ ENNReal.ofReal r) :
    ‖actualCarrier u hu hf‖ ≤ max r 0 := by
  rw [actualCarrier_norm]
  simpa only [ENNReal.toReal_ofReal'] using ENNReal.toReal_mono (by simp) hr

end KWA3ActualCarrierLinear
