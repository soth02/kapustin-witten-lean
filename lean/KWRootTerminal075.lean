import E3WeakGrad186
import Input1Integration195
set_option autoImplicit false
open MeasureTheory Filter
namespace KWRootTerminal075
theorem zero_weakGrad_slot
    (X : KWE3JetCarrier121.E3) (c : KWRegularityImports.Slot)
    (h0 : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      KWE3JetCarrier121.realize X z c = 0) :
    KWE3WeakForm122.WeakGrad KWA3SliceCore.spatialH
      (fun z => KWE3JetCarrier121.realize X z c) (fun _ _ => 0) := by
  refine ⟨(KWE3WeakGrad186.E3_weakGrad X c).1, fun _ => locallyIntegrableOn_zero, ?_⟩
  intro φ hφ i
  have hoff : ∀ z, z ∉ KWA3SliceCore.spatialH →
      KWE3JetCarrier121.realize X z c * KWA3StaticSlices.spatialCoordDeriv φ z i = 0 := by
    intro z hz
    rw [KWE3WeakGrad186.dtest_zero_off φ hφ i z hz, mul_zero]
  rw [KWE3WeakGrad186.integral_eq_sm _ hoff]
  have hae : (fun z => KWE3JetCarrier121.realize X z c *
      KWA3StaticSlices.spatialCoordDeriv φ z i) =ᵐ[KWA3SliceMeasure.spatialMeasure] fun _ => 0 := by
    filter_upwards [h0] with z hz
    rw [hz, zero_mul]
  rw [integral_congr_ae hae]
  simp
theorem slot_deriv_zero
    (X : KWE3JetCarrier121.E3) (c : KWRegularityImports.Slot)
    (h0 : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      KWE3JetCarrier121.realize X z c = 0) :
    ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure, ∀ j : Fin 3,
      (X : KWCSliceJets.SliceJetL2) z (j.succ, c) = 0 := by
  rw [ae_all_iff]
  intro j
  exact KWE3WeakForm122.weakGrad_unique KWA3SliceCore.spatialH KWE3WeakGrad186.spatialH_isOpen _ _ _
    (KWE3WeakGrad186.E3_weakGrad X c) (zero_weakGrad_slot X c h0) j
theorem slot_hardy_zero
    (X : KWE3JetCarrier121.E3) (c : KWRegularityImports.Slot)
    (h0 : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      KWE3JetCarrier121.realize X z c = 0) :
    ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      (X : KWCSliceJets.SliceJetL2) z (0, c) = 0 := by
  have hH : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure, z ∈ KWA3SliceCore.spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  filter_upwards [h0, KWE3WeakGrad186.realize_comp_ae X c, hH] with z hz hr hzH
  have hy : z 2 ≠ 0 := ne_of_gt hzH
  have h1 : z 2 * (X : KWCSliceJets.SliceJetL2) z (0, c) = 0 := by
    rw [← hr]; exact hz
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hy
  · exact h
theorem realize_injective
    (X : KWE3JetCarrier121.E3)
    (h0 : KWE3JetCarrier121.realize X =ᵐ[KWA3SliceMeasure.spatialMeasure] 0) :
    X = 0 := by
  have hc : ∀ c : KWRegularityImports.Slot, ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      KWE3JetCarrier121.realize X z c = 0 := by
    intro c
    filter_upwards [h0] with z hz
    rw [hz]; rfl
  have hall : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure,
      ∀ a : Fin 4 × KWRegularityImports.Slot, (X : KWCSliceJets.SliceJetL2) z a = 0 := by
    have hd : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure, ∀ c : KWRegularityImports.Slot,
        ∀ j : Fin 3, (X : KWCSliceJets.SliceJetL2) z (j.succ, c) = 0 :=
      ae_all_iff.mpr fun c => slot_deriv_zero X c (hc c)
    have hh : ∀ᵐ z ∂KWA3SliceMeasure.spatialMeasure, ∀ c : KWRegularityImports.Slot,
        (X : KWCSliceJets.SliceJetL2) z (0, c) = 0 :=
      ae_all_iff.mpr fun c => slot_hardy_zero X c (hc c)
    filter_upwards [hd, hh] with z hzd hzh
    rintro ⟨i, c⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hzh c
    · exact hzd c j
  have hL : (X : KWCSliceJets.SliceJetL2) = 0 := by
    refine Lp.ext ?_
    filter_upwards [hall, Lp.coeFn_zero KWCSliceJets.SliceJetValue 2
      KWA3SliceMeasure.spatialMeasure] with z hz hz0
    rw [hz0]
    ext a
    exact hz a
  exact Subtype.ext hL
theorem hROOT_of_ker_real (d : KWTargetApproximation.Data)
    (hK : ∀ (_hd : KWTargetApproximation.ValidData d)
      (_hs : KWMinimumTarget.ScalarData d) (C : ℝ)
      (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C)
      (X : KWE3JetCarrier121.E3),
      KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
        KWE3JetCarrier121.realize X =ᵐ[KWA3SliceMeasure.spatialMeasure] 0) :
    ∀ _hd : KWTargetApproximation.ValidData d, KWMinimumTarget.ScalarData d →
      ∀ (C : ℝ) (hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
        LinearMap.ker (KWCoreLowerBoundTyped161.Hact d C hB) = ⊥ := by
  intro hd hs C hB
  rw [eq_bot_iff]
  intro X hX
  rw [LinearMap.mem_ker] at hX
  rw [Submodule.mem_bot]
  exact realize_injective X (hK hd hs C hB X hX)
end KWRootTerminal075
