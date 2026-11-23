import HBound189
import Bridges171
import E3WeakGrad186

/-!
# CORE-INPUT1-INTEGRATION-Lean (job core-input1-integration-lean-195)

(a) `KWCoreLowerBoundBridges171.hcoercive_of_deep` and `minimum_kw_target_of_deep` with the
`hBound` binder discharged by `KWCoreHBound189.hBound_actual d`.
(b) `KWE3WeakGrad186.E3_rows_iff_weak` with its `hB` supplied by
`(KWCoreHBound189.hBound_actual d hd hs).choose_spec`.
No new analysis; all names fully qualified.
-/

set_option autoImplicit false
noncomputable section
namespace KWInput1Integration195
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3StaticCore KWA3EnergyCarrier KWA2CoreSobolev KWA3CoreCoerciveUniqueness
open KWA3StaticTimeSplit KWA3OutputL2 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWA3SliceEnergy KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetEnergy
open KWA3NormIntegrals KWA3CoreIBP KWCoreLowerBoundTyped161
open KWStaticKWAlgebra KWOperatorConjugation KWA3StaticTimeSplit KWPrincipalSymbol
open KWE3WeakForm122 KWE3WeakRows157 KWE3JetRows168 KWE3BoundOnRows176
open MeasureTheory Set Filter

/-- **(a1)** `hcoercive_of_deep` (Bridges171.lean:212-224) without `hBound`, discharged by
`KWCoreHBound189.hBound_actual` (HBound189.lean:90-97). Residuals: hSYM, hROOT, h088. -/
theorem hcoercive_of_deep_noBound (d : Data)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, ∃ C0 : ℝ, 0 < C0 ∧ CoreLowerBound d hs.1 0 C0 :=
  KWCoreLowerBoundBridges171.hcoercive_of_deep d (KWCoreHBound189.hBound_actual d) hSYM hROOT h088

/-- **(a2)** `minimum_kw_target_of_deep` (Bridges171.lean:227-238) without `hBound`. -/
theorem minimum_kw_target_of_deep_noBound (d : Data)
    (hSYM : ∀ _hd : ValidData d, ScalarData d → ∀ u : Correction, Core u → cross d u = 0)
    (hROOT : ∀ _hd : ValidData d, ScalarData d → ∀ (C : ℝ) (hB : BoundOn (Hpt d) C),
      LinearMap.ker (Hact d C hB) = ⊥)
    (h088 : ∀ (C : ℝ) (hB : BoundOn (Hpt d) C), LinearMap.ker (Hact d C hB) = ⊥ →
      ∃ c : ℝ, 0 ≤ c ∧ ∀ X : E3, ‖X‖ ≤ c * ‖Hact d C hB X‖)
    (hannihilator : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1)
    (hORD : ∀ nu : ℝ, KWA3OrdinaryCalculusImport.OrdinaryCalculus nu) : MinimumKWTarget d :=
  KWCoreLowerBoundBridges171.minimum_kw_target_of_deep d (KWCoreHBound189.hBound_actual d)
    hSYM hROOT h088 hannihilator hORD

/-- The constant chosen from `hBound_actual`. -/
def boundConst (d : Data) (hd : ValidData d) (hs : ScalarData d) : ℝ :=
  (KWCoreHBound189.hBound_actual d hd hs).choose

theorem boundConst_spec (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    BoundOn (Hpt d) (boundConst d hd hs) :=
  (KWCoreHBound189.hBound_actual d hd hs).choose_spec

/-- **(b)** `E3_rows_iff_weak` (E3WeakGrad186.lean:233) with `hB` supplied by
`(hBound_actual d hd hs).choose_spec`; no BoundOn hypothesis remains. -/
theorem E3_rows_iff_weak_actual (d : Data) (hd : ValidData d) (hs : ScalarData d) (X : E3)
    (G : Fin 2 → Fin 3 → SpatialPoint → Fields)
    (hG : ∀ s i k, WeakGrad spatialH (fun z => realize X z (s, i, k))
      (fun j z => G s j z i k)) :
    HA d (boundConst_spec d hd hs) X = 0 ↔
      ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
        ∫ z, KWE3WeakGrad186.weakRow d X G z (r, k) * φ z ∂spatialMeasure = 0 :=
  KWE3WeakGrad186.E3_rows_iff_weak d (boundConst d hd hs) (boundConst_spec d hd hs) X G hG

/-- **(b')** the jet-gradient form (E3WeakGrad186.lean:249), no hypothesis beyond data. -/
theorem E3_rows_iff_jetgrad_actual (d : Data) (hd : ValidData d) (hs : ScalarData d) (X : E3) :
    HA d (boundConst_spec d hd hs) X = 0 ↔
      ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
        ∫ z, KWE3WeakGrad186.weakRow d X
          (fun s j z i k => (X : SliceJetL2) z (j.succ, (s, i, k))) z (r, k) * φ z
          ∂spatialMeasure = 0 :=
  KWE3WeakGrad186.E3_rows_iff_jetgrad d (boundConst d hd hs) (boundConst_spec d hd hs) X

end KWInput1Integration195

#print axioms KWInput1Integration195.hcoercive_of_deep_noBound
#print axioms KWInput1Integration195.minimum_kw_target_of_deep_noBound
#print axioms KWInput1Integration195.boundConst_spec
#print axioms KWInput1Integration195.E3_rows_iff_weak_actual
#print axioms KWInput1Integration195.E3_rows_iff_jetgrad_actual
