import KerRealCompactCurrentIntegral890
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open KWStaticKWAlgebra KWPrincipalSymbol KWOperatorConjugation
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealTypeICompactGreenCompletion893
open KerRealCovariantSquareCompletion882

theorem literalH_zero_on (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (g : Field) (hg : ∀ z ∈ spatialH, g z = 0) :
    ∀ z ∈ spatialH, literalH d g z = 0 := by
  have hgs : ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH :=
    contDiffOn_const.congr hg
  intro z hz
  have heq : g =ᶠ[𝓝 z] 0 := by
    filter_upwards [KerRealNestedOperatorCompletion880.spatialH_open.mem_nhds hz] with q hq
    exact hg q hq
  have hd (j : Fin 3) (r : Fin 8) (k : Fin 3) :
      KerRealFirstOrderDictionary870.rowD
        (fun q => KerRealFirstOrderDictionary870.rowsOf (g q)) j z r k = 0 := by
    unfold KerRealFirstOrderDictionary870.rowD spatialCoordDeriv
    have hh : (fun s => KerRealFirstOrderDictionary870.rowsOf
        (g (Function.update z j s)) r k) =ᶠ[𝓝 (z j)] (fun _ => 0) := by
      have ht : ContinuousAt (fun s : ℝ => Function.update z j s) (z j) :=
        (continuous_const.update j continuous_id).continuousAt
      have ht' : Tendsto (fun s : ℝ => Function.update z j s) (𝓝 (z j)) (𝓝 z) := by
        simpa only [Function.update_eq_self] using ht.tendsto
      filter_upwards [ht'.eventually heq] with s hs
      simp [hs, KerRealFirstOrderDictionary870.rowsOf]
    simpa using hh.deriv_eq
  have H := KerRealNestedOperatorCompletion880.first_order_unconditional d g z
  have hr : KerRealFirstOrderDictionary870.rowsOf
      (KerRealFirstOrderDictionary870.literalH d g z) = 0 := by
    rw [H, hg z hz]
    have hd' : ∀ j, KerRealFirstOrderDictionary870.rowD
        (fun q => KerRealFirstOrderDictionary870.rowsOf (g q)) j z = 0 := by
      intro j; funext r k; exact hd j r k
    simp [hd', KerRealFirstOrderDictionary870.principal,
      KerRealFirstOrderDictionary870.pot, KerRealFirstOrderDictionary870.rowsOf,
      KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
      linearB, linearG, gaugeS, cov, hodge, bracket]
  apply PiLp.ext
  rintro ⟨t,i,k⟩
  have h := congrFun (congrFun hr (⟨4*t.val+i.val, by omega⟩ : Fin 8)) k
  fin_cases t <;> fin_cases i <;>
    simpa [KerRealFirstOrderDictionary870.rowsOf] using h

theorem kernel_nested_zero (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : Field) (hker : ∀ z ∈ spatialH, Hpt d (decode f) z = 0) :
    ∀ z ∈ spatialH, literalH d (literalH d f) z = 0 := by
  apply literalH_zero_on d hs
  intro z hz
  apply PiLp.ext
  intro c
  simp [literalH, outputAsField, hker z hz]

end KerRealTypeICompactGreenCompletion893
