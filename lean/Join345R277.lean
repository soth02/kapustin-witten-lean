import Bridge345R277
import Controls345R277
import Seam312R277

/-!
# STATIC-SZA-JPRIME-SEP-JOIN-Lean, repair attempt 2 (job static-sza-jprime-sep-join-r2-repair-lean-345)

Card (a): this module imports the owned rebuilds `Bridge345`/`Controls345`/`JPrime345` (the accepted
311 sources re-pointed to `CurryIso312`, namespace `KWJPrime345*` -> `KWJPrime345*`) together with
`Seam312`, on the single 290/312 SeparableMeasure provider. (b)/(c): the 311 exports with
`[SeparableSpace (Carrier muX)]` filled by `KWS6290.separableSpace_carrier_muX`. Started from the
reviewed 336 probe `Join336.lean`; only the namespaces and the (c) routes change.
-/

set_option autoImplicit false

noncomputable section

namespace KWJPrimeSep345

open MeasureTheory KWSzaHtail258 KWJPrime345

/-- (b) `sza_of_join_Jp` with `[SeparableSpace (Carrier muX)]` filled explicitly by the 290 instance. -/
theorem sza_of_join_Jp_sep (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) =
          @KWJoin291.fhatL _ _ KWSeamm280.muX KWS6290.separableSpace_carrier_muX hC Jp f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  @KWJPrime345.sza_of_join_Jp d hs hC KWS6290.separableSpace_carrier_muX T H
    hTH hT hSA hdom N hN hx

/-- (c) the 311 consumer row (`rv_hannihilator_of_seam258` via the rebuilt `Bridge345`), separability discharged. -/
theorem hannihilator_Jp_sep_rv (d : KWTargetApproximation.Data) (hC : KWSzaD7251.PlanVV ℂ)
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      volume (N f) = 0)
    (hx : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      ∀ ξ : ℝ, ξ ∉ N f → ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) =
          @KWJoin291.fhatL _ _ KWSeamm280.muX KWS6290.separableSpace_carrier_muX hC Jp f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  @KWJPrime345Bridge.hannihilator_Jp_rv d hC KWS6290.separableSpace_carrier_muX T H
    hTH hT hSA hdom N hN hx

/-- (c) own hs-indexed adapter at `J'` (311 `hannihilator_Jp`), separability discharged. -/
theorem hannihilator_Jp_sep (d : KWTargetApproximation.Data) (hC : KWSzaD7251.PlanVV ℂ)
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      volume (N f) = 0)
    (hx : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      ∀ ξ : ℝ, ξ ∉ N f → ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) =
          @KWJoin291.fhatL _ _ KWSeamm280.muX KWS6290.separableSpace_carrier_muX hC Jp f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  @KWJPrime345.hannihilator_Jp d hC KWS6290.separableSpace_carrier_muX T H
    hTH hT hSA hdom N hN hx

end KWJPrimeSep345
