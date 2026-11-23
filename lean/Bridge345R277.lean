import JPrime345R277
import Seam267

/-! (c) via the accepted consumer adapter `KWRehome267.rv_hannihilator_of_seam258`
(ReviewSeam258R.lean:18, accepted in 258 REVIEW.md:29) at `J'`, with `hseamE` supplied by
291 `hseamE_fhatL` (through `KWJPrime345.hseamE_Jp`). -/

set_option autoImplicit false

noncomputable section

namespace KWJPrime345Bridge

open MeasureTheory KWSzaHtail258 KWJPrime345

theorem hannihilator_Jp_rv (d : KWTargetApproximation.Data) (hC : KWSzaD7251.PlanVV ℂ)
    [TopologicalSpace.SeparableSpace (Carrier KWSeamm280.muX)]
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      volume (N f) = 0)
    (hx : ∀ hs : KWMinimumTarget.ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      ∀ ξ : ℝ, ξ ∉ N f → ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) = KWJoin291.fhatL KWSeamm280.muX hC Jp f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    ∀ _hd : KWTargetApproximation.ValidData d, ∀ hs : KWMinimumTarget.ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWRehome267.rv_hannihilator_of_seam258 d KWSeamm280.muX hTH hT hSA hdom Jp
    (KWJoin291.fhatL KWSeamm280.muX hC Jp) N hN hx
    (fun hs => hseamE_Jp hC (KWSzaD7251.StaticOrth d hs.1))

end KWJPrime345Bridge
