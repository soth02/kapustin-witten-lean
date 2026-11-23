import Htail267
import Bridges171

/-! Reviewer consumer seam: `sza_of_d7_seam258`, quantified over `ValidData d` / `ScalarData d`, fills the
literal `hannihilator` binder of `minimum_kw_target_of_deep` (Bridges171.lean:234-235) with no `hplan`/`htail`.
`hannihilator_of_d7` (ReviewSeam251) is NOT reused: it takes `hplan`, `rep`, the forall-U seam and `htail`. -/

set_option autoImplicit false

noncomputable section

namespace KWRehome267

open KWTargetPerturbation KWTargetApproximation KWMinimumTarget

open scoped LinearPMap

theorem rv_hannihilator_of_seam258 (d : Data)
    {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    [TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier μX)]
    {T H : KWSzaHtail258.Carrier μX →ₗ.[ℂ] KWSzaHtail258.Carrier μX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (KWSzaHtail258.Carrier μX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = T†.domain)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 μX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : KWA3OutputL2.OutputL2 → ℝ → KWSzaHtail258.Carrier μX) (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ hs : ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f → MeasureTheory.volume (N f) = 0)
    (hx : ∀ hs : ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : T†.domain, (x : KWSzaHtail258.Carrier μX) = fhat f ξ ∧
        T† x = (Complex.I * (ξ : ℂ)) • (x : KWSzaHtail258.Carrier μX))
    (hseamE : ∀ hs : ScalarData d, ∀ f, KWSzaD7251.StaticOrth d hs.1 f →
      ∃ U, KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U ∧
        fhat f =ᵐ[MeasureTheory.volume] (U (KWSzaHtail258.repOf μX J f) : ℝ → KWSzaHtail258.Carrier μX)) :
    ∀ _hd : ValidData d, ∀ hs : ScalarData d, KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  fun _ hs => KWSzaHtail258.sza_of_d7_seam258 d hs μX hTH hT hSA hdom J fhat N (hN hs) (hx hs) (hseamE hs)

-- binder check: the wrapper's conclusion is accepted at the literal consumer binder
set_option pp.fullNames true in
#check fun (d : Data) (h : ∀ _hd : ValidData d, ∀ hs : ScalarData d,
      KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1) =>
  KWCoreLowerBoundBridges171.minimum_kw_target_of_deep d (hannihilator := h)

end KWRehome267

#print axioms KWRehome267.rv_hannihilator_of_seam258
