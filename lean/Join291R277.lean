import Seamm272
import S1278
import S5279

/-!
# STATIC-SZA-HSEAME-JOIN-Lean (job static-sza-hseame-join-lean-291)

The hseamE conjunct of `KWSzaHtail258.sza_of_d7_seam258` (HtailSeam258.lean:129-130) at the
carrier `Carrier muX` (Seamm280.lean:26), from exactly three named hypotheses:

* `hC : KWSzaD7251.PlanVV ℂ` (R-XF, written import);
* `hCur : KWSeamm280.CurryIso muX OutputValue` (280's named Prop; gives `J`);
* the instance `[SeparableSpace (Carrier muX)]` (244 S6, written).

`UL hC` is the kernel-clause unitary of `Carrier μX` (definite description: by
`KWPlanVVS5279.planVVKernel_unique` every kernel-clause unitary equals it). `fhatL` is
`f ↦ UL (repOf μX J f)`. `hseamE_iff` shows hseamE for a GIVEN `fhat` holds iff `fhat` agrees
a.e. with `fhatL` on the orthogonality set, so `fhatL` is forced, not chosen.
-/

set_option autoImplicit false

noncomputable section

namespace KWJoin291

open MeasureTheory KWSzaHtail258

variable {X : Type*} [MeasurableSpace X]

/-- The hseamE conjunct (HtailSeam258.lean:129-130, verbatim body) for a predicate `orth`. -/
def HseamE (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (orth : KWA3OutputL2.OutputL2 → Prop)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ] Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (fhat : KWA3OutputL2.OutputL2 → ℝ → Carrier μX) : Prop :=
  ∀ f, orth f → ∃ U, KWSzaD7251.PlanVVKernel (Carrier μX) U ∧
    fhat f =ᵐ[volume] (U (repOf μX J f) : ℝ → Carrier μX)

/-- Existence of a kernel-clause unitary on `Carrier μX` from `PlanVV ℂ` and separability (S1278). -/
theorem exists_UL (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) : ∃ U, KWSzaD7251.PlanVVKernel (Carrier μX) U :=
  KWS1278.planVV_of_scalar_separable (Carrier μX) hC

/-- `U_L`: the kernel-clause unitary on `Carrier μX` (unique by S5279). -/
def UL (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) :
    Lp (Carrier μX) 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp (Carrier μX) 2 (volume : Measure ℝ) :=
  Classical.choose (exists_UL μX hC)

theorem UL_spec (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) : KWSzaD7251.PlanVVKernel (Carrier μX) (UL μX hC) :=
  Classical.choose_spec (exists_UL μX hC)

/-- Definite description: every kernel-clause unitary on `Carrier μX` is `U_L`. -/
theorem eq_UL (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) (U : Lp (Carrier μX) 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ]
      Lp (Carrier μX) 2 (volume : Measure ℝ)) (hU : KWSzaD7251.PlanVVKernel (Carrier μX) U) :
    U = UL μX hC :=
  KWPlanVVS5279.planVVKernel_unique (Carrier μX) U (UL μX hC) hU (UL_spec μX hC)

/-- `fhat := U_L (Πᵀ J f + i0)` (the 225:33 seam), for a given `J`. -/
def fhatL (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ] Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (f : KWA3OutputL2.OutputL2) : ℝ → Carrier μX :=
  (UL μX hC (repOf μX J f) : ℝ → Carrier μX)

/-- hseamE holds for `fhatL`, for every `J` and every `orth`. -/
theorem hseamE_fhatL (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) (orth : KWA3OutputL2.OutputL2 → Prop)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ] Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ)) :
    HseamE μX orth J (fhatL μX hC J) :=
  fun _ _ => ⟨UL μX hC, UL_spec μX hC, Filter.EventuallyEq.rfl⟩

/-- hseamE for a given `fhat` is exactly a.e. agreement with `fhatL` on `orth` (uses S5 uniqueness). -/
theorem hseamE_iff (μX : Measure X) [TopologicalSpace.SeparableSpace (Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) (orth : KWA3OutputL2.OutputL2 → Prop)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ] Lp (Lp KWA3OutputL2.OutputValue 2 μX) 2 (volume : Measure ℝ))
    (fhat : KWA3OutputL2.OutputL2 → ℝ → Carrier μX) :
    HseamE μX orth J fhat ↔ ∀ f, orth f → fhat f =ᵐ[volume] fhatL μX hC J f := by
  constructor
  · intro h f hf
    obtain ⟨U, hU, hfU⟩ := h f hf
    rw [eq_UL μX hC U hU] at hfU
    exact hfU
  · intro h f hf
    exact ⟨UL μX hC, UL_spec μX hC, h f hf⟩

/-- `J` of 280 (`seamm_of_curry`), as a definite choice. -/
def J291 (hCur : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue) :
    KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ) :=
  Classical.choose (KWSeamm280.seamm_of_curry hCur)

theorem J291_fibre (hCur : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue)
    (f : KWA3OutputL2.OutputL2) : ∀ᵐ t ∂(volume : Measure ℝ),
      (((J291 hCur f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
          Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) :
          KWSeamm280.X3 → KWA3OutputL2.OutputValue) =ᵐ[KWSeamm280.muX]
        fun x => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x)) :=
  Classical.choose_spec (KWSeamm280.seamm_of_curry hCur) f

/-- **Main (i)**: `PlanVV ℂ → CurryIso muX → [SeparableSpace (Carrier muX)] →` the hseamE conjunct
at `Carrier muX`, with `J` = 280's SEAMM witness (fibre law included) and `fhat = U_L ∘ repOf muX J`;
and `fhat` is forced up to a.e. equality. -/
theorem hseamE_join (hC : KWSzaD7251.PlanVV ℂ)
    (hCur : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue)
    [TopologicalSpace.SeparableSpace (Carrier KWSeamm280.muX)]
    (orth : KWA3OutputL2.OutputL2 → Prop) :
    ∃ J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
        Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ),
      (∀ f : KWA3OutputL2.OutputL2, ∀ᵐ t ∂(volume : Measure ℝ),
        (((J f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
            Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) :
            KWSeamm280.X3 → KWA3OutputL2.OutputValue) =ᵐ[KWSeamm280.muX]
          fun x => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x))) ∧
      HseamE KWSeamm280.muX orth J (fhatL KWSeamm280.muX hC J) ∧
      ∀ fhat, HseamE KWSeamm280.muX orth J fhat ↔
        ∀ f, orth f → fhat f =ᵐ[volume] fhatL KWSeamm280.muX hC J f :=
  ⟨J291 hCur, J291_fibre hCur, hseamE_fhatL _ hC orth _, hseamE_iff _ hC orth _⟩

/-- Consumer: `sza_of_d7_seam258` at `Carrier muX` with `J := J291`, `fhat := fhatL`, hseamE
discharged; `hTH hT hSA hdom hN hx` are forwarded unchanged (hx stated at `fhatL`). -/
theorem sza_of_join (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    (hCur : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue)
    [TopologicalSpace.SeparableSpace (Carrier KWSeamm280.muX)]
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) = fhatL KWSeamm280.muX hC (J291 hCur) f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  sza_of_d7_seam258 d hs KWSeamm280.muX hTH hT hSA hdom (J291 hCur)
    (fhatL KWSeamm280.muX hC (J291 hCur)) N hN hx
    (hseamE_fhatL KWSeamm280.muX hC _ (J291 hCur))

/-- Consumer, any `J` (e.g. 270 R5's re-oriented `J'`): `sza_of_d7_seam258` at `Carrier muX` with
`fhat := fhatL`, hseamE discharged from `PlanVV ℂ` and separability alone. -/
theorem sza_of_join_anyJ (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (hC : KWSzaD7251.PlanVV ℂ)
    [TopologicalSpace.SeparableSpace (Carrier KWSeamm280.muX)]
    {T H : Carrier KWSeamm280.muX →ₗ.[ℂ] Carrier KWSeamm280.muX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (Carrier KWSeamm280.muX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
        Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ))
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : (LinearPMap.adjoint T).domain,
        (x : Carrier KWSeamm280.muX) = fhatL KWSeamm280.muX hC J f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : Carrier KWSeamm280.muX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  sza_of_d7_seam258 d hs KWSeamm280.muX hTH hT hSA hdom J
    (fhatL KWSeamm280.muX hC J) N hN hx (hseamE_fhatL KWSeamm280.muX hC _ J)

end KWJoin291
