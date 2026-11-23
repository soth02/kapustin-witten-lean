import PlanVV267
import Htail267

/-!
Controls for job static-sza-planvv-bridge-lean-267.
* C1: the consumer conjunct `∃ U, PlanVVKernel (Carrier μX) U` of `hseamE` (HtailSeam258.lean:117) from
  `planVV_of_scalar_coord`, and the hseamE binder built from it plus a forall-U seam (251 form), fed to
  `sza_of_d7_seam258`.
* C3b: a nonzero element of `Lp ℂ 2 volume` (the indicator of `[0,1]`).
-/

set_option autoImplicit false

noncomputable section

namespace KWPlanVV267Controls

/-- C1: the PlanVVKernel conjunct of hseamE, at the consumer carrier `Carrier μX`. -/
theorem c1_kernel_exists {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    [TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) (hK : KWPlanVV267.CoordUnitary (KWSzaHtail258.Carrier μX)) :
    ∃ U, KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U :=
  KWPlanVV267.planVV_of_scalar_coord (KWSzaHtail258.Carrier μX) hC hK

/-- C1 (binder form): hseamE of `sza_of_d7_seam258` from `planVV_of_scalar_coord` and a forall-U seam
(the 251 `hseam` form, a residual of this unit, not discharged here). -/
theorem c1_hseamE {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    [TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier μX)]
    (hC : KWSzaD7251.PlanVV ℂ) (hK : KWPlanVV267.CoordUnitary (KWSzaHtail258.Carrier μX))
    {F : Type*} (orth : F → Prop) (rep : F → MeasureTheory.Lp (KWSzaHtail258.Carrier μX) 2
      (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : F → ℝ → KWSzaHtail258.Carrier μX)
    (hseamU : ∀ f, orth f → ∀ U, KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U →
      fhat f =ᵐ[MeasureTheory.volume] (U (rep f) : ℝ → KWSzaHtail258.Carrier μX)) :
    ∀ f, orth f → ∃ U, KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U ∧
      fhat f =ᵐ[MeasureTheory.volume] (U (rep f) : ℝ → KWSzaHtail258.Carrier μX) := by
  intro f hf
  obtain ⟨U, hU⟩ := c1_kernel_exists μX hC hK
  exact ⟨U, hU, hseamU f hf U hU⟩

/-- C1 (consumer application): `StaticZeroAnnihilator` through `sza_of_d7_seam258` with hseamE supplied by
`c1_hseamE`; every other binder is forwarded unchanged. -/
theorem c1_sza (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    [TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier μX)]
    {T H : KWSzaHtail258.Carrier μX →ₗ.[ℂ] KWSzaHtail258.Carrier μX} (hTH : T ≤ H)
    (hT : Dense (T.domain : Set (KWSzaHtail258.Carrier μX))) (hSA : IsSelfAdjoint H)
    (hdom : H.domain = (LinearPMap.adjoint T).domain)
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 μX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ))
    (fhat : KWA3OutputL2.OutputL2 → ℝ → KWSzaHtail258.Carrier μX) (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → MeasureTheory.volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : (LinearPMap.adjoint T).domain, (x : KWSzaHtail258.Carrier μX) = fhat f ξ ∧
        LinearPMap.adjoint T x = (Complex.I * (ξ : ℂ)) • (x : KWSzaHtail258.Carrier μX))
    (hC : KWSzaD7251.PlanVV ℂ) (hK : KWPlanVV267.CoordUnitary (KWSzaHtail258.Carrier μX))
    (hseamU : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ U,
      KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U →
      fhat f =ᵐ[MeasureTheory.volume] (U (KWSzaHtail258.repOf μX J f) : ℝ → KWSzaHtail258.Carrier μX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWSzaHtail258.sza_of_d7_seam258 d hs μX hTH hT hSA hdom J fhat N hN hx
    (c1_hseamE μX hC hK _ (KWSzaHtail258.repOf μX J) fhat hseamU)

/-- C3b: a nonzero element of `L²(ℝ;ℂ)`: the indicator of `[0,1]` has norm `1`. -/
theorem c3_nonzero_Lp :
    MeasureTheory.indicatorConstLp 2 (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) 1))
      (by simp : (MeasureTheory.volume : MeasureTheory.Measure ℝ) (Set.Icc 0 1) ≠ ⊤) (1 : ℂ) ≠ 0 := by
  intro h
  have hn := congrArg norm h
  rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)] at hn
  simp at hn

end KWPlanVV267Controls
