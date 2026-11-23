import Seamm272

/-! Controls for job static-sza-seamm-lean-280: C1 consumer seam, C2 compiled negation (normal
coordinate), M1 restriction-drop mutant of `eT_mp`, NV non-vacuity of `CurryIso`. -/

set_option autoImplicit false

noncomputable section

namespace KWSeamm280Controls

open MeasureTheory
open scoped LinearPMap

/-- The `J` chosen from `seamm_of_curry` (no consumer needs independence of the choice:
the 258 binder is universally quantified). -/
noncomputable def J280 (hC : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue) :
    KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  Classical.choose (KWSeamm280.seamm_of_curry hC)

/-- C1: the `J` term fills the `J` binder of `KWSzaHtail258.sza_of_d7_seam258` (HtailSeam258.lean:117,122-124). -/
theorem c1_seam (hC : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue)
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    [TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier KWSeamm280.muX)]
    {T H : KWSzaHtail258.Carrier KWSeamm280.muX →ₗ.[ℂ] KWSzaHtail258.Carrier KWSeamm280.muX}
    (hTH : T ≤ H) (hT : Dense (T.domain : Set (KWSzaHtail258.Carrier KWSeamm280.muX)))
    (hSA : IsSelfAdjoint H) (hdom : H.domain = T†.domain)
    (fhat : KWA3OutputL2.OutputL2 → ℝ → KWSzaHtail258.Carrier KWSeamm280.muX)
    (N : KWA3OutputL2.OutputL2 → Set ℝ)
    (hN : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → MeasureTheory.volume (N f) = 0)
    (hx : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∀ ξ : ℝ, ξ ∉ N f →
      ∃ x : T†.domain, (x : KWSzaHtail258.Carrier KWSeamm280.muX) = fhat f ξ ∧
        T† x = (Complex.I * (ξ : ℂ)) • (x : KWSzaHtail258.Carrier KWSeamm280.muX))
    (hseamE : ∀ f, KWSzaD7251.StaticOrth d hs.1 f → ∃ U,
      KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier KWSeamm280.muX) U ∧
      fhat f =ᵐ[MeasureTheory.volume]
        (U (KWSzaHtail258.repOf KWSeamm280.muX (J280 hC) f) : ℝ → KWSzaHtail258.Carrier KWSeamm280.muX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  KWSzaHtail258.sza_of_d7_seam258 d hs KWSeamm280.muX hTH hT hSA hdom (J280 hC) fhat N hN hx hseamE

theorem e3_fst (p : Fin 4 → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3 p).1 = p 3 := by
  rfl

theorem eT_snd2 (p : Fin 4 → ℝ) : (KWSeamm280.eT p).2 2 = p 3 := by
  rfl

theorem box_measurable (a b : ℝ) : MeasurableSet (Set.univ.pi (fun _ : Fin 3 => Set.Ioo a b)) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

/-- C2 (compiled negation): currying along the half-space normal coordinate `p 3`
(`piFinSuccAbove _ 3`) does NOT carry `halfSpaceMeasure` to `volume ⊗ μX`. Witness set
`(-1,0) × (0,1)³`: preimage measure 0 (the slab lies in `p 3 < 0`), product measure 1. -/
theorem c2_normal_not_mp :
    ¬ MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3)
      KWTargetEnergy.halfSpaceMeasure ((volume : Measure ℝ).prod KWSeamm280.muX) := by
  intro h
  have hS : MeasurableSet (Set.Ioo (-1 : ℝ) 0 ×ˢ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1)) :=
    measurableSet_Ioo.prod (box_measurable 0 1)
  have h1 := h.measure_preimage hS.nullMeasurableSet
  have hL : KWTargetEnergy.halfSpaceMeasure
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3) ⁻¹'
        (Set.Ioo (-1 : ℝ) 0 ×ˢ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1))) = 0 := by
    rw [KWTargetEnergy.halfSpaceMeasure,
      Measure.restrict_apply (hS.preimage (MeasurableEquiv.measurable _))]
    convert measure_empty (μ := (volume : Measure (Fin 4 → ℝ)))
    rw [Set.eq_empty_iff_forall_not_mem]
    rintro p ⟨hp, hq⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo] at hp
    have h3 := hp.1.2
    rw [e3_fst] at h3
    exact absurd hq (not_lt.mpr h3.le)
  have hsub : Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1) ⊆ {q : KWSeamm280.X3 | 0 < q 2} :=
    fun q hq => (hq 2 (Set.mem_univ _)).1
  have hR : ((volume : Measure ℝ).prod KWSeamm280.muX)
      (Set.Ioo (-1 : ℝ) 0 ×ˢ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (0 : ℝ) 1)) = 1 := by
    rw [Measure.prod_prod, KWSeamm280.muX, Measure.restrict_eq_self (μ := volume) hsub,
      Real.volume_pi_Ioo]
    simp
  rw [hL, hR] at h1
  exact zero_ne_one h1

/-- M1 (restriction-drop mutant of `eT_mp`, compiled negation): with `μX` replaced by the
unrestricted `volume` the time split is NOT measure preserving. Witness `(0,1) × (-1,0)³`
(`q 2 = p 3 < 0`, outside the half-space): preimage measure 0, product measure 1. -/
theorem m1_unrestricted_not_mp :
    ¬ MeasurePreserving KWSeamm280.eT KWTargetEnergy.halfSpaceMeasure
      ((volume : Measure ℝ).prod (volume : Measure KWSeamm280.X3)) := by
  intro h
  have hS : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-1 : ℝ) 0)) :=
    measurableSet_Ioo.prod (box_measurable (-1) 0)
  have h1 := h.measure_preimage hS.nullMeasurableSet
  have hL : KWTargetEnergy.halfSpaceMeasure (KWSeamm280.eT ⁻¹'
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-1 : ℝ) 0))) = 0 := by
    rw [KWTargetEnergy.halfSpaceMeasure,
      Measure.restrict_apply (hS.preimage (MeasurableEquiv.measurable _))]
    convert measure_empty (μ := (volume : Measure (Fin 4 → ℝ)))
    rw [Set.eq_empty_iff_forall_not_mem]
    rintro p ⟨hp, hq⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Ioo, Set.mem_pi, Set.mem_univ,
      forall_true_left] at hp
    have h3 := (hp.2 2).2
    rw [eT_snd2] at h3
    exact absurd hq (not_lt.mpr h3.le)
  have hR : ((volume : Measure ℝ).prod (volume : Measure KWSeamm280.X3))
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-1 : ℝ) 0)) = 1 := by
    rw [Measure.prod_prod, Real.volume_pi_Ioo]
    simp
  rw [hL, hR] at h1
  exact zero_ne_one h1

/-- NV (non-vacuity of the named Prop, degenerate instance): `CurryIso` holds for the zero
fibre measure, where both `Lp` spaces are trivial. -/
theorem nv_curryIso_zero : KWSeamm280.CurryIso (0 : Measure KWSeamm280.X3) KWA3OutputL2.OutputValue := by
  refine ⟨{ toLinearMap := 0, norm_map' := fun F => ?_ }, fun F => ?_⟩
  · simp [Lp.norm_def, Measure.prod_zero]
  · exact Filter.Eventually.of_forall fun t => by simp [Filter.EventuallyEq]

end KWSeamm280Controls
