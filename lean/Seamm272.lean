import Htail267

/-!
# STATIC-SZA-SEAMM-Lean (job static-sza-seamm-lean-280)

* `KWSeamm280.muX := volume.restrict {q | 0 < q 2}` on `Fin 3 → ℝ` (262 (a)).
* `KWSeamm280.eT := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0`, `p ↦ (p 0, p ∘ succ)`.
* `KWSeamm280.eT_mp`: `eT` maps `halfSpaceMeasure` to `volume.prod muX` (262 (a), in Lean).
* `KWSeamm280.CurryIso μX E`: the named Prop — an `Lp`-currying linear isometry
  `L²(ℝ × X; E) → L²(ℝ; L²(X; E))` with `C F t = [F(t, ·)]` for a.e. `t`.
* `KWSeamm280.seamm_of_curry`: from `CurryIso muX OutputValue`, a real-linear isometry `J` in the
  literal binder type of `KWSzaHtail258.sza_of_d7_seam258` with `J f t = [f(eT⁻¹(t, ·))]` a.e.
-/

set_option autoImplicit false

noncomputable section

namespace KWSeamm280

open MeasureTheory

/-- Transverse coordinates `(p 1, p 2, p 3)`. -/
abbrev X3 := Fin 3 → ℝ

/-- `μX := volume.restrict {q | 0 < q 2}` (262 REVIEW (a)). -/
noncomputable def muX : Measure X3 := (volume : Measure X3).restrict {q : X3 | 0 < q 2}

instance muX_sigmaFinite : SigmaFinite muX := by
  unfold muX; infer_instance

/-- The time split `p ↦ (p 0, fun i => p i.succ)`. -/
noncomputable def eT : (Fin 4 → ℝ) ≃ᵐ ℝ × X3 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0

theorem measurableSet_upper : MeasurableSet ((Set.univ : Set ℝ) ×ˢ {q : X3 | 0 < q 2}) :=
  MeasurableSet.univ.prod (measurableSet_lt measurable_const (measurable_pi_apply 2))

theorem eT_preimage :
    eT ⁻¹' ((Set.univ : Set ℝ) ×ˢ {q : X3 | 0 < q 2}) = KWTargetPerturbation.halfSpace := by
  ext p
  simp [eT, MeasurableEquiv.piFinSuccAbove_apply, KWTargetPerturbation.halfSpace]
  rfl

/-- 262 (a) in Lean: `eT_* halfSpaceMeasure = volume ⊗ μX`. -/
theorem eT_mp : MeasurePreserving eT KWTargetEnergy.halfSpaceMeasure
    ((volume : Measure ℝ).prod muX) := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) 0).restrict_preimage
    measurableSet_upper
  convert h1 using 1
  · change (volume : Measure (Fin 4 → ℝ)).restrict KWTargetPerturbation.halfSpace = _
    rw [← eT_preimage]
    rfl
  · rw [← Measure.prod_restrict, Measure.restrict_univ]
    rfl

/-- The named Prop: `Lp`-currying isometry for the product `volume ⊗ μX`, with its fibre law. -/
def CurryIso {X : Type*} [MeasurableSpace X] (μX : Measure X) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : Prop :=
  ∃ C : Lp E 2 ((volume : Measure ℝ).prod μX) →ₗᵢ[ℝ] Lp (Lp E 2 μX) 2 (volume : Measure ℝ),
    ∀ F : Lp E 2 ((volume : Measure ℝ).prod μX), ∀ᵐ t ∂(volume : Measure ℝ),
      (((C F : ℝ → Lp E 2 μX) t : Lp E 2 μX) : X → E) =ᵐ[μX] fun x => (F : ℝ × X → E) (t, x)

/-- Transport `OutputL2 → L²(ℝ × X3)` along `eT⁻¹`. -/
noncomputable def transport :
    KWA3OutputL2.OutputL2 →ₗᵢ[ℝ] Lp KWA3OutputL2.OutputValue 2 ((volume : Measure ℝ).prod muX) :=
  Lp.compMeasurePreservingₗᵢ ℝ eT.symm (MeasurePreserving.symm eT eT_mp)

theorem transport_ae (f : KWA3OutputL2.OutputL2) :
    (transport f : ℝ × X3 → KWA3OutputL2.OutputValue) =ᵐ[(volume : Measure ℝ).prod muX]
      fun z => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (eT.symm z) :=
  Lp.coeFn_compMeasurePreserving f (MeasurePreserving.symm eT eT_mp)

/-- SEAMM modulo `CurryIso`: `J` in the literal binder type of `sza_of_d7_seam258`
(HtailSeam258.lean:122-124) at `X := Fin 3 → ℝ`, `μX := muX`, with the fibre law of 262 (b). -/
theorem seamm_of_curry (hC : CurryIso muX KWA3OutputL2.OutputValue) :
    ∃ J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      MeasureTheory.Lp (MeasureTheory.Lp KWA3OutputL2.OutputValue 2 muX) 2
        (MeasureTheory.volume : MeasureTheory.Measure ℝ),
      ∀ f : KWA3OutputL2.OutputL2, ∀ᵐ t ∂(volume : Measure ℝ),
        (((J f : ℝ → Lp KWA3OutputL2.OutputValue 2 muX) t : Lp KWA3OutputL2.OutputValue 2 muX) :
            X3 → KWA3OutputL2.OutputValue) =ᵐ[muX]
          fun x => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (eT.symm (t, x)) := by
  obtain ⟨C, hCf⟩ := hC
  refine ⟨C.comp transport, fun f => ?_⟩
  have h2 := Measure.ae_ae_of_ae_prod (transport_ae f)
  filter_upwards [hCf (transport f), h2] with t ht1 ht2
  exact ht1.trans ht2

end KWSeamm280
