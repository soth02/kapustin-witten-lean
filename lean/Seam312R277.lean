import S6290R277
import Controls280R277
import CurryIso312R277
import J2Curry282R277

/-!
# STATIC-SZA-SEAM-REBIND-Lean (job static-sza-seam-rebind-lean-312)

One SeparableMeasure provider: `CurryIso312` is the accepted `CurryIso292.lean` with only its
`import Sep292SeparableMeasure` line replaced by `import Mathlib.MeasureTheory.Measure.SeparableMeasure`,
the module name used by 290's overlay (`build/mlov6`). Namespace `KWCurryIso292` is unchanged, so the
constant names and statements are those of review 292.

* (b) `c1_seam_muX`: the accepted `KWSeamm280Controls.c1_seam` (Controls280.lean:26) with the CurryIso
  argument `:= KWCurryIso292.curryIso_muX` and the separability binder filled by the 290 instance
  `KWS6290.separableSpace_carrier_muX` (instance resolution; no binder left).
* (c) `seamm_J2_muX`: `KWSzaHxJ2282Curry.seamm_J2_of_curry` (J2Curry282.lean:46) at `curryIso_muX`.
-/

set_option autoImplicit false

noncomputable section

namespace KWSeamRebind312

open MeasureTheory
open scoped LinearPMap

/-- (b) The 280 C1 seam at `muX` with `CurryIso` and carrier separability discharged. -/
theorem c1_seam_muX
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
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
        (U (KWSzaHtail258.repOf KWSeamm280.muX
          (KWSeamm280Controls.J280 KWCurryIso292.curryIso_muX) f) :
          ℝ → KWSzaHtail258.Carrier KWSeamm280.muX)) :
    KWA3ConditionalMinimumTarget.StaticZeroAnnihilator d hs.1 :=
  @KWSeamm280Controls.c1_seam KWCurryIso292.curryIso_muX d hs
    KWS6290.separableSpace_carrier_muX T H hTH hT hSA hdom fhat N hN hx hseamE

/-- (c) `seamm_J2_of_curry` (J2Curry282.lean:46-57) re-bound to `curryIso_muX`: no hypothesis. -/
theorem seamm_J2_muX :
    ∃ J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ),
      (∀ f, KWSzaHtail258.repOf KWSeamm280.muX (KWSzaHxJ2282.J2 KWSeamm280.muX J) f =
        KWSzaHxJ2282.piTRep KWSeamm280.muX J f) ∧
      ∀ f : KWA3OutputL2.OutputL2, ∀ᵐ t ∂(volume : Measure ℝ),
        (((KWSzaHxJ2282.J2 KWSeamm280.muX J f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
            Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) : KWSeamm280.X3 → KWA3OutputL2.OutputValue)
          =ᵐ[KWSeamm280.muX]
          fun x => KWSzaHxJ2282.n2CLM
            ((f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x))) :=
  KWSzaHxJ2282Curry.seamm_J2_of_curry KWCurryIso292.curryIso_muX

end KWSeamRebind312
