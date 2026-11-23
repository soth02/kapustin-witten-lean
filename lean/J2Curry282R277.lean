import HxJ2282R277
import Seamm272

/-!
The repair at the 280 map (conditional on `KWSeamm280.CurryIso`, as in 280): if `J` has the
fibre law of 262 (b), then `J2 muX J` has the fibre law with `N^2` applied, and
`repOf muX (J2 muX J) f = piTRep muX J f`.
-/

set_option autoImplicit false

noncomputable section

namespace KWSzaHxJ2282Curry

open MeasureTheory KWSzaHxJ2282

/-- Fibre law of `J2 muX J` from the fibre law of `J`. -/
theorem J2_fibre_law
    (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ))
    (hJ : ∀ f : KWA3OutputL2.OutputL2, ∀ᵐ t ∂(volume : Measure ℝ),
      (((J f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
          Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) : KWSeamm280.X3 → KWA3OutputL2.OutputValue)
        =ᵐ[KWSeamm280.muX]
        fun x => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x)))
    (f : KWA3OutputL2.OutputL2) :
    ∀ᵐ t ∂(volume : Measure ℝ),
      (((J2 KWSeamm280.muX J f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
          Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) : KWSeamm280.X3 → KWA3OutputL2.OutputValue)
        =ᵐ[KWSeamm280.muX]
        fun x => n2CLM ((f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x))) := by
  filter_upwards [(ContinuousLinearMap.compLpL 2 KWSeamm280.muX n2CLM).coeFn_compLp (J f), hJ f]
    with t h1 h2
  show ((((ContinuousLinearMap.compLpL 2 KWSeamm280.muX n2CLM).compLp (J f)) t :
      Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) : KWSeamm280.X3 → KWA3OutputL2.OutputValue)
    =ᵐ[KWSeamm280.muX] _
  rw [h1]
  filter_upwards [n2CLM.coeFn_compLp ((J f) t), h2] with x h3 h4
  show (n2CLM.compLp ((J f) t)) x = _
  rw [h3, h4]

/-- (a)-(c) at the 280 map, modulo `CurryIso` (280's residual): an isometry `J` with the 262 (b)
fibre law exists, and `J2 muX J` fills the 258 binder with `repOf = Pi^T J f + i0` and the
`N^2`-twisted fibre law. -/
theorem seamm_J2_of_curry (hC : KWSeamm280.CurryIso KWSeamm280.muX KWA3OutputL2.OutputValue) :
    ∃ J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ),
      (∀ f, KWSzaHtail258.repOf KWSeamm280.muX (J2 KWSeamm280.muX J) f =
        piTRep KWSeamm280.muX J f) ∧
      ∀ f : KWA3OutputL2.OutputL2, ∀ᵐ t ∂(volume : Measure ℝ),
        (((J2 KWSeamm280.muX J f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
            Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) : KWSeamm280.X3 → KWA3OutputL2.OutputValue)
          =ᵐ[KWSeamm280.muX]
          fun x => n2CLM ((f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x))) := by
  obtain ⟨J, hJ⟩ := KWSeamm280.seamm_of_curry hC
  exact ⟨J, fun f => repOf_J2 KWSeamm280.muX J f, J2_fibre_law J hJ⟩

end KWSzaHxJ2282Curry
