/-
Packet 067, parent module: the frozen actual-coordinate data of the improper
mode-one energy.

Nothing here is a new mathematical hypothesis.  Every object is a literal
abbreviation of an ACCEPTED 053-066 object evaluated on the ACTUAL real and
imaginary coordinate curves of a complex profile `ζ`, together with the ACTUAL
`deriv` of those very curves.  No regularity, integrability or bound is assumed
anywhere in this file; those are the obligations of the 067 suppliers.

The only two proved facts are evaluation facts:
  * `Xi066_zero067` : the accepted pole reconstruction at angle 0 is the identity;
  * `meridian067`  : consequently a clause-3 chart witness satisfies
    `F (s t, 0) = ζ t` on the interior radius, which is the frozen coordinate
    convention every supplier reads.
-/
import D1Boundary066
import ShiftedDensity061
import CompactLower064

set_option autoImplicit false

namespace KWGlobal067

open KWPole066 KWCompact061 KWDensity055 KWProjector054 KWPicone053
open MeasureTheory intervalIntegral

/-! ### 1. The actual coordinate curves of a complex profile. -/

/-- Real part coordinate curve. -/
noncomputable abbrev u067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : Fin 24 → ℝ := re066 (ζ t)

/-- Imaginary part coordinate curve. -/
noncomputable abbrev v067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : Fin 24 → ℝ := im066 (ζ t)

/-- The ACTUAL derivative of the real coordinate curve; not an independent slot. -/
noncomputable abbrev ud067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : Fin 24 → ℝ :=
  fun i => deriv (fun r => u067 ζ r i) t

/-- The ACTUAL derivative of the imaginary coordinate curve; not an independent slot. -/
noncomputable abbrev vd067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : Fin 24 → ℝ :=
  fun i => deriv (fun r => v067 ζ r i) t

/-- The concatenated 48-vector of the profile. -/
noncomputable abbrev w067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : Fin 48 → ℝ :=
  cat055 (u067 ζ t) (v067 ζ t)

/-- The concatenated 48-vector of the actual derivatives. -/
noncomputable abbrev wd067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : Fin 48 → ℝ :=
  cat055 (ud067 ζ t) (vd067 ζ t)

/-- The ACTUAL accepted density along the profile. -/
noncomputable abbrev density067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : ℝ :=
  E061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t

/-- The accepted shifted integrand: projected squares plus the complete residual form. -/
noncomputable abbrev shifted067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : ℝ :=
  S061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t + residualForm061 t (w067 ζ t)

/-- The candidate improper energy: the interval integral of the shifted integrand over the
FULL height range.  This is a definition only; `0 ≤ Q067` and the fact that this integral is
the limit of the actual density integrals are theorems, not part of the definition. -/
noncomputable def Q067 (ζ : ℝ → Fin 24 → ℂ) : ℝ := ∫ t in (0 : ℝ)..1, shifted067 ζ t

/-! ### 2. Frozen coordinate conventions. -/

/-- `w067` and `wd067` really are the 061 curve vectors of the coordinate curves. -/
theorem w067_eq067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) :
    w067 ζ t = wCurve061 (u067 ζ) (v067 ζ) t := rfl

theorem wd067_eq067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) :
    wd067 ζ t = wCurve061 (ud067 ζ) (vd067 ζ) t := rfl

/-- `w067 ζ t` is the accepted realification of `ζ t`. -/
theorem w067_realify067 (ζ : ℝ → Fin 24 → ℂ) (t : ℝ) : w067 ζ t = realify066 (ζ t) := rfl

/-- EVALUATION FACT.  The accepted exponential pole reconstruction at angle `0` is the
identity.  This is the accepted finite/exponential equality `expU_eq_Uc066` together with
`Uc066 0 = id` and `Phase066 0 = 1`; it is not a new boundary theorem. -/
theorem Xi066_zero067 (z : Fin 24 → ℂ) : Xi066 0 z = z := by
  funext i
  rw [Xi066, expU_eq_Uc066, Uc066_zero066, Phase066]
  simp

/-- FROZEN MERIDIAN IDENTITY.  A clause-3 chart witness of `D1Spec066` reproduces the profile
itself along the meridian `φ = 0`, at every interior height inside the witness radius.
Every 067 supplier reads exactly this identity before differentiating. -/
theorem meridian067 (ζ : ℝ → Fin 24 → ℂ) (ε : ℝ) (F : ℝ × ℝ → Fin 24 → ℂ)
    (hrec : ∀ h ∈ Set.Ioo (0 : ℝ) 1, sCurve061 h < ε → ∀ φ : ℝ,
      F (sCurve061 h * Real.cos φ, sCurve061 h * Real.sin φ) = Xi066 φ (ζ h))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) (hlt : sCurve061 t < ε) :
    F (sCurve061 t, 0) = ζ t := by
  have h := hrec t ht hlt 0
  simpa [Xi066_zero067] using h

/-- The concatenation of the two zero coordinate vectors is the zero 48-vector. -/
theorem cat055_zero067 : cat055 (0 : Fin 24 → ℝ) (0 : Fin 24 → ℝ) = 0 := by
  funext a
  fin_cases a <;> rfl

/-! ### 3. The collar: the profile's own cutoff makes both curves and their actual
derivatives vanish on an OPEN interval, hence the shifted integrand vanishes there. -/

/-- On an open interval where `ζ` vanishes identically, the actual coordinate derivatives
vanish too: `deriv` of a function that is identically `0` on a neighbourhood is `0`. -/
theorem coords_zero067 {ζ : ℝ → Fin 24 → ℂ} {δ : ℝ}
    (hδ : ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) δ) :
    u067 ζ t = 0 ∧ v067 ζ t = 0 ∧ ud067 ζ t = 0 ∧ vd067 ζ t = 0 := by
  have hnhds : Set.Ioo (0 : ℝ) δ ∈ nhds t := (isOpen_Ioo).mem_nhds ht
  have hu : ∀ i : Fin 24, (fun r => u067 ζ r i) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    intro i
    filter_upwards [hnhds] with r hr
    simp [u067, re066, hδ r hr]
  have hv : ∀ i : Fin 24, (fun r => v067 ζ r i) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    intro i
    filter_upwards [hnhds] with r hr
    simp [v067, im066, hδ r hr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext i; simp [u067, re066, hδ t ht]
  · funext i; simp [v067, im066, hδ t ht]
  · funext i
    have := Filter.EventuallyEq.deriv_eq (hu i)
    simpa [ud067] using this.trans (deriv_const t (0 : ℝ))
  · funext i
    have := Filter.EventuallyEq.deriv_eq (hv i)
    simpa [vd067] using this.trans (deriv_const t (0 : ℝ))

/-- Consequently the shifted integrand vanishes on the whole open collar. -/
theorem shifted_zero_on_collar067 {ζ : ℝ → Fin 24 → ℂ} {δ : ℝ}
    (hδ : ∀ h ∈ Set.Ioo (0 : ℝ) δ, ζ h = 0) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) δ) :
    shifted067 ζ t = 0 := by
  obtain ⟨hu, hv, hud, hvd⟩ := coords_zero067 hδ ht
  have hw : w067 ζ t = 0 := by
    show cat055 (u067 ζ t) (v067 ζ t) = 0
    rw [hu, hv, cat055_zero067]
  have hwd : wd067 ζ t = 0 := by
    show cat055 (ud067 ζ t) (vd067 ζ t) = 0
    rw [hud, hvd, cat055_zero067]
  have hS : S061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t = 0 := by
    have h1 : wCurve061 (ud067 ζ) (vd067 ζ) t = 0 := hwd
    have h2 : wCurve061 (u067 ζ) (v067 ζ) t = 0 := hw
    simp [S061, h1, h2, project054]
  have hR : residualForm061 t (w067 ζ t) = 0 := by
    rw [hw]
    simp [residualForm061, quad055, project054, sqNorm054, pair055]
  rw [shifted067]
  rw [hS, hR, add_zero]

end KWGlobal067

#print axioms KWGlobal067.Xi066_zero067
#print axioms KWGlobal067.meridian067
#print axioms KWGlobal067.coords_zero067
#print axioms KWGlobal067.shifted_zero_on_collar067
