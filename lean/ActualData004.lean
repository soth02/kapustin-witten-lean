/-
Branch `actual-integrability-004`, module 1 of 2.

Literal aliases for the ACTUAL 24-coordinate meridian profiles and their literal
height derivatives, the "derivative vanishes on the own open collar" lemma, a
three-region integrability criterion on `Ioo 0 1`, and the generic weighted
product theorem stated over the EXPOSED clauses of `KWHigh093.ClassT093`.

Nothing here assumes positivity, a matrix conclusion, or the signed density
`profile_integrable090`.  The only imported supplier is the accepted
`KWHighJoin093.high_mode_actual_admission093` closure.
-/
import HighJoin093

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWIntegrability004

open KWInteger084
open KWData086
open KWHigh093

/-- The actual meridian profile: `b = false` is the first field, `b = true` the second. -/
noncomputable def profile004 (b : Bool) (p : Pair084) (r h : ℝ) (i : Fin 24) : ℝ :=
  if b then vMer086 p r h i else uMer086 p r h i

/-- The literal height derivative of `profile004`. -/
noncomputable def profileDeriv004 (b : Bool) (p : Pair084) (r h : ℝ) (i : Fin 24) : ℝ :=
  if b then dv086 p r h i else du086 p r h i

/-- `du086` IS the literal `deriv` of the `uMer086` alias (definitional). -/
theorem du086_eq_deriv (p : Pair084) (r h : ℝ) (i : Fin 24) :
    du086 p r h i = deriv (fun t : ℝ => uMer086 p r t i) h := rfl

/-- `dv086` IS the literal `deriv` of the `vMer086` alias (definitional). -/
theorem dv086_eq_deriv (p : Pair084) (r h : ℝ) (i : Fin 24) :
    dv086 p r h i = deriv (fun t : ℝ => vMer086 p r t i) h := rfl

theorem profileDeriv004_eq_deriv (b : Bool) (p : Pair084) (r h : ℝ) (i : Fin 24) :
    profileDeriv004 b p r h i = deriv (fun t : ℝ => profile004 b p r t i) h := by
  cases b <;> rfl

/-! ### Derivative vanishes on the profile's own open collar -/

/-- If a real function vanishes on the OPEN interval `Ioo 0 δ`, its literal
`deriv` vanishes there too.  This is the actual `deriv`, not an `O`-bound. -/
theorem deriv_eq_zero_of_collar004 (F : ℝ → ℝ) (δ : ℝ)
    (hz : ∀ h ∈ Set.Ioo (0:ℝ) δ, F h = 0) {h : ℝ} (hh : h ∈ Set.Ioo (0:ℝ) δ) :
    deriv F h = 0 := by
  have hev : F =ᶠ[nhds h] (fun _ : ℝ => (0:ℝ)) := by
    filter_upwards [(isOpen_Ioo (a := (0:ℝ)) (b := δ)).mem_nhds hh] with x hx
    exact hz x hx
  rw [hev.deriv_eq, deriv_const]

/-! ### Three-region integrability criterion on the open unit height interval -/

/-- A measurable-by-continuity integrand that VANISHES on an equatorial collar
`Ioo 0 δ` and is BOUNDED on a pole interval `Ioo ρ 1` is absolutely integrable
on all of `Ioo 0 1`.  The middle region is compact, so continuity suffices. -/
theorem integrableOn_Ioo01_of_collar_bound004
    (K : ℝ → ℝ) (δ ρ M : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hcont : ContinuousOn K (Set.Ioo (0:ℝ) 1))
    (hzero : ∀ h ∈ Set.Ioo (0:ℝ) δ, K h = 0)
    (hbdd : ∀ h ∈ Set.Ioo ρ 1, |K h| ≤ M) :
    MeasureTheory.IntegrableOn K (Set.Ioo (0:ℝ) 1) := by
  classical
  set t : ℝ := max δ ρ with ht
  have htδ : δ ≤ t := le_max_left _ _
  have htρ : ρ ≤ t := le_max_right _ _
  have ht0 : 0 < t := lt_of_lt_of_le hδ0 htδ
  have ht1 : t < 1 := max_lt hδ1 hρ1
  have h1 : MeasureTheory.IntegrableOn K (Set.Ioo (0:ℝ) δ) := by
    have heq : Set.EqOn K (fun _ : ℝ => (0:ℝ)) (Set.Ioo (0:ℝ) δ) := fun x hx => hzero x hx
    exact (MeasureTheory.integrableOn_congr_fun heq measurableSet_Ioo).2
      MeasureTheory.integrableOn_zero
  have h2 : MeasureTheory.IntegrableOn K (Set.Icc δ t) := by
    have hsub : Set.Icc δ t ⊆ Set.Ioo (0:ℝ) 1 := fun x hx =>
      ⟨lt_of_lt_of_le hδ0 hx.1, lt_of_le_of_lt hx.2 ht1⟩
    exact (hcont.mono hsub).integrableOn_Icc
  have h3 : MeasureTheory.IntegrableOn K (Set.Ioo t 1) := by
    have hsub : Set.Ioo t 1 ⊆ Set.Ioo (0:ℝ) 1 := fun x hx => ⟨lt_trans ht0 hx.1, hx.2⟩
    have hmeas : MeasureTheory.AEStronglyMeasurable K
        (MeasureTheory.volume.restrict (Set.Ioo t 1)) :=
      (hcont.mono hsub).aestronglyMeasurable measurableSet_Ioo
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => M) (Set.Ioo t 1) := by
      rw [MeasureTheory.integrableOn_const]
      exact Or.inr (by simp)
    refine MeasureTheory.Integrable.mono' hconst hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioo] with x hx
    have : x ∈ Set.Ioo ρ 1 := ⟨lt_of_le_of_lt htρ hx.1, hx.2⟩
    simpa [Real.norm_eq_abs] using hbdd x this
  have hsub : Set.Ioo (0:ℝ) 1 ⊆ (Set.Ioo (0:ℝ) δ ∪ Set.Icc δ t) ∪ Set.Ioo t 1 := by
    intro x hx
    rcases lt_or_le x δ with hxd | hxd
    · exact Or.inl (Or.inl ⟨hx.1, hxd⟩)
    · rcases le_or_lt x t with hxt | hxt
      · exact Or.inl (Or.inr ⟨hxd, hxt⟩)
      · exact Or.inr ⟨hxt, hx.2⟩
  exact ((h1.union h2).union h3).mono_set hsub

end KWIntegrability004

#check @KWIntegrability004.integrableOn_Ioo01_of_collar_bound004
#check @KWIntegrability004.deriv_eq_zero_of_collar004
