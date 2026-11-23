/-
Branch zero-actual-picone-016, owned primary module (Z0-PIC-Actual-Lean).

The constant-two Picone identity and both beta boundary limits, discharged on the
LITERAL actual zero-mode coordinate profiles.  Every analytic premise of the generic
`KWPicone014.bounded_pole_package014` is supplied by the accepted bounds theorem
`KWBounds015.actual_zero_profile_bounds015`; the final statement assumes only the
ORIGINAL arguments `q : Pair084`, `PairCore084 q`, `0 < r`, `Mode084 0 q r`.

Witness correspondence (the one place the two accepted signatures must be matched
carefully): the bounds theorem exports TWO constants, `M` (a VALUE bound
`|F h| <= M`) and `C` (a WEIGHTED DERIVATIVE bound `sqrt (1-h^2) * |deriv F h| <= C`).
The generic package's `C` slot is a VALUE bound, so it is fed `M`, not `C`.
The bounds theorem's `C` is not used here at all -- it has already done its work
inside `actual_zero_profile_bounds015`, producing the three integrabilities.

The open pole restriction: the bounds theorem bounds values on `Ico hpole 1`; the
generic package wants `Ioo hpole 1`.  `Set.Ioo_subset_Ico_self` restricts it.

Nothing here redefines the actual profile, its derivative, the measure, `E085` or the
core predicate.  NO statement in this module equates any of these scalar integrals to
`E085`, and NO energy sign is proved.
-/
import BoundsConsumer015
import BoundedPicone014

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWActualPicone016

open Set
open MeasureTheory
open KWInteger084

/-- **Z0-PIC-Actual-Lean, primary.**  For every one of the 48 literal actual zero-mode
coordinate profiles `KWBounds015.profile015 q r k`, the constant-two Picone identity on
`Ioo 0 1` with Lebesgue volume, together with both boundary limits of
`beta h = (1 - h^2)/h * (F h)^2`.

Hypotheses are exactly the original `q, hq, r, hr, hm`: no smoothness, collar, pole
bound, pole-zero or integrability premise is assumed here. -/
theorem actual_zero_picone016
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    ∀ k : Sum (Fin 24) (Fin 24),
      let F := KWBounds015.profile015 q r k
      ((∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h) ^ 2)
          = (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
            + 2 * ∫ h in Set.Ioo (0:ℝ) 1, (F h) ^ 2)
        ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
            (nhdsWithin 1 (Set.Iio 1)) (nhds 0)
        ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨δ, hpole, C, M, hδ0, hδp, hp1, hC, hM, hall⟩ :=
    KWBounds015.actual_zero_profile_bounds015 q hq r hr hm
  intro k
  dsimp only
  obtain ⟨hFc, hcol, hB, hW, hIsq, hIder, hIres⟩ := hall k
  -- strict chain `0 < δ < hpole < 1` gives the two derived side conditions
  have hp0 : (0:ℝ) < hpole := lt_trans hδ0 hδp
  have hδ1 : δ < 1 := lt_trans hδp hp1
  -- value part of the zero collar; open restriction of the value bound
  have hFz : ∀ h ∈ Set.Ioo (0:ℝ) δ, KWBounds015.profile015 q r k h = 0 :=
    fun h hh => (hcol h hh).1
  have hFb : ∀ h ∈ Set.Ioo hpole 1, |KWBounds015.profile015 q r k h| ≤ M :=
    fun h hh => hB h (Set.Ioo_subset_Ico_self hh)
  -- `M` is the VALUE bound: it fills the generic package's `C` slot.
  exact KWPicone014.bounded_pole_package014 (KWBounds015.profile015 q r k) δ M hpole
    hFc hδ0 hδ1 hFz hM hp0 hp1 hFb hIder hIres hIsq

/-- Literal export, the 24 ACTUAL REAL meridian coordinates `uMer086 q r h j`. -/
theorem actual_real_picone016
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    ∀ j : Fin 24,
      let F := fun h : ℝ => KWData086.uMer086 q r h j
      ((∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h) ^ 2)
          = (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
            + 2 * ∫ h in Set.Ioo (0:ℝ) 1, (F h) ^ 2)
        ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
            (nhdsWithin 1 (Set.Iio 1)) (nhds 0)
        ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  fun j => actual_zero_picone016 q hq r hr hm (Sum.inl j)

/-- Literal export, the 24 ACTUAL IMAGINARY meridian coordinates `vMer086 q r h j`. -/
theorem actual_imag_picone016
    (q : KWInteger084.Pair084) (hq : KWInteger084.PairCore084 q)
    (r : ℝ) (hr : 0 < r) (hm : KWInteger084.Mode084 0 q r) :
    ∀ j : Fin 24,
      let F := fun h : ℝ => KWData086.vMer086 q r h j
      ((∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h) ^ 2)
          = (∫ h in Set.Ioo (0:ℝ) 1, (1 - h ^ 2) * (deriv F h - F h / h) ^ 2)
            + 2 * ∫ h in Set.Ioo (0:ℝ) 1, (F h) ^ 2)
        ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
            (nhdsWithin 1 (Set.Iio 1)) (nhds 0)
        ∧ Filter.Tendsto (fun h : ℝ => (1 - h ^ 2) / h * (F h) ^ 2)
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  fun j => actual_zero_picone016 q hq r hr hm (Sum.inr j)

end KWActualPicone016

#check @KWActualPicone016.actual_zero_picone016
#check @KWActualPicone016.actual_real_picone016
#check @KWActualPicone016.actual_imag_picone016
#print axioms KWActualPicone016.actual_zero_picone016
#print axioms KWActualPicone016.actual_real_picone016
#print axioms KWActualPicone016.actual_imag_picone016
