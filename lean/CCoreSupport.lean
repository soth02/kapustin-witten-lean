import CRadialEstimate

/-! # Gate A, part 1 — the core predicate and exact localization

The core predicate is stated transparently, with **topological** support: positivity
on the bare nonzero set would not separate its closure from `0`.

Nothing here takes a limit `c → 0` or `d → ∞`.  A core field already lives in a
fixed compact subinterval of `(0,∞)`, and that is all the half-line statements need.
-/

noncomputable section
set_option maxHeartbeats 1000000

namespace KWCCoreSupport

open MeasureTheory Set Function
open scoped ContDiff Topology

variable {E G F : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The core predicate.**  Smooth, compactly supported, with topological support
bounded away from the origin. -/
def CoreField (w : ℝ → G) : Prop :=
  ContDiff ℝ (∞ : WithTop ℕ∞) w ∧ HasCompactSupport w ∧ tsupport w ⊆ Set.Ioi 0

namespace CoreField

variable {w : ℝ → G}

theorem contDiff (hw : CoreField w) : ContDiff ℝ (∞ : WithTop ℕ∞) w := hw.1
theorem hasCompactSupport (hw : CoreField w) : HasCompactSupport w := hw.2.1
theorem tsupport_subset (hw : CoreField w) : tsupport w ⊆ Set.Ioi 0 := hw.2.2

/-- **A.1.**  A core field's support sits in the interior of a positive finite
interval.  The empty-support case (the zero field) is handled without assuming the
support is nonempty. -/
theorem exists_interval (hw : CoreField w) :
    ∃ c d : ℝ, 0 < c ∧ c < d ∧ tsupport w ⊆ Set.Ioo c d := by
  have hK : IsCompact (tsupport w) := hw.hasCompactSupport
  rcases (tsupport w).eq_empty_or_nonempty with hE | hNE
  · exact ⟨1, 2, by norm_num, by norm_num, by rw [hE]; exact Set.empty_subset _⟩
  · obtain ⟨a, ha⟩ := hK.exists_isLeast hNE
    obtain ⟨b, hb⟩ := hK.exists_isGreatest hNE
    have ha0 : 0 < a := hw.tsupport_subset ha.1
    have hab : a ≤ b := ha.2 hb.1
    refine ⟨a / 2, b + 1, by linarith, by linarith, fun x hx => ?_⟩
    exact ⟨by have := ha.2 hx; linarith, by have := hb.2 hx; linarith⟩

end CoreField

/-! ## Support transport -/

/-- Derivatives do not enlarge the topological support.  This is derived, not
assumed. -/
theorem tsupport_deriv_subset (w : ℝ → G) : tsupport (deriv w) ⊆ tsupport w :=
  closure_minimal support_deriv_subset isClosed_closure

omit [CompleteSpace E] in
/-- A continuous linear image does not enlarge the support. -/
theorem support_clm_subset (T : G →L[ℝ] E) (w : ℝ → G) :
    Function.support (fun r => T (w r)) ⊆ Function.support w := by
  intro x hx
  by_contra hns
  rw [Function.nmem_support] at hns
  exact hx (by simp [hns])

omit [CompleteSpace E] in
/-- A continuous linear image does not enlarge the topological support. -/
theorem tsupport_clm_subset (T : G →L[ℝ] E) (w : ℝ → G) :
    tsupport (fun r => T (w r)) ⊆ tsupport w :=
  closure_minimal ((support_clm_subset T w).trans subset_closure) isClosed_closure

omit [CompleteSpace E] in
/-- A continuous linear image of a core field is a core field.  Gate C consumes this
for `V = J ∘ U`. -/
theorem CoreField.comp_clm (T : G →L[ℝ] E) {w : ℝ → G} (hw : CoreField w) :
    CoreField (fun r => T (w r)) :=
  ⟨T.contDiff.comp hw.contDiff,
   hw.hasCompactSupport.mono' ((support_clm_subset T w).trans subset_closure),
   (tsupport_clm_subset T w).trans hw.tsupport_subset⟩

omit [NormedSpace ℝ G] in
/-- Outside the localizing interval both the field and its derivative vanish. -/
theorem field_zero_outside {w : ℝ → G} {c d x : ℝ} (hsub : tsupport w ⊆ Set.Ioo c d)
    (hx : x ∉ Set.Icc c d) : w x = 0 :=
  image_eq_zero_of_nmem_tsupport fun h => hx (Set.Ioo_subset_Icc_self (hsub h))

theorem deriv_zero_outside {w : ℝ → G} {c d x : ℝ} (hsub : tsupport w ⊆ Set.Ioo c d)
    (hx : x ∉ Set.Icc c d) : deriv w x = 0 :=
  image_eq_zero_of_nmem_tsupport fun h =>
    hx (Set.Ioo_subset_Icc_self (hsub (tsupport_deriv_subset w h)))

omit [NormedSpace ℝ G] in
/-- Zero endpoint values, as required by every 006 theorem. -/
theorem field_zero_left {w : ℝ → G} {c d : ℝ} (hsub : tsupport w ⊆ Set.Ioo c d) : w c = 0 :=
  image_eq_zero_of_nmem_tsupport fun h => (hsub h).1.false

omit [NormedSpace ℝ G] in
theorem field_zero_right {w : ℝ → G} {c d : ℝ} (hsub : tsupport w ⊆ Set.Ioo c d) : w d = 0 :=
  image_eq_zero_of_nmem_tsupport fun h => (hsub h).2.false

/-! ## A.3 — half-line integrals are the finite-interval integrals

Both statements are proved through the common indicator, so the equality of
integrals does not secretly depend on integrability, and integrability is then
established separately rather than assumed.
-/

theorem indicator_eq {f : ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hzero : ∀ x, x ∉ Set.Icc c d → f x = 0) :
    Set.indicator (Set.Ioi (0:ℝ)) f = Set.indicator (Set.Icc c d) f := by
  have hsub : Set.Icc c d ⊆ Set.Ioi (0:ℝ) := fun x hx => lt_of_lt_of_le hc hx.1
  funext x
  by_cases hx : x ∈ Set.Icc c d
  · rw [Set.indicator_of_mem (hsub hx), Set.indicator_of_mem hx]
  · rw [Set.indicator_of_not_mem hx]
    by_cases hx0 : x ∈ Set.Ioi (0:ℝ)
    · rw [Set.indicator_of_mem hx0, hzero x hx]
    · rw [Set.indicator_of_not_mem hx0]

/-- **A.3 (a).**  The half-line integral *is* the finite-interval integral.
No limit is taken. -/
theorem integral_Ioi_eq_intervalIntegral {f : ℝ → ℝ} {c d : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hzero : ∀ x, x ∉ Set.Icc c d → f x = 0) :
    ∫ r in Set.Ioi (0:ℝ), f r = ∫ r in c..d, f r := by
  have h1 : ∫ r in Set.Ioi (0:ℝ), f r = ∫ r, Set.indicator (Set.Ioi (0:ℝ)) f r :=
    (integral_indicator measurableSet_Ioi).symm
  have h2 : ∫ r in Set.Icc c d, f r = ∫ r, Set.indicator (Set.Icc c d) f r :=
    (integral_indicator measurableSet_Icc).symm
  rw [h1, indicator_eq hc hzero, ← h2, intervalIntegral.integral_of_le hcd]
  exact (setIntegral_congr_set Ioc_ae_eq_Icc).symm

/-- **A.3 (b).**  Integrability on the half line, derived from continuity on the
compact interval and vanishing outside it. -/
theorem integrableOn_Ioi {f : ℝ → ℝ} {c d : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn f (Set.Icc c d))
    (hzero : ∀ x, x ∉ Set.Icc c d → f x = 0) :
    IntegrableOn f (Set.Ioi (0:ℝ)) := by
  have hIcc : IntegrableOn f (Set.Icc c d) := hcont.integrableOn_compact isCompact_Icc
  have h2 : Integrable (Set.indicator (Set.Icc c d) f) :=
    (integrable_indicator_iff measurableSet_Icc).mpr hIcc
  rw [← indicator_eq hc hzero] at h2
  exact (integrable_indicator_iff measurableSet_Ioi).mp h2

end KWCCoreSupport
