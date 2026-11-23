import MWLitHalfLineOriginalGerm883
import MWLitHalfLineInitialTrace883
import MWLitGermTraceInjectivity876

/-! Job mwlit-traceclass-885-84f5d9 (MW-LIT-D23-SPMODE-M4-SMALL-HEIGHT-TRACE-CLASSIFICATION-885-Lean).
Written797 section 3 Lemma 5: every admissible positive datum `a ∈ EPlusSpace n` is the projected
small-height trace of exactly one original germ. Existence: accepted 849 `halfLine_exists` at zero
forcing gives one half-line solution `U`; both accepted 883 exports are applied to that same `U`
(original-germ continuation, and projected initial trace `PiPlusMode n (U T) = a`), evaluated at
`y = exp (-T)` with `-log (exp (-T)) = T`. Uniqueness: accepted 876 `small_height_trace_injective`.
No contract784 theorem stub is used. -/

set_option autoImplicit false
noncomputable section
open MWLitSpModeContract784
namespace MWLitSmallHeightTraceClassification885

theorem small_height_trace_existsUnique
    (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (a : ModeState) (ha : a ∈ EPlusSpace n) :
    ∃! w : GermSpace n, PiPlusMode n (w.val (Real.exp (-T))) = a := by
  -- zero forcing: the three side conditions of accepted 849
  have hga : ModeAdmissible n (fun _ : ℝ => (0 : ModeState)) := fun _ _ => rfl
  have hg : ContinuousOn (fun _ : ℝ => (0 : ModeState)) (Set.Ici T) := continuousOn_const
  have hgb : ∃ B : ℝ, ∀ t ∈ Set.Ici T, ‖(fun _ : ℝ => (0 : ModeState)) t‖ ≤ B :=
    ⟨0, fun t _ => by simp⟩
  obtain ⟨U, hU⟩ := MWLitSpModeHalfLineExistence849.halfLine_exists n T hT hSmall
    (fun _ => 0) hga hg hgb a ha
  -- both accepted 883 exports at the same `U`
  obtain ⟨w, hw⟩ := MWLitHalfLineOriginalGerm883.halfLine_to_original_germ n T hT hSmall U a ha hU
  have htr := MWLitHalfLineInitialTrace883.homogeneous_halfLine_initial_trace n T hT hSmall U a ha hU
  have hwT : w.val (Real.exp (-T)) = extendIci T U T := by
    rw [hw (Real.exp (-T)) (Real.exp_pos _) le_rfl, Real.log_exp, neg_neg]
  have hex : PiPlusMode n (w.val (Real.exp (-T))) = a := by rw [hwT]; exact htr
  refine ⟨w, hex, fun w' hw' => ?_⟩
  exact MWLitGermTraceInjectivity876.small_height_trace_injective n T hT hSmall
    (show PiPlusMode n (w'.val (Real.exp (-T))) = PiPlusMode n (w.val (Real.exp (-T))) by
      rw [hw', hex])

end MWLitSmallHeightTraceClassification885
