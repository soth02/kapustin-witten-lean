import MWLitSmallHeightTraceClassification885
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Job mwlit-rankbridge-888-12e39f (MW-LIT-D23-SPMODE-M4-GERM-POSITIVE-FINRANK-888-Lean).
Rank-equality export of contract784 `finrank_germSpace`, proved without any contract784 stub.
At the explicit admissible height `T = log (20 * ‖Hmode n‖ + 1)` (both accepted 885 guards hold),
the projected small-height trace `w ↦ PiPlusMode n (w.val (exp (-T)))` is a linear map
`GermSpace n →ₗ[ℝ] EPlusSpace n`; accepted 885 `small_height_trace_existsUnique` makes it
bijective, so `LinearEquiv.ofBijective` and `LinearEquiv.finrank_eq` transport the rank.
No finite-dimensionality or numeric rank is assumed or claimed. -/

set_option autoImplicit false
noncomputable section
open MWLitSpModeContract784
namespace MWLitGermPositiveFinrank888

/-- Both accepted 885 guards hold at `T = log (20 * ‖Hmode n‖ + 1)`, for every mode. -/
theorem admissible_height (n : Fin 3 → ℤ) :
    -Real.log 4 < Real.log (20 * ‖Hmode n‖ + 1) ∧
      10 * Real.exp (-Real.log (20 * ‖Hmode n‖ + 1)) * ‖Hmode n‖ < (1 / 2 : ℝ) := by
  have hc0 : 0 ≤ ‖Hmode n‖ := norm_nonneg _
  have hpos : 0 < 20 * ‖Hmode n‖ + 1 := by linarith
  refine ⟨?_, ?_⟩
  · have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h1 : 0 ≤ Real.log (20 * ‖Hmode n‖ + 1) := Real.log_nonneg (by linarith)
    linarith
  · rw [Real.exp_neg, Real.exp_log hpos]
    have key : 10 * (20 * ‖Hmode n‖ + 1)⁻¹ * ‖Hmode n‖
        = (10 * ‖Hmode n‖) / (20 * ‖Hmode n‖ + 1) := by ring
    rw [key, div_lt_iff₀ hpos]
    linarith

/-- The projected small-height trace at height `T`, as a linear map into the literal `EPlusSpace`. -/
theorem trace_bijective_at_height (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ)) :
    ∃ L : GermSpace n →ₗ[ℝ] EPlusSpace n,
      (∀ w : GermSpace n, (L w : ModeState) = PiPlusMode n (w.val (Real.exp (-T)))) ∧
        Function.Bijective L := by
  let L : GermSpace n →ₗ[ℝ] EPlusSpace n :=
    { toFun := fun w => ⟨PiPlusMode n (w.val (Real.exp (-T))),
        LinearMap.mem_range_self (PiPlusMode n : ModeState →ₗ[ℝ] ModeState) _⟩
      map_add' := fun w w' => Subtype.ext (by simp [map_add])
      map_smul' := fun r w => Subtype.ext (by simp [map_smul]) }
  refine ⟨L, fun w => rfl, ?_, ?_⟩
  · intro w w' h
    have h' : PiPlusMode n (w'.val (Real.exp (-T))) = PiPlusMode n (w.val (Real.exp (-T))) :=
      (congrArg Subtype.val h).symm
    obtain ⟨w0, _, huniq⟩ :=
      MWLitSmallHeightTraceClassification885.small_height_trace_existsUnique n T hT hSmall
        (PiPlusMode n (w.val (Real.exp (-T))))
        (LinearMap.mem_range_self (PiPlusMode n : ModeState →ₗ[ℝ] ModeState) _)
    exact (huniq w rfl).trans (huniq w' h').symm
  · intro a
    obtain ⟨w, hw, _⟩ :=
      MWLitSmallHeightTraceClassification885.small_height_trace_existsUnique n T hT hSmall
        a.val a.property
    exact ⟨w, Subtype.ext hw⟩

/-- Rank transport at any admissible height. -/
theorem finrank_eq_of_height (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ)) :
    Module.finrank ℝ (GermSpace n) = Module.finrank ℝ (EPlusSpace n) := by
  obtain ⟨L, _, hL⟩ := trace_bijective_at_height n T hT hSmall
  exact (LinearEquiv.ofBijective L hL).finrank_eq

theorem finrank_germSpace (n : Fin 3 → ℤ) :
    Module.finrank ℝ (MWLitSpModeContract784.GermSpace n) =
      Module.finrank ℝ (MWLitSpModeContract784.EPlusSpace n) :=
  finrank_eq_of_height n _ (admissible_height n).1 (admissible_height n).2

end MWLitGermPositiveFinrank888
