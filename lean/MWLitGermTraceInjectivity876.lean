import MWLitGermHalfLineRepresentation872
import MWLitGermInteriorUniqueness867
import ControlsMW849

set_option autoImplicit false
noncomputable section
namespace MWLitGermTraceInjectivity876
open Set Filter MeasureTheory
open scoped Topology
open MWLitSpModeContract784

theorem small_height_trace_injective (n : Fin 3 → ℤ) (T : ℝ)
    (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ)) :
    Function.Injective (fun w : GermSpace n => PiPlusMode n (w.val (Real.exp (-T)))) := by
  intro w1 w2 hEqTrace
  dsimp only at hEqTrace
  rcases MWLitGermHalfLineRepresentation872.germ_halfLine_representation n w1 T hT with
    ⟨U1, hU1_val, hU1_sol⟩
  rcases MWLitGermHalfLineRepresentation872.germ_halfLine_representation n w2 T hT with
    ⟨U2, hU2_val, hU2_sol⟩
  have hU2_sol' : IsHalfLineSolution n T (fun _ => 0) (extendIci T U2)
      (PiPlusMode n (w1.val (Real.exp (-T)))) := by
    rw [hEqTrace]
    exact hU2_sol
  have ha : PiPlusMode n (w1.val (Real.exp (-T))) ∈ EPlusSpace n :=
    LinearMap.mem_range_self (PiPlusMode n : ModeState →ₗ[ℝ] ModeState) (w1.val (Real.exp (-T)))
  have hga : ModeAdmissible n (fun _ : ℝ => (0 : ModeState)) := fun _ _ => rfl
  have hg : ContinuousOn (fun _ : ℝ => (0 : ModeState)) (Ici T) := continuousOn_const
  have hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖(0 : ModeState)‖ ≤ B :=
    ⟨0, fun _ _ => by rw [norm_zero]⟩
  rcases ControlsMW849.halfLine_existsUnique n T hT hSmall (fun _ => 0) hga hg hgb
      (PiPlusMode n (w1.val (Real.exp (-T)))) ha with
    ⟨U, _, hU_uniq⟩
  have hU1_eq : U1 = U := hU_uniq U1 hU1_sol
  have hU2_eq : U2 = U := hU_uniq U2 hU2_sol'
  have hU12 : U1 = U2 := hU1_eq.trans hU2_eq.symm
  let tT : Ici T := ⟨T, left_mem_Ici⟩
  have hval_T : w1.val (Real.exp (-T)) = w2.val (Real.exp (-T)) := by
    calc w1.val (Real.exp (-T))
      _ = U1 tT := (hU1_val tT).symm
      _ = U2 tT := congrArg (fun V : BoundedContinuousFunction (Ici T) ModeState => V tT) hU12
      _ = w2.val (Real.exp (-T)) := hU2_val tT
  have h_neg : -T < Real.log 4 := by linarith
  have hexp_lt : Real.exp (-T) < 4 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mp h_neg
  exact MWLitGermInteriorUniqueness867.interior_evaluation_injective n (Real.exp (-T))
    (Real.exp_pos (-T)) hexp_lt hval_T

end MWLitGermTraceInjectivity876
