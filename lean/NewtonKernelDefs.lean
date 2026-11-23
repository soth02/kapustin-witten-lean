import A3ScalarRescaleDefs
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The Newton regularization on the original three real coordinates.
The derivative and Hessian conventions are exactly the frozen083 definitions. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonKernel
open scoped ContDiff
abbrev Spatial := KWA3ScalarRescaleDefs.Spatial

def spatialSquare (x : Spatial) : ℝ := ∑ i : Fin 3, (x i)^2
def denominator (epsilon : ℝ) (x : Spatial) : ℝ := epsilon^2+spatialSquare x
def newton (epsilon : ℝ) (x : Spatial) : ℝ := denominator epsilon x ^ (-1/2 : ℝ)
def partiali (epsilon : ℝ) (x : Spatial) (i : Fin 3) : ℝ :=
  KWA3ScalarRescaleDefs.spatialDeriv (newton epsilon) x i

theorem spatialSquare_nonneg (x : Spatial) : 0 ≤ spatialSquare x :=
  Finset.sum_nonneg (fun i _ => sq_nonneg (x i))

theorem coordinate_square_le_sum (x : Spatial) (i : Fin 3) : (x i)^2 ≤ spatialSquare x :=
  Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)

theorem spatialSquare_pos (x : Spatial) (hx : x ≠ 0) : 0 < spatialSquare x := by
  have he : ∃ i : Fin 3, x i ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := he
  exact (sq_pos_of_ne_zero hi).trans_le (coordinate_square_le_sum x i)

theorem denominator_nonneg (epsilon : ℝ) (x : Spatial) : 0 ≤ denominator epsilon x :=
  add_nonneg (sq_nonneg _) (spatialSquare_nonneg _)

theorem denominator_pos_regularized (epsilon : ℝ) (he : epsilon ≠ 0) (x : Spatial) :
    0 < denominator epsilon x :=
  add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero he) (spatialSquare_nonneg _)

theorem denominator_pos_off_origin (epsilon : ℝ) (x : Spatial) (hx : x ≠ 0) :
    0 < denominator epsilon x :=
  add_pos_of_nonneg_of_pos (sq_nonneg _) (spatialSquare_pos x hx)

theorem spatialSquare_update (x : Spatial) (i : Fin 3) (t : ℝ) :
    spatialSquare (Function.update x i t) = t^2+spatialSquare x-(x i)^2 := by
  fin_cases i <;> simp [spatialSquare,Fin.sum_univ_succ] <;> ring

theorem spatialSquare_continuous : Continuous spatialSquare :=
  continuous_finset_sum _ (fun i _ => (continuous_apply i).pow 2)

theorem denominator_continuous (epsilon : ℝ) : Continuous (denominator epsilon) :=
  continuous_const.add spatialSquare_continuous

theorem coordinate_norm_sq_le_sum (x : Spatial) : ‖x‖^2 ≤ spatialSquare x := by
  have hs := spatialSquare_nonneg x
  have hn : ‖x‖ ≤ Real.sqrt (spatialSquare x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro i
    rw [Real.norm_eq_abs]
    apply (Real.le_sqrt (abs_nonneg _) hs).mpr
    rw [sq_abs]
    exact coordinate_square_le_sum x i
  nlinarith [Real.sq_sqrt hs,Real.sqrt_nonneg (spatialSquare x),norm_nonneg x]

theorem denominator_smooth (epsilon : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (denominator epsilon) := by
  unfold denominator spatialSquare
  exact contDiff_const.add (ContDiff.sum (fun i _ => (contDiff_apply ℝ ℝ i).pow 2))

theorem newton_smooth (epsilon : ℝ) (he : epsilon ≠ 0) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (newton epsilon) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (Real.contDiffAt_rpow_const_of_ne
    (denominator_pos_regularized epsilon he x).ne').comp x
      (denominator_smooth epsilon).contDiffAt

end KWNewtonKernel
