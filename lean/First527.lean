import Residual523
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
set_option autoImplicit false
open Set Filter KWGT231MinA
open scoped Topology
namespace KWGT231Min527

theorem second_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : ContDiffAt ℝ 2 f s) (hg : ContDiffAt ℝ 2 g s) :
    deriv (deriv (fun t => f t + g t)) s = deriv (deriv f) s + deriv (deriv g) s := by
  have he : deriv (fun t => f t + g t) =ᶠ[𝓝 s] fun t => deriv f t + deriv g t := by
    filter_upwards [hf.eventually (by norm_num), hg.eventually (by norm_num)] with t ht hu
    exact deriv_add (ht.differentiableAt (by norm_num)) (hu.differentiableAt (by norm_num))
  rw [he.deriv_eq]
  exact deriv_add
    (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))
    (((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num))

noncomputable def quad (R e : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  e * (R^2 - (x 0^2 + x 1^2 + x 2^2))

theorem quad_reg (R e : ℝ) : ContDiff ℝ 2 (quad R e) := by
  unfold quad
  exact contDiff_const.mul (contDiff_const.sub
    (((contDiff_apply ℝ ℝ 0).pow 2).add ((contDiff_apply ℝ ℝ 1).pow 2) |>.add
      ((contDiff_apply ℝ ℝ 2).pow 2)))

theorem quad_first (R e : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    deriv (fun t => quad R e (Function.update x i t)) = fun t => -(2*e*t) := by
  funext t
  fin_cases i <;>
    simp only [quad, Function.update, Fin.reduceFinMk, Fin.isValue, dite_true, dite_false,
      show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
      show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] <;>
    rw [deriv_const_mul, deriv_const_sub] <;>
    simp [deriv_add_const, deriv_const_add, deriv_pow] <;> ring

theorem quad_second (R e : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    d2 (quad R e) i x = -2*e := by
  unfold d2
  rw [quad_first]
  simpa using (((hasDerivAt_id (x i)).const_mul (2*e)).neg).deriv

theorem claplace_perturb {R : ℝ} (e : ℝ) {v : (Fin 3 → ℝ) → ℝ}
    {x : Fin 3 → ℝ} (hx : x ∈ HalfBall R) (hv : ContDiffOn ℝ 2 v (HalfBall R)) :
    claplace (perturb R e v) x = claplace v x - 6*e := by
  have hc : ContDiffAt ℝ 2 v x := (hv x hx).contDiffAt ((halfBall_open R).mem_nhds hx)
  have hadd (i : Fin 3) : d2 (perturb R e v) i x = d2 v i x + d2 (quad R e) i x := by
    unfold d2 perturb
    change deriv (deriv (fun t => v (Function.update x i t) + quad R e (Function.update x i t))) (x i) = _
    apply second_add
    · have h : ContDiffAt ℝ 2 v (Function.update x i (x i)) := by simpa using hc
      exact h.comp (x i) (contDiff_update 2 x i).contDiffAt
    · exact (quad_reg R e).contDiffAt.comp (x i) (contDiff_update 2 x i).contDiffAt
  simp only [claplace, hadd, quad_second, Finset.sum_add_distrib]
  simp [Fin.sum_univ_succ]
  <;> ring
end KWGT231Min527
