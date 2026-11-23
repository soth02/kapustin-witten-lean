import LogSmooth
import Input2LogCutoffProps573
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Support

set_option autoImplicit false

open Metric
open scoped ContDiff

namespace Input2JoinMembership584

theorem cutoff_core_membership {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (χ : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hχ : ∀ (j : ℕ) (x : EuclideanSpace ℝ (Fin 3)), χ j x =
      Real.smoothTransition
          ((Real.log (x 0 ^ 2 + x 1 ^ 2) + 4 * ((j : ℝ) + 1)) / (2 * ((j : ℝ) + 1))) *
        Real.smoothTransition
          (2 * Real.exp (4 * ((j : ℝ) + 1)) * (x 0 ^ 2 + x 1 ^ 2) - 1))
    (f : EuclideanSpace ℝ (Fin 3) → F) (hf : ContDiff ℝ ∞ f)
    (hsupp : tsupport (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        f (n : EuclideanSpace ℝ (Fin 3))) ⊆
      {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
    (j : ℕ) :
    ContDiff ℝ ∞ (fun x => ((χ j x : ℝ) : ℂ) • f x) ∧
    tsupport (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        ((χ j (n : EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ) • f (n : EuclideanSpace ℝ (Fin 3))) ⊆
      {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) ∧ (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3) < 1} := by
  have hsm : ContDiff ℝ ∞ (fun x => ((χ j x : ℝ) : ℂ) • f x) := by
    simpa only [Complex.coe_smul] using
      (Input2LogCutoff573.log_cutoff_smooth χ hχ j).smul hf
  refine ⟨hsm, ?_⟩
  let a : ℝ := Real.exp (-(4 * ((j : ℝ) + 1))) / 2
  have ha : 0 < a := div_pos (Real.exp_pos _) (by norm_num)
  have hc : Continuous (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      (n : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (n : EuclideanSpace ℝ (Fin 3)) 1 ^ 2) :=
    (((continuous_apply 0).comp continuous_subtype_val).pow 2).add
      (((continuous_apply 1).comp continuous_subtype_val).pow 2)
  have hcut : tsupport (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((χ j (n : EuclideanSpace ℝ (Fin 3)) : ℝ) : ℂ)) ⊆
      {n | a ≤ (n : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (n : EuclideanSpace ℝ (Fin 3)) 1 ^ 2} := by
    apply closure_minimal ?_ (isClosed_le continuous_const hc)
    intro n hn
    by_contra hh
    have hz := (Input2LogCutoffProps573.log_cutoff_props χ hχ).2.2.1 j n (le_of_not_ge hh)
    exact hn (by simp [hz])
  intro n hn
  have hl := hsupp (tsupport_smul_subset_right _ _ hn)
  have hr := hcut (tsupport_smul_subset_left _ _ hn)
  have hnorm : ‖(n : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simpa only [mem_sphere_zero_iff_norm] using n.property
  have hs : (n : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
      (n : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 + (n : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq] at hnorm
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hnorm
    have hh := congrArg (fun t : ℝ => t ^ 2) hnorm
    dsimp only at hh
    rw [Real.sq_sqrt (by positivity)] at hh
    simpa only [one_pow] using hh
  exact ⟨hl, by dsimp only [Set.mem_setOf_eq] at hr ⊢; nlinarith [sq_nonneg ((n : EuclideanSpace ℝ (Fin 3)) 2 - 1)]⟩


end Input2JoinMembership584
