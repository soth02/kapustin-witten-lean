import AnnularTrace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Algebra.Support
set_option autoImplicit false
open Input1AnnularTrace011
namespace Input1AnnularLift012

/-- The exact support containment forces `chi r = 0` off the closed interval `[1, 2]`. -/
theorem chi_eq_zero_of_not_mem (chi : ℝ → ℝ)
    (hsupp : Function.support chi ⊆ Set.Icc (1 : ℝ) 2) (r : ℝ)
    (hr : r ∉ Set.Icc (1 : ℝ) 2) : chi r = 0 :=
  Function.nmem_support.mp (fun h => hr (hsupp h))

/-- Origin-local zero: the actual lift vanishes on the whole open unit ball (including `y = 0`). -/
theorem lift_eq_zero_of_norm_lt_one (chi : ℝ → ℝ) (g : E → ℝ) (j : Fin 3)
    (hsupp : Function.support chi ⊆ Set.Icc (1 : ℝ) 2) (y : E) (hy : ‖y‖ < 1) :
    (chi ‖y‖ * g (radial y)) • tangent (radial y) j = 0 := by
  rw [chi_eq_zero_of_not_mem chi hsupp ‖y‖ (fun h => absurd h.1 (not_le.mpr hy)),
    zero_mul, zero_smul]

/-- Support radius: the actual lift vanishes outside the closed ball of radius `2`. -/
theorem lift_eq_zero_of_two_lt_norm (chi : ℝ → ℝ) (g : E → ℝ) (j : Fin 3)
    (hsupp : Function.support chi ⊆ Set.Icc (1 : ℝ) 2) (y : E) (hy : 2 < ‖y‖) :
    (chi ‖y‖ * g (radial y)) • tangent (radial y) j = 0 := by
  rw [chi_eq_zero_of_not_mem chi hsupp ‖y‖ (fun h => absurd h.2 (not_le.mpr hy)),
    zero_mul, zero_smul]

/-- Off the origin, the actual lift is `C^1` at the point (no support hypothesis needed). -/
theorem lift_contDiffAt_of_ne_zero (chi : ℝ → ℝ) (g : E → ℝ) (j : Fin 3)
    (hchi : ContDiff ℝ 1 chi) (hg : ContDiff ℝ 1 g) (x : E) (hx : x ≠ 0) :
    ContDiffAt ℝ 1 (fun y : E => (chi ‖y‖ * g (radial y)) • tangent (radial y) j) x := by
  have hn : ContDiffAt ℝ 1 (fun y : E => ‖y‖) x := contDiffAt_norm ℝ hx
  have hinv : ContDiffAt ℝ 1 (fun y : E => ‖y‖⁻¹) x := hn.inv (norm_ne_zero_iff.mpr hx)
  have hrad : ContDiffAt ℝ 1 radial x := by
    have h := hinv.smul (contDiffAt_id (x := x))
    exact h
  have hchi' : ContDiffAt ℝ 1 (fun y : E => chi ‖y‖) x := hchi.contDiffAt.comp x hn
  have hg' : ContDiffAt ℝ 1 (fun y : E => g (radial y)) x := hg.contDiffAt.comp x hrad
  have hcoord : ContDiffAt ℝ 1 (fun y : E => (radial y) j) x :=
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).contDiff.contDiffAt.comp x hrad
  have htan : ContDiffAt ℝ 1 (fun y : E => tangent (radial y) j) x := by
    have h := (contDiffAt_const (c := axis j)).sub (hcoord.smul hrad)
    exact h
  exact (hchi'.mul hg').smul htan

/-- Near any point of the open unit ball the actual lift is eventually zero, hence `C^1`. -/
theorem lift_contDiffAt_of_norm_lt_one (chi : ℝ → ℝ) (g : E → ℝ) (j : Fin 3)
    (hsupp : Function.support chi ⊆ Set.Icc (1 : ℝ) 2) (x : E) (hx : ‖x‖ < 1) :
    ContDiffAt ℝ 1 (fun y : E => (chi ‖y‖ * g (radial y)) • tangent (radial y) j) x := by
  have hev : (fun y : E => (chi ‖y‖ * g (radial y)) • tangent (radial y) j) =ᶠ[nhds x]
      (fun _ : E => (0 : E)) := by
    have hball : Metric.ball (0 : E) 1 ∈ nhds x :=
      Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hx)
    filter_upwards [hball] with y hy
    exact lift_eq_zero_of_norm_lt_one chi g j hsupp y
      (by simpa [Metric.mem_ball, dist_zero_right] using hy)
  exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq hev

theorem annular_lift_c1_compact
    (chi : ℝ → ℝ) (g : E → ℝ) (j : Fin 3)
    (hchi : ContDiff ℝ 1 chi) (hg : ContDiff ℝ 1 g)
    (hsupp : Function.support chi ⊆ Set.Icc (1 : ℝ) 2) :
    ContDiff ℝ 1 (fun y : E => (chi ‖y‖ * g (radial y)) • tangent (radial y) j) ∧
      HasCompactSupport (fun y : E => (chi ‖y‖ * g (radial y)) • tangent (radial y) j) := by
  refine ⟨?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · exact lift_contDiffAt_of_norm_lt_one chi g j hsupp x (by simp [hx])
    · exact lift_contDiffAt_of_ne_zero chi g j hchi hg x hx
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E) 2) ?_
    intro y hy
    have hy' : 2 < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
    exact lift_eq_zero_of_two_lt_norm chi g j hsupp y hy'

end Input1AnnularLift012
