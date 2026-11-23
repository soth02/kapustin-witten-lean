import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace KWP7Ball459

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

-- Trace of the second Frechet derivative in the standard orthonormal basis.
noncomputable def lap (f : Space → ℝ) (x : Space) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ (fderiv ℝ f) x) (axis i) (axis i)

noncomputable def BallData (f : Space → ℝ) (Q : Space) (rho M0 M2 : ℝ) : Prop :=
  ∃ U : Set Space, IsOpen U ∧ Metric.closedBall Q rho ⊆ U ∧
    ContDiffOn ℝ 2 f U ∧ 0 ≤ M0 ∧ 0 ≤ M2 ∧
    (∀ x ∈ Metric.closedBall Q rho, |f x| ≤ M0) ∧
    (∀ x ∈ Metric.closedBall Q rho, |lap f x| ≤ M2)

noncomputable def P7BallProp : Prop :=
  ∀ (f : Space → ℝ) (M0 M2 : ℝ), BallData f 0 1 M0 M2 →
    ‖fderiv ℝ f 0‖ ≤ 3 * M0 + (5 / 2) * M2

noncomputable def P7ScaledProp : Prop :=
  ∀ (f : Space → ℝ) (Q : Space) (rho M0 M2 : ℝ), 0 < rho →
    BallData f Q rho M0 M2 →
    rho * ‖fderiv ℝ f Q‖ ≤ 3 * M0 + (5 / 2) * rho ^ 2 * M2

noncomputable def coord : Space →L[ℝ] ℝ := EuclideanSpace.proj 0

theorem coord_deriv (x : Space) : fderiv ℝ coord x = coord :=
  coord.fderiv

theorem coord_lap (x : Space) : lap coord x = 0 := by
  have h : fderiv ℝ (coord : Space → ℝ) = fun _ => coord := funext coord_deriv
  simp [lap, h]

theorem coord_norm : ‖coord‖ = 1 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    simpa [coord] using (PiLp.norm_apply_le x (0 : Fin 3))
  · have h := coord.le_opNorm (axis 0)
    simpa [coord, axis, EuclideanSpace.norm_single] using h

theorem coord_data : BallData coord 0 1 1 0 := by
  refine ⟨Set.univ, isOpen_univ, Set.subset_univ _, coord.contDiff.contDiffOn,
    by norm_num, by norm_num, ?_, ?_⟩
  · intro x hx
    have h : ‖x‖ ≤ 1 := by simpa using hx
    have hx0 : |coord x| ≤ ‖x‖ := by
      simpa [coord, Real.norm_eq_abs] using (PiLp.norm_apply_le x (0 : Fin 3))
    exact hx0.trans h
  · intro x hx
    simp [coord_lap]

theorem coord_p7 : BallData coord 0 1 1 0 ∧ lap coord 0 = 0 ∧
    ‖fderiv ℝ coord 0‖ = 1 ∧
    ‖fderiv ℝ coord 0‖ ≤ 3 * (1 : ℝ) + (5 / 2) * 0 := by
  rw [coord_deriv, coord_norm]
  exact ⟨coord_data, coord_lap 0, rfl, by norm_num⟩

end KWP7Ball459
