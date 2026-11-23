import Ball459
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace KWP7Ball459

-- The concrete potential in 083 P7. Real integrals are totalized; the supplier
-- below is UNPROVED, and no integral identity is inferred without that supplier.
noncomputable def newton (f : Space → ℝ) (x : Space) : ℝ :=
  -(∫ z in Metric.ball (0 : Space) 1, lap f z / (4 * Real.pi * ‖x - z‖))

noncomputable def HarmonicBall (v : Space → ℝ) : Prop :=
  ContinuousOn v (Metric.closedBall 0 1) ∧
  ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧
  ∀ x ∈ Metric.ball (0 : Space) 1, lap v x = 0

-- First missing analytic supplier, not a theorem of this packet.
noncomputable def HarmonicGradientProp : Prop :=
  ∀ (v : Space → ℝ) (M : ℝ), 0 ≤ M → HarmonicBall v →
    (∀ x ∈ Metric.closedBall (0 : Space) 1, |v x| ≤ M) →
    ‖fderiv ℝ v 0‖ ≤ 3 * M

-- Second missing analytic supplier. The potential is fixed by an integral,
-- not existentially chosen to make the estimate hold.
noncomputable def NewtonPotentialProp : Prop :=
  ∀ (f : Space → ℝ) (M0 M2 : ℝ), BallData f 0 1 M0 M2 →
    DifferentiableAt ℝ (newton f) 0 ∧
    HarmonicBall (fun x => f x - newton f x) ∧
    (∀ x ∈ Metric.closedBall (0 : Space) 1, |newton f x| ≤ M2 / 2) ∧
    ‖fderiv ℝ (newton f) 0‖ ≤ M2

theorem p7_of_two_suppliers (hH : HarmonicGradientProp)
    (hN : NewtonPotentialProp) : P7BallProp := by
  intro f M0 M2 hd
  obtain ⟨hdN, hHarm, hNsize, hNgrad⟩ := hN f M0 M2 hd
  rcases hd with ⟨U, hU, hBU, hf, hM0, hM2, hb0, hb2⟩
  have hdf : DifferentiableAt ℝ f 0 :=
    (hf.differentiableOn (by norm_num)).differentiableAt
      (hU.mem_nhds (hBU (by simp)))
  have hbound : ∀ x ∈ Metric.closedBall (0 : Space) 1,
      |f x - newton f x| ≤ M0 + M2 / 2 := by
    intro x hx
    exact (abs_sub (f x) (newton f x)).trans (add_le_add (hb0 x hx) (hNsize x hx))
  have hgrad := hH (fun x => f x - newton f x) (M0 + M2 / 2)
    (by positivity) hHarm hbound
  rw [fderiv_sub hdf hdN] at hgrad
  have htri := norm_add_le (fderiv ℝ f 0 - fderiv ℝ (newton f) 0)
    (fderiv ℝ (newton f) 0)
  rw [sub_add_cancel] at htri
  linarith

theorem coord_harmonic : HarmonicBall coord := by
  exact ⟨coord.continuous.continuousOn, coord.contDiff.contDiffOn,
    fun x _ => coord_lap x⟩

theorem newton_coord (x : Space) : newton coord x = 0 := by
  simp [newton, coord_lap]

end KWP7Ball459
