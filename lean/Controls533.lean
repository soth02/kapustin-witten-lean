import Compose533
import Controls528
set_option autoImplicit false
noncomputable section
namespace KWS4S5R3
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511 KWRepair528
open scoped ContDiff Topology ENNReal

noncomputable def negativeConstant (n : ℕ) (_p : Point) : ℝ := -(n : ℝ)
noncomputable def zeroConstant (_n : ℕ) (_p : Point) : ℝ := 0

theorem negativeConstant_smooth (n : ℕ) : ContDiff ℝ (∞ : WithTop ℕ∞) (negativeConstant n) :=
  contDiff_const

theorem negativeConstant_holder (n : ℕ) (p q : Point) :
    |negativeConstant n p-negativeConstant n q| = 0 := by
  simp [negativeConstant]

/-- R2 statement-level negation: Holder seminorm zero does not control exp values. -/
theorem drop_sup_false : ¬ ∃ C : ℝ, ∀ n : ℕ,
    |Real.exp (-2 * negativeConstant n fixturePoint)| ≤ C := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have he := Real.add_one_le_exp (2 * (n : ℝ))
  have hc := hC n
  simp only [negativeConstant, mul_neg, neg_mul, neg_neg, abs_of_pos (Real.exp_pos _)] at hc
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem bounded_twin : ∃ C : ℝ, ∀ n : ℕ,
    |Real.exp (-2 * zeroConstant n fixturePoint)| ≤ C := by
  exact ⟨1, by intro n; simp [zeroConstant]⟩

/-- R3 tests the step-3 interface on a named nonconstant fixture, conditional on that step. -/
theorem linear_fixture_composition (hcomp : Step3Composition) :
    ∃ B : ℝ, CH 0 (fun p => -coefficient p * Real.exp (-2*linearFixture p))
      (eBall (0,0,2) 1) ∧
    chNorm 0 (fun p => -coefficient p * Real.exp (-2*linearFixture p))
      (eBall (0,0,2) 1) ≤ ENNReal.ofReal B := by
  have hH : eClosedBall (0,0,2) 1 ⊆ scalarHalfSpace :=
    closed_ball_in_halfSpace _ _ (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := (eClosedBall_compact (0,0,2) 1 (by norm_num)).exists_bound_of_continuousOn
    (f := linearFixture) linear_fixture_smooth.continuous.continuousOn
  obtain ⟨D, hD, hd⟩ := (KWS4S5.smooth_CH linearFixture linear_fixture_smooth
    (0,0,2) 1 (by norm_num) 1).2 0 (by omega)
  obtain ⟨B, hB⟩ := hcomp (0,0,2) 1 (by norm_num) hH (max C 0) D (le_max_right _ _) hD
  refine ⟨B, hB _ _ linear_fixture_smooth.continuous.continuousOn ?_ ?_ (fun p hp => rfl)⟩
  · intro p hp
    exact (by simpa using hC p (eBall_subset_closed _ _ hp) : |linearFixture p| ≤ C).trans (le_max_left C 0)
  · intro p hp q hq
    simpa only [norm_jet0_sub] using hd p (eBall_subset_closed _ _ hp) q (eBall_subset_closed _ _ hq)
end KWS4S5R3
