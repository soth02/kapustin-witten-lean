import Strict511
import Assembly532
set_option autoImplicit false
noncomputable section
namespace KWFixture709
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff

noncomputable def a : Point := (0, 0, 2)
noncomputable def lo : Point → ℝ := fun _ => -1
noncomputable def hi : Point → ℝ := fun p => 113 * (1 - sqDist p a)
noncomputable def g : Point → ℝ := fun _ => 0

theorem ball_halfSpace : eClosedBall a 1 ⊆ scalarHalfSpace := by
  intro p hp
  dsimp [eClosedBall, sqDist, a] at hp
  change 0 < p.2.2
  nlinarith [sq_nonneg p.1, sq_nonneg p.2.1]

theorem hi_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) hi := by
  have hx : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => p.1) := contDiff_fst
  have hw : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => p.2.2) := contDiff_snd.comp contDiff_snd
  exact contDiff_const.mul (contDiff_const.sub ((((hx.sub contDiff_const).pow 2).add
    ((hw.sub contDiff_const).pow 2)).add ((hy.sub contDiff_const).pow 2)))

theorem lo_CH : CH 2 lo (eClosedBall a 1) :=
  KWE2505.contDiff_succ_localCH (k := 2) contDiffOn_const a 1 (by norm_num) ball_halfSpace

theorem hi_CH : CH 2 hi (eClosedBall a 1) :=
  KWE2505.smooth_localCH hi_smooth.contDiffOn 2 a 1 (by norm_num) ball_halfSpace

theorem hi_nonneg {p : Point} (hp : p ∈ eClosedBall a 1) : 0 ≤ hi p := by
  change sqDist p a ≤ 1^2 at hp
  dsimp [hi]
  nlinarith

theorem coefficient_bounds {p : Point} (hp : p ∈ eClosedBall a 1) :
    0 ≤ coefficient p ∧ coefficient p ≤ 676 := by
  dsimp [eClosedBall, sqDist, a] at hp
  have hx : -1 ≤ p.1 ∧ p.1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg p.2.1, sq_nonneg (p.2.2 - 2)]
  have hA : (p.1-4)^2+p.2.1^2 ≤ 26 := by nlinarith [sq_nonneg (p.2.2-2)]
  have hB : (p.1+4)^2+p.2.1^2 ≤ 26 := by nlinarith [sq_nonneg (p.2.2-2)]
  have hA0 : 0 ≤ (p.1-4)^2+p.2.1^2 := by positivity
  have hB0 : 0 ≤ (p.1+4)^2+p.2.1^2 := by positivity
  rw [coefficient_eq]
  exact ⟨mul_nonneg hA0 hB0, by nlinarith [mul_le_mul hA hB hB0 (by norm_num : (0:ℝ) ≤ 26)]⟩

theorem lo_lap (p : Point) : classicalLap lo p = 0 := by
  have he : lo = fun q : Point => (-1 : ℝ) + 0 * sqDist q a := by funext q; simp [lo]
  rw [he, lap_quadratic]
  norm_num

theorem hi_lap (p : Point) : classicalLap hi p = -678 := by
  have he : hi = fun q : Point => (113 : ℝ) + (-113) * sqDist q a := by
    funext q; dsimp [hi]; ring
  rw [he, lap_quadratic]
  norm_num

theorem lo_residual {p : Point} (hp : p ∈ eClosedBall a 1) : 0 ≤ residual lo p := by
  unfold KWEJoin467.residual
  rw [lo_lap]
  exact add_nonneg (by norm_num) (mul_nonneg (coefficient_bounds hp).1 (Real.exp_pos _).le)

theorem hi_residual_strict {p : Point} (hp : p ∈ eClosedBall a 1) : residual hi p ≤ -2 := by
  have he : Real.exp (-2 * hi p) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [hi_nonneg hp])
  have hb := coefficient_bounds hp
  have hm := mul_le_mul_of_nonneg_left he hb.1
  unfold KWEJoin467.residual
  rw [hi_lap]
  nlinarith

theorem sphere_values {p : Point} (hp : p ∈ eSphere a 1) : lo p = -1 ∧ g p = 0 ∧ hi p = 0 := by
  change sqDist p a = 1^2 at hp
  simp [lo, g, hi, hp]

-- The type below is byte-copied from the residual conjunction quoted by review 701.
theorem complete_antecedent :
  ∃ a : Point, ∃ r : ℝ, ∃ lo hi g : Point → ℝ, 0 < r ∧ eClosedBall a r ⊆ scalarHalfSpace ∧
  CH 2 lo (eClosedBall a r) ∧ CH 2 hi (eClosedBall a r) ∧ ContDiff ℝ (∞ : WithTop ℕ∞) g ∧
  (∀ p ∈ eClosedBall a r, lo p ≤ hi p) ∧ (∀ p ∈ eBall a r, 0 ≤ residual lo p) ∧
  (∀ p ∈ eBall a r, residual hi p ≤ 0) ∧ (∀ p ∈ eSphere a r, lo p ≤ g p ∧ g p ≤ hi p) := by
  refine ⟨a, 1, lo, hi, g, by norm_num, ball_halfSpace, lo_CH, hi_CH, contDiff_const, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hh := hi_nonneg hp
    dsimp [lo]
    linarith
  · intro p hp
    exact lo_residual (show p ∈ eClosedBall a 1 from le_of_lt (show sqDist p a < 1^2 from hp))
  · intro p hp
    exact (hi_residual_strict (show p ∈ eClosedBall a 1 from le_of_lt (show sqDist p a < 1^2 from hp))).trans (by norm_num)
  · intro p hp
    rcases sphere_values hp with ⟨hl, hg, hh⟩
    rw [hl, hg, hh]
    norm_num

theorem center_in_open : a ∈ eBall a 1 := by norm_num [eBall, sqDist, a]
theorem bottom_on_sphere : ((0,0,1) : Point) ∈ eSphere a 1 := by norm_num [eSphere, sqDist, a]
theorem bottom_in_closed : ((0,0,1) : Point) ∈ eClosedBall a 1 := by norm_num [eClosedBall, sqDist, a]
theorem bottom_not_open : ((0,0,1) : Point) ∉ eBall a 1 := by norm_num [eBall, sqDist, a]
theorem origin_not_closed : ((0,0,0) : Point) ∉ eClosedBall a 1 := by norm_num [eClosedBall, sqDist, a]
theorem center_values : lo a = -1 ∧ hi a = 113 ∧ g a = 0 := by norm_num [lo, hi, g, a, sqDist]
theorem hi_outside_negative : hi (0,0,0) = -339 := by norm_num [hi, sqDist, a]

theorem lo_residual_center_pos : 0 < residual lo a := by
  unfold KWEJoin467.residual
  rw [lo_lap, coefficient_eq]
  norm_num [a, lo]
  positivity

-- C3: flip only the lower-residual sign, at the same complete fixture.
theorem mutant_lower_sign_rejected : ¬ (∀ p ∈ eBall a 1, residual lo p ≤ 0) := by
  intro h
  exact (not_le_of_gt lo_residual_center_pos) (h a center_in_open)

-- Companion C3: flip only the upper-residual sign at the same fixture.
theorem mutant_upper_sign_rejected : ¬ (∀ p ∈ eBall a 1, 0 ≤ residual hi p) := by
  intro h
  have hh := hi_residual_strict (show a ∈ eClosedBall a 1 from le_of_lt (show sqDist a a < 1^2 from center_in_open))
  have hm := h a center_in_open
  linarith

#print axioms complete_antecedent
#print axioms mutant_lower_sign_rejected
#print axioms mutant_upper_sign_rejected
end KWFixture709
