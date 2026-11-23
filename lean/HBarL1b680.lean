import Algebra680
set_option autoImplicit false
noncomputable section
namespace KWHBarL1b680
open KWCoordinateLaplacian KWTargetApproximation KWScalarEnd124

theorem signs_at (d : Data) (C : ℝ) (ha : 0 < d.a) (hC : 4*d.a ≤ C)
    (p : Point) (hy : 0 < p.2.2) (hr : 4*d.a ≤ rad p.1 p.2.1 p.2.2) :
    (-6*d.a^2 / rad p.1 p.2.1 p.2.2^4 +
      (q d p * Real.exp (-2*g d.a C p) - rho2 p^2) / f p^2 ≤ 0) ∧
    (0 ≤ 6*d.a^2 / rad p.1 p.2.1 p.2.2^4 +
      (q d p * Real.exp (2*g d.a C p) - rho2 p^2) / f p^2) := by
  obtain ⟨hr0, ha2, hgb⟩ := radial_bounds d.a C _ ha hC hr
  have hrsq : (rad p.1 p.2.1 p.2.2)^2 = rho2 p + p.2.2^2 := by
    dsimp [rad, rho2]
    exact Real.sq_sqrt (by positivity)
  have hs : 0 ≤ rho2 p := by dsimp [rho2]; positivity
  have hg : 0 ≤ g d.a C p := by
    change 0 ≤ C / rad p.1 p.2.1 p.2.2 - 3*d.a^2 / rad p.1 p.2.1 p.2.2^2
    nlinarith [sq_pos_of_pos hr0, sq_nonneg d.a]
  by_cases hv : (rad p.1 p.2.1 p.2.2)^2 ≤ 2*p.2.2^2
  · exact vertical_algebra (d.a^2) (rho2 p) p.2.2 _ (f p) (q d p) (g d.a C p)
      (sq_nonneg _) hs hy hr0 hrsq ha2 hv rfl (q_nonneg d p) (q_bounds d p) hg
  · have hh : (rad p.1 p.2.1 p.2.2)^2 ≤ 2*rho2 p := by linarith
    have hs0 : 0 < rho2 p := by nlinarith [sq_pos_of_pos hr0]
    have hsmall : 2*d.a^2 ≤ rho2 p := by nlinarith
    have hbig : 2*d.a^2 ≤ g d.a C p * rho2 p := by
      change 13*d.a^2 ≤ g d.a C p * (rad p.1 p.2.1 p.2.2)^2 at hgb
      nlinarith [mul_nonneg hg (show 0 ≤ 2*rho2 p-(rad p.1 p.2.1 p.2.2)^2 by linarith), sq_nonneg d.a]
    obtain ⟨hp,hm⟩ := horizontal_exp (rho2 p) (d.a^2) (g d.a C p) (q d p)
      hs0 (sq_nonneg _) hsmall hg hbig (q_bounds d p)
    have hfp : 0 ≤ f p^2 := sq_nonneg _
    have hterm : 0 ≤ 6*d.a^2 / (rad p.1 p.2.1 p.2.2)^4 := by positivity
    constructor
    · have hn : (q d p * Real.exp (-2*g d.a C p)-rho2 p^2)/f p^2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hfp
      simp only [neg_mul, neg_div] at *
      linarith
    · have hn : 0 ≤ (q d p * Real.exp (2*g d.a C p)-rho2 p^2)/f p^2 :=
        div_nonneg (by linarith) hfp
      linarith

theorem plus_sign : PlusSign := fun d C ha hC p hy hr => (signs_at d C ha hC p hy hr).1
theorem minus_sign : MinusSign := fun d C ha hC p hy hr => (signs_at d C ha hC p hy hr).2

-- The logarithm argument matches u2 by ring algebra; this is no jet assertion.
theorem f_u2 (p : Point) : u2 p.1 p.2.1 p.2.2 = Real.log (f p) := by
  unfold u2 f rho2
  congr 1
  ring
end KWHBarL1b680
