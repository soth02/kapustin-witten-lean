import Head511
set_option autoImplicit false
noncomputable section
namespace KWEHead511
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff

noncomputable def bump (c : Point) (r : ℝ) (p : Point) : ℝ := r^2+1-sqDist p c
noncomputable def epsilon (n : ℕ) : ℝ := 1 / ((n:ℝ) * ((radius n)^2+2))
noncomputable def lower (lo : Point → ℝ) (n : ℕ) (p : Point) : ℝ :=
  lo p - epsilon n * bump (center n) (radius n) p
noncomputable def upper (hi : Point → ℝ) (n : ℕ) (p : Point) : ℝ :=
  hi p + epsilon n * bump (center n) (radius n) p

/-- One elementary KWEJoin467.residual for W480 S2, with its exact concrete functions.
No PDE import is hidden in this proposition. -/
noncomputable def StrictBarrierStep : Prop :=
  ∀ lo hi : Point → ℝ, BarrierHyp lo hi → ∀ n : ℕ, 2 ≤ n →
    ContDiffOn ℝ 2 (lower lo n) scalarHalfSpace ∧
    ContDiffOn ℝ 2 (upper hi n) scalarHalfSpace ∧
    ∀ p ∈ eClosedBall (center n) (radius n),
      6 * epsilon n ≤ KWEJoin467.residual (lower lo n) p ∧
      KWEJoin467.residual (upper hi n) p ≤ -(6 * epsilon n) ∧
      |lower lo n p-lo p| < 1/(n:ℝ) ∧ |upper hi n p-hi p| < 1/(n:ℝ)

theorem second_quadratic (A B c t : ℝ) :
    deriv (deriv (fun x : ℝ => A+B*(x-c)^2)) t = 2*B := by
  have hd : deriv (fun x : ℝ => A+B*(x-c)^2) = fun x => B*(2*(x-c)) := by
    funext x
    have hh := ((hasDerivAt_const x A).add
      ((((hasDerivAt_id x).sub_const c).pow 2).const_mul B)).deriv
    simpa using hh
  rw [hd]
  have hh := ((((hasDerivAt_id t).sub_const c).const_mul 2).const_mul B).deriv
  simpa [mul_comm] using hh

theorem lap_quadratic (A B : ℝ) (c p : Point) :
    classicalLap (fun q => A+B*sqDist q c) p = 6*B := by
  have hC : ContDiff ℝ 2 (fun q : Point => A+B*sqDist q c) := by
    unfold sqDist
    have hx : ContDiff ℝ 2 (fun q : Point => q.1) := contDiff_fst
    have hw : ContDiff ℝ 2 (fun q : Point => q.2.1) := contDiff_fst.comp contDiff_snd
    have hy : ContDiff ℝ 2 (fun q : Point => q.2.2) := contDiff_snd.comp contDiff_snd
    exact contDiff_const.add (contDiff_const.mul ((((hx.sub contDiff_const).pow 2).add
      ((hw.sub contDiff_const).pow 2)).add ((hy.sub contDiff_const).pow 2)))
  rw [← (rlap isOpen_univ hC.contDiffOn (Set.mem_univ p)).1]
  have hx : xSlice (fun q => A+B*sqDist q c) p =
      (fun t => (A+B*((p.2.1-c.2.1)^2+(p.2.2-c.2.2)^2))+B*(t-c.1)^2) := by
    funext t; dsimp [xSlice, sqDist]; ring
  have hw : wSlice (fun q => A+B*sqDist q c) p =
      (fun t => (A+B*((p.1-c.1)^2+(p.2.2-c.2.2)^2))+B*(t-c.2.1)^2) := by
    funext t; dsimp [wSlice, sqDist]; ring
  have hy : ySlice (fun q => A+B*sqDist q c) p =
      (fun t => (A+B*((p.1-c.1)^2+(p.2.1-c.2.1)^2))+B*(t-c.2.2)^2) := by
    funext t; dsimp [ySlice, sqDist]; ring
  simp only [laplacian, hx, hw, hy, second_quadratic]
  ring

theorem bump_lap (c : Point) (r : ℝ) (p : Point) : classicalLap (bump c r) p = -6 := by
  have he : bump c r = fun q => (r^2+1)+(-1)*sqDist q c := by
    funext q; unfold bump; ring
  rw [he, lap_quadratic]
  ring

theorem C3_slack_mutant :
    ¬ 7 * epsilon 5 ≤ KWEJoin467.residual (lower (fun _ => 0) 5) (4,0,5) := by
  have he : lower (fun _ => 0) 5 =
      (fun q => -(epsilon 5)*((radius 5)^2+1)+(epsilon 5)*sqDist q (center 5)) := by
    funext q; unfold lower bump; ring
  rw [he]
  unfold KWEJoin467.residual
  rw [lap_quadratic, coefficient_eq]
  norm_num [epsilon, radius]

theorem C3_point_in_ball : ((4,0,5):Point) ∈ eClosedBall (center 5) (radius 5) := by
  norm_num [eClosedBall, center, radius, sqDist]

-- Pure order/exponential part of S2, after the concrete Laplacian shift.
theorem residual_lower_bound (q l b e dl : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hl : 0 ≤ dl + q*Real.exp (-2*l)) :
    6*e ≤ (dl+6*e)+q*Real.exp (-2*(l-e*b)) := by
  have harg : -2*l ≤ -2*(l-e*b) := by nlinarith [mul_nonneg he hb]
  have hmono := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hq
  linarith

theorem residual_upper_bound (q u b e du : ℝ) (hq : 0 ≤ q) (hb : 0 ≤ b)
    (he : 0 ≤ e) (hu : du + q*Real.exp (-2*u) ≤ 0) :
    (du-6*e)+q*Real.exp (-2*(u+e*b)) ≤ -(6*e) := by
  have harg : -2*(u+e*b) ≤ -2*u := by nlinarith [mul_nonneg he hb]
  have hmono := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hq
  linarith
end KWEHead511
