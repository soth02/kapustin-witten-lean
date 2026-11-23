import Comparison651
set_option autoImplicit false
noncomputable section
namespace KWComparison651
open Set KWCoordinateLaplacian KWQuadraticPerturbation

theorem barrier_q_nonnegative (s : ℝ) (hs0 : -1 ≤ s) (hs1 : s ≤ 1) :
    0 ≤ 1+s-s^2/4+s^4/4 := by
  have hs2 : s^2 ≤ 1 := by nlinarith
  have ht : s^2*(1-s) ≤ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hs2)]
  have hf : 0 ≤ 1-s^2*(1-s)/4 := by linarith
  have he : 1+s-s^2/4+s^4/4 = (1+s)*(1-s^2*(1-s)/4) := by ring
  rw [he]
  exact mul_nonneg (by linarith) hf

theorem barrier_q_upper_cap (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    1 ≤ 1+s-s^2/4+s^4/4 := by
  have hs2 : s^2 ≤ s := by nlinarith
  nlinarith [sq_nonneg (s^2)]

theorem harmonicBarrier_continuous : Continuous harmonicBarrier := by
  unfold harmonicBarrier
  fun_prop

theorem zero_regular (p : Point) : SliceRegular (fun _ => (0 : ℝ)) p := by
  have he : (fun _ : ℝ => (0 : ℝ)) = quartic 0 0 0 0 := by funext t; simp [quartic]
  change SliceRegular1 (fun _ => (0 : ℝ)) p.1 ∧
    SliceRegular1 (fun _ => (0 : ℝ)) p.2.1 ∧ SliceRegular1 (fun _ => (0 : ℝ)) p.2.2
  rw [he]
  exact ⟨quartic_regular _ _ _ _ _, quartic_regular _ _ _ _ _, quartic_regular _ _ _ _ _⟩

theorem zero_laplacian (p : Point) : laplacian (fun _ => (0 : ℝ)) p = 0 := by
  change deriv (deriv (fun _ : ℝ => (0 : ℝ))) p.1 +
    deriv (deriv (fun _ : ℝ => (0 : ℝ))) p.2.1 +
    deriv (deriv (fun _ : ℝ => (0 : ℝ))) p.2.2 = 0
  simp only [deriv_const', add_zero]

/-- Euclidean squared-radius ball, not the tuple's supremum-norm ball. -/
def roundClosed (R : ℝ) : Set Point := {p | normSq p ≤ R^2}

theorem roundClosed_compact (R : ℝ) (hR : 0 ≤ R) : IsCompact (roundClosed R) := by
  have hc : IsClosed (roundClosed R) := isClosed_le normSq_continuous continuous_const
  apply (isCompact_closedBall (0 : Point) R).of_isClosed_subset hc
  intro p hp
  have hsq : p.1^2+p.2.1^2+p.2.2^2 ≤ R^2 := hp
  have hx : |p.1| ≤ R := by nlinarith [sq_abs p.1, sq_nonneg p.2.1, sq_nonneg p.2.2, abs_nonneg p.1]
  have hw : |p.2.1| ≤ R := by nlinarith [sq_abs p.2.1, sq_nonneg p.1, sq_nonneg p.2.2, abs_nonneg p.2.1]
  have hy : |p.2.2| ≤ R := by nlinarith [sq_abs p.2.2, sq_nonneg p.1, sq_nonneg p.2.1, abs_nonneg p.2.2]
  simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    max_le_iff] using And.intro hx (And.intro hw hy)

theorem round_boundary_eq (R : ℝ) (p : Point) (hp : p ∈ roundClosed R \ interior (roundClosed R)) :
    normSq p = R^2 := by
  apply le_antisymm hp.1
  by_contra hn
  have ht : normSq p < R^2 := lt_of_not_ge hn
  have hopen : IsOpen {q : Point | normSq q < R^2} := isOpen_lt normSq_continuous continuous_const
  have hsub : {q : Point | normSq q < R^2} ⊆ roundClosed R := by
    intro q hq
    change normSq q ≤ R^2
    change normSq q < R^2 at hq
    exact le_of_lt hq
  exact hp.2 (interior_maximal hsub hopen ht)

theorem harmonicBarrier_nonnegative (p : Point) (hp : normSq p ≤ 1) :
    0 ≤ harmonicBarrier p := by
  have hh := compact_positive_comparison (roundClosed 1) (roundClosed_compact 1 (by norm_num))
    (fun _ => (0 : ℝ)) harmonicBarrier continuousOn_const harmonicBarrier_continuous.continuousOn
    (fun q _ _ => ⟨zero_regular q, (harmonicBarrier_jets q).1⟩)
    (fun q hq => by
      have hsq : q.1^2+q.2.1^2+q.2.2^2 = 1 := by
        simpa only [normSq, one_pow] using round_boundary_eq 1 q hq
      rw [barrier_sphere q hsq]
      apply barrier_q_nonnegative
      · nlinarith [sq_nonneg q.1, sq_nonneg q.2.1]
      · nlinarith [sq_nonneg q.1, sq_nonneg q.2.1])
    (fun q _ _ => by rw [(harmonicBarrier_jets q).2, zero_laplacian])
  exact hh p (by simpa only [roundClosed, mem_setOf_eq, one_pow] using hp)

theorem harmonicBarrier_top : harmonicBarrier (0,0,1) = 2 := by norm_num [harmonicBarrier]
theorem harmonicBarrier_bottom : harmonicBarrier (0,0,-1) = 0 := by norm_num [harmonicBarrier]
theorem harmonicBarrier_equator : harmonicBarrier (1,0,0) = 1 := by norm_num [harmonicBarrier]

/-- Single constant mutation of the actual polynomial, not an unrelated numerical test. -/
noncomputable def wrongCenterBarrier (p : Point) : ℝ := harmonicBarrier p + 1/30

theorem center_contraction_mutant : ¬ wrongCenterBarrier (0,0,0) < 1 := by
  norm_num [wrongCenterBarrier, harmonicBarrier]

end KWComparison651
