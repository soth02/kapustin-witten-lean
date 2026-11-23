import S4525
set_option autoImplicit false
noncomputable section
namespace KWS4S5
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499 KWEHead511
open scoped ContDiff

theorem product_dist_le_euclidean (p q : Point) : dist p q ≤ Real.sqrt (sqDist p q) := by
  have hs : 0 ≤ sqDist p q := by unfold sqDist; positivity
  have hsq := Real.sq_sqrt hs
  have hpos := Real.sqrt_nonneg (sqDist p q)
  simp only [Prod.dist_eq, Real.dist_eq, max_le_iff]
  unfold sqDist at *
  constructor
  · rw [abs_le]; constructor <;> nlinarith only [hsq, hpos, sq_nonneg (p.2.1-q.2.1), sq_nonneg (p.2.2-q.2.2)]
  · constructor
    · rw [abs_le]; constructor <;> nlinarith only [hsq, hpos, sq_nonneg (p.1-q.1), sq_nonneg (p.2.2-q.2.2)]
    · rw [abs_le]; constructor <;> nlinarith only [hsq, hpos, sq_nonneg (p.1-q.1), sq_nonneg (p.2.1-q.2.1)]

theorem euclidean_closed_subset (a : Point) (r : ℝ) (hr : 0 ≤ r) :
    eClosedBall a r ⊆ Metric.closedBall a r := by
  intro p hp
  apply (product_dist_le_euclidean p a).trans
  exact (Real.sqrt_le_iff).2 ⟨hr, hp⟩

theorem smooth_CH (f : Point → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (a : Point) (r : ℝ) (hr : 0 ≤ r) (k : ℕ) : CH k f (eClosedBall a r) := by
  refine ⟨(contDiff_infty.mp hf k).contDiffOn, ?_⟩
  intro j _
  have hg : ContDiff ℝ 1 (iteratedFDeriv ℝ j f) :=
    (contDiff_infty.mp hf (j+1)).iteratedFDeriv_right (by simp only [Nat.cast_add, Nat.cast_one, add_comm]; exact le_rfl)
  have hd : Continuous (fderiv ℝ (iteratedFDeriv ℝ j f)) :=
    hg.continuous_fderiv (by norm_num)
  obtain ⟨D, hD⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn (f := fderiv ℝ (iteratedFDeriv ℝ j f)) hd.continuousOn
  obtain ⟨M, hM⟩ := (isCompact_closedBall a r).exists_bound_of_continuousOn (f := iteratedFDeriv ℝ j f) hg.continuous.continuousOn
  refine ⟨max D 0 + 2 * max M 0, by positivity, ?_⟩
  intro p hp q hq
  have hp' := euclidean_closed_subset a r hr hp
  have hq' := euclidean_closed_subset a r hr hq
  have hlip := (convex_closedBall a r).norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => (hg.differentiable (by norm_num)) x) hD hq' hp'
  have he := product_dist_le_euclidean p q
  rw [dist_eq_norm] at he
  have hn : 0 ≤ Real.sqrt (sqDist p q) := Real.sqrt_nonneg _
  have hpow : 0 ≤ (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := Real.rpow_nonneg hn _
  by_cases hsmall : Real.sqrt (sqDist p q) ≤ 1
  · have hpw := Real.self_le_rpow_of_le_one hn hsmall (by norm_num : (1/4:ℝ) ≤ 1)
    calc
      ‖iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j f q‖ ≤ D * ‖p-q‖ := hlip
      _ ≤ max D 0 * ‖p-q‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ max D 0 * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := mul_le_mul_of_nonneg_left (he.trans hpw) (le_max_right _ _)
      _ ≤ (max D 0 + 2 * max M 0) * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hpow
  · have hpw := Real.one_le_rpow (le_of_lt (lt_of_not_ge hsmall)) (by norm_num : (0:ℝ) ≤ 1/4)
    calc
      ‖iteratedFDeriv ℝ j f p - iteratedFDeriv ℝ j f q‖ ≤ ‖iteratedFDeriv ℝ j f p‖ + ‖iteratedFDeriv ℝ j f q‖ := norm_sub_le _ _
      _ ≤ 2 * max M 0 := by linarith [hM p hp', hM q hq', le_max_left M 0]
      _ ≤ (max D 0 + 2 * max M 0) * (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ) := by nlinarith [le_max_right D 0, le_max_right M 0]

theorem s4_fixed (hE : E1Bdd480) (lo hi L U : Point → ℝ)
    (n : ℕ) (hn : 2 ≤ n) (hpair : KWJoin515.SmoothPair lo hi n L U) :
    ∃ v : Point → ℝ, CH 2 v (eClosedBall (center n) (radius n)) ∧
      (∀ p ∈ eBall (center n) (radius n), residual v p = 0) ∧
      (∀ p ∈ eClosedBall (center n) (radius n), L p ≤ v p ∧ v p ≤ U p) := by
  exact s4_of_admission hE lo hi L U n hn hpair
    (smooth_CH L hpair.1 _ _ (radius_pos n hn).le 2)
    (smooth_CH U hpair.2.1 _ _ (radius_pos n hn).le 2)
end KWS4S5
