import Dictionary499
set_option autoImplicit false
noncomputable section
namespace KWE2505
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff Topology

theorem bounded_quarter {d D : ℝ} (hd : 0 ≤ d) (hD : d ≤ D) :
    d ≤ max D 1 * d ^ (1/4 : ℝ) := by
  by_cases h : d ≤ 1
  · have hpow : d ≤ d ^ (1/4 : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' hd h (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (1/4:ℝ) ≤ 1)
    exact hpow.trans (le_mul_of_one_le_left (Real.rpow_nonneg hd _) (le_max_right _ _))
  · have hpow := Real.one_le_rpow (le_of_not_ge h) (by norm_num : (0:ℝ) ≤ 1/4)
    exact hD.trans ((le_max_left D 1).trans (le_mul_of_one_le_right (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_right _ _)) hpow))

theorem sqDist_nonneg (p q : Point) : 0 ≤ sqDist p q := by
  unfold sqDist
  positivity

theorem norm_sub_le_edist (p q : Point) : ‖p-q‖ ≤ Real.sqrt (sqDist p q) := by
  have hs := Real.sq_sqrt (sqDist_nonneg p q)
  change Real.sqrt (sqDist p q)^2 = (p.1-q.1)^2 + (p.2.1-q.2.1)^2 + (p.2.2-q.2.2)^2 at hs
  have h0 := Real.sqrt_nonneg (sqDist p q)
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
  constructor
  · exact (abs_le.mpr ⟨by nlinarith [sq_nonneg (p.2.1-q.2.1),sq_nonneg (p.2.2-q.2.2)], by nlinarith [sq_nonneg (p.2.1-q.2.1),sq_nonneg (p.2.2-q.2.2)]⟩)
  · constructor <;> apply abs_le.mpr <;> constructor <;>
      nlinarith [sq_nonneg (p.1-q.1),sq_nonneg (p.2.1-q.2.1),sq_nonneg (p.2.2-q.2.2)]

theorem ball_subset_closedBall (a : Point) {r : ℝ} (hr : 0 ≤ r) :
    eClosedBall a r ⊆ Metric.closedBall a r := by
  intro p hp
  have hp' : sqDist p a ≤ r^2 := hp
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact (norm_sub_le_edist p a).trans ((Real.sqrt_le_iff).mpr ⟨hr,hp'⟩)

theorem ball_compact (a : Point) {r : ℝ} (hr : 0 ≤ r) : IsCompact (eClosedBall a r) := by
  apply (isCompact_closedBall a r).of_isClosed_subset
  · apply isClosed_le _ continuous_const
    unfold sqDist
    fun_prop
  · exact ball_subset_closedBall a hr

theorem ball_convex (a : Point) (r : ℝ) : Convex ℝ (eClosedBall a r) := by
  intro p hp q hq t u ht hu htu
  change sqDist (t • p + u • q) a ≤ r^2
  change sqDist p a ≤ r^2 at hp
  change sqDist q a ≤ r^2 at hq
  simp only [sqDist, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  have h := mul_nonneg ht hu
  have h1 := mul_nonneg h (sq_nonneg (p.1-q.1))
  have h2 := mul_nonneg h (sq_nonneg (p.2.1-q.2.1))
  have h3 := mul_nonneg h (sq_nonneg (p.2.2-q.2.2))
  have huval : u = 1-t := by linarith
  subst u
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hp), mul_nonneg hu (sub_nonneg.mpr hq)]
end KWE2505
