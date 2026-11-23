import Geometry505
set_option autoImplicit false
noncomputable section
namespace KWE2505
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff Topology

theorem ball_edist_bound (a : Point) {r : ℝ} (hr : 0 ≤ r)
    {p q : Point} (hp : p ∈ eClosedBall a r) (hq : q ∈ eClosedBall a r) :
    Real.sqrt (sqDist p q) ≤ 6*r := by
  have hp' := ball_subset_closedBall a hr hp
  have hq' := ball_subset_closedBall a hr hq
  rw [Metric.mem_closedBall, dist_eq_norm] at hp' hq'
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at hp' hq'
  obtain ⟨hp1,hp2,hp3⟩ := hp'
  obtain ⟨hq1,hq2,hq3⟩ := hq'
  rw [abs_le] at hp1 hp2 hp3 hq1 hq2 hq3
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · unfold sqDist
    have h1 : (p.1-q.1)^2 ≤ (2*r)^2 := by nlinarith
    have h2 : (p.2.1-q.2.1)^2 ≤ (2*r)^2 := by nlinarith
    have h3 : (p.2.2-q.2.2)^2 ≤ (2*r)^2 := by nlinarith
    nlinarith [sq_nonneg r]

theorem c2_localCH0 {f : Point → ℝ} (hf : ContDiffOn ℝ 2 f scalarHalfSpace) :
    LocalCH 0 f := by
  intro a r hr hH
  have hc := (hf.continuousOn_fderiv_of_isOpen isOpen_scalarHalfSpace (by norm_num)).mono hH
  obtain ⟨C,hC⟩ := (ball_compact a hr.le).exists_bound_of_continuousOn hc
  have hL : ∀ p ∈ eClosedBall a r, ∀ q ∈ eClosedBall a r,
      ‖f p-f q‖ ≤ max C 0 * ‖p-q‖ := by
    intro p hp q hq
    exact (ball_convex a r).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hf.differentiableOn (by norm_num) x (hH hx)).differentiableAt (isOpen_scalarHalfSpace.mem_nhds (hH hx)))
      (fun x hx => (hC x hx).trans (le_max_left _ _)) hq hp
  refine ⟨(hf.of_le (by norm_num)).mono hH, ?_⟩
  intro j hj
  have hj0 : j = 0 := by omega
  subst j
  refine ⟨max C 0 * max (6*r) 1, mul_nonneg (le_max_right _ _) (le_trans (by norm_num : (0:ℝ) ≤ 1) (le_max_right _ _)), ?_⟩
  intro p hp q hq
  have hb := bounded_quarter (Real.sqrt_nonneg (sqDist p q)) (ball_edist_bound a hr.le hp hq)
  have h := (hL p hp q hq).trans (mul_le_mul_of_nonneg_left ((norm_sub_le_edist p q).trans hb) (le_max_right C 0))
  simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, mul_assoc] using h
end KWE2505
