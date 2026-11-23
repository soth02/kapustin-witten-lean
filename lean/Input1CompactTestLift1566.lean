import Input1UpperGraphGeometry1547
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Topology.Algebra.Support

/-! Compact disk tests lift to the original upper-sphere Core (card CompactTestLift, 1566).

Route: a compact closed support inside the open unit disk lies in a smaller ball of radius
`r' ∈ (0,1)`; on its graph the height is at least `δ = 1 - r'`.  A vertical cutoff `η(q₂)`,
equal to one for `q₂ ≥ δ` and zero for `q₂ ≤ δ/2`, multiplies `F(q₀,q₁)`; this ambient
function is globally smooth, its closed support on the sphere stays in `{q₂ ≥ δ/2} ⊂ upper`,
and its graph trace equals `F` (η = 1 on the support of F, F = 0 off it). -/
set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff

namespace Input1CompactTestLift1566
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

/-- The linear disk projection `q ↦ (q₀,q₁)`, written with the body of `diskCoordinates`. -/
noncomputable def diskProj (q : Space) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0, q 1]

theorem diskProj_val (p : Sphere) : diskProj p.val = diskCoordinates p := rfl

theorem contDiff_diskProj : ContDiff ℝ ∞ diskProj := by
  unfold diskProj
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp
  apply contDiff_pi.2
  intro i
  fin_cases i
  · exact (show Space →L[ℝ] ℝ from EuclideanSpace.proj (0 : Fin 3)).contDiff
  · exact (show Space →L[ℝ] ℝ from EuclideanSpace.proj (1 : Fin 3)).contDiff

/-- Node `gap`: a compact closed support in the open disk lies in a strictly smaller ball. -/
theorem support_radius_gap (F : E → V) (hsupp : tsupport F ⊆ B) :
    ∃ r ∈ Ioo (0 : ℝ) 1, tsupport F ⊆ ball (0 : E) r := by
  have hball : tsupport F ⊆ ball (0 : E) 1 := by
    intro x hx
    have := hsupp hx
    simpa [RegularDistribution1545.B, Metric.mem_ball, dist_zero_right] using this
  exact exists_pos_lt_subset_ball one_pos (isClosed_tsupport F) hball

theorem sq_sum_lt_of_mem_ball (z : E) (r : ℝ) (hz : z ∈ ball (0 : E) r) :
    z 0 ^ 2 + z 1 ^ 2 < r ^ 2 := by
  have hn : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
  have hsq : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]
    simp [Fin.sum_univ_succ]
  have h0 : 0 ≤ ‖z‖ := norm_nonneg z
  nlinarith

/-- Node `gap`, height form: on the graph of the support the height is at least `1 - r`. -/
theorem height_ge_of_mem_ball (z : E) (hzB : z ∈ B) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ ball (0 : E) r) : 1 - r ≤ height z := by
  have hs := sq_sum_lt_of_mem_ball z r hz
  have hh := height_sq z hzB
  have hpos := height_pos z hzB
  obtain ⟨hr0, hr1⟩ := hr
  by_contra hlt
  push_neg at hlt
  have h1 : height z ^ 2 < (1 - r) ^ 2 := by nlinarith
  nlinarith

/-- The explicit vertical cutoff: one for `t ≥ 1 - r`, zero for `t ≤ (1 - r)/2`. -/
noncomputable def cutoff (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ContDiffBump (1 : ℝ) :=
  ⟨r, (1 + r) / 2, hr.1, by linarith [hr.2]⟩

theorem cutoff_one (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : 1 - r ≤ t) (ht1 : t ≤ 1) :
    cutoff r hr t = 1 := by
  apply (cutoff r hr).one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith : t - 1 ≤ 0)]
  change -(t - 1) ≤ r
  linarith

theorem cutoff_zero (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (t : ℝ) (ht : t ≤ (1 - r) / 2) :
    cutoff r hr t = 0 := by
  apply (cutoff r hr).zero_of_le_dist
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.1, hr.2] : t - 1 ≤ 0)]
  change (1 + r) / 2 ≤ -(t - 1)
  linarith

/-- The ambient lift `q ↦ η(q₂) • F(q₀,q₁)` on Euclidean three-space. -/
noncomputable def ambientLift (F : E → V) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (q : Space) : V :=
  cutoff r hr (q 2) • F (diskProj q)

/-- Node `cutoff`: the ambient lift is globally smooth. -/
theorem contDiff_ambientLift (F : E → V) (hF : ContDiff ℝ ∞ F) (r : ℝ)
    (hr : r ∈ Ioo (0 : ℝ) 1) : ContDiff ℝ ∞ (ambientLift F r hr) := by
  have hb : ContDiff ℝ ∞ (fun t : ℝ => cutoff r hr t) := (cutoff r hr).contDiff
  have hc : ContDiff ℝ ∞ (fun q : Space => q 2) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff
  exact (hb.comp hc).smul (hF.comp contDiff_diskProj)

/-- The sphere trace of the ambient lift. -/
noncomputable def liftFun (F : E → V) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) (p : Sphere) : V :=
  ambientLift F r hr p.val

theorem liftFun_support (F : E → V) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    tsupport (liftFun F r hr) ⊆ {p : Sphere | (1 - r) / 2 ≤ tau p} := by
  apply closure_minimal
  · intro p hp
    by_contra h
    have ht : tau p < (1 - r) / 2 := lt_of_not_ge h
    have hz : cutoff r hr (p.val 2) = 0 := cutoff_zero r hr (p.val 2) (le_of_lt ht)
    exact hp (by simp [liftFun, ambientLift, hz])
  · exact isClosed_le continuous_const continuous_tau

/-- Node `core`, Core membership of the explicit lift (no premise on F beyond smoothness). -/
theorem liftFun_isCore (F : E → V) (hF : ContDiff ℝ ∞ F) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
    IsCore (liftFun F r hr) := by
  refine ⟨⟨ambientLift F r hr, contDiff_ambientLift F hF r hr, fun p => rfl⟩,
    HasCompactSupport.of_compactSpace _, ?_⟩
  intro p hp
  have h := liftFun_support F r hr hp
  change (1 - r) / 2 ≤ tau p at h
  change 0 < tau p
  linarith [hr.2]

theorem height_le_one (z : E) (hzB : z ∈ B) : height z ≤ 1 := by
  have hh := height_sq z hzB
  have hpos := height_pos z hzB
  nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]

/-- Node `core`, graph restriction of the explicit lift. -/
theorem liftFun_graph (F : E → V) (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (hrad : tsupport F ⊆ ball (0 : E) r) (z : B) :
    liftFun F r hr (graph z) = F z.val := by
  change cutoff r hr (height z.val) • F (diskProj (graph z).val) = F z.val
  rw [diskProj_val, diskCoordinates_graph]
  by_cases hz : z.val ∈ tsupport F
  · have hge := height_ge_of_mem_ball z.val z.property r hr (hrad hz)
    rw [cutoff_one r hr _ hge (height_le_one z.val z.property), one_smul]
  · rw [image_eq_zero_of_nmem_tsupport hz, smul_zero]

/-- **Target.** Every smooth compactly supported disk test with closed support in the open
unit disk is the graph restriction of an original Core section. -/
theorem compact_test_lift (F : E → V) (hF : ContDiff ℝ ∞ F) (hcompact : HasCompactSupport F)
    (hsupp : tsupport F ⊆ B) :
    ∃ φ : Core, ∀ z : B, φ.val (graph z) = F z.val := by
  obtain ⟨r, hr, hrad⟩ := support_radius_gap F hsupp
  exact ⟨⟨liftFun F r hr, liftFun_isCore F hF r hr⟩, liftFun_graph F r hr hrad⟩

end Input1CompactTestLift1566
