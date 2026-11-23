import Input3CutHmuTransport
import Cut443
open KWTargetPerturbation KWMW268 KWOneSided419 KWFmu370 KWFprime255 KWHmu396 KWCut443
open Set Filter
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedCut

/-- Smooth continuations through the floor of the two scalar changes in chart weights. -/
noncomputable def ratio (y : ℝ) := if y<1/2 then 1 else rS y/rS1 y
noncomputable def scale (y : ℝ) := if y<1/2 then 1 else rS1 y/y
noncomputable def mult (μ y : ℝ) := (ratio y)^μ

theorem ratio_low {y : ℝ} (h : y<1) : ratio y=1 := by
  unfold ratio
  split
  · rfl
  · rw [rS_lo (by linarith),rS1_lo h.le,div_self (by linarith)]
theorem scale_low {y : ℝ} (h : y<1) : scale y=1 := by
  unfold scale
  split
  · rfl
  · rw [rS1_lo h.le,div_self (by linarith)]

theorem ratio_eq {y : ℝ} (hy : 0<y) : ratio y=rS y/rS1 y := by
  by_cases h : y<1/2
  · rw [ratio_low (by linarith),rS_lo (by linarith),rS1_lo (by linarith),div_self hy.ne']
  · exact if_neg h

theorem scale_eq {y : ℝ} (hy : 0<y) : scale y=rS1 y/y := by
  by_cases h : y<1/2
  · rw [scale_low (by linarith),rS1_lo (by linarith),div_self hy.ne']
  · exact if_neg h

theorem ratio_smooth {y : ℝ} (h4 : y<4) : ContDiffAt ℝ ∞ ratio y ∧ 0<ratio y := by
  by_cases h : y<1
  · have he : ratio =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := (eventually_lt_nhds h).mono (fun _ h => ratio_low h)
    exact ⟨contDiffAt_const.congr_of_eventuallyEq he,by rw [ratio_low h]; norm_num⟩
  · have hy : 0<y := by linarith
    have he : ratio =ᶠ[𝓝 y] (fun u => rS u/rS1 u) := (eventually_gt_nhds hy).mono (fun _ h => ratio_eq h)
    exact ⟨(rS_contDiff.contDiffAt.div rS1_contDiff.contDiffAt (rS1_pos hy).ne').congr_of_eventuallyEq he,
      by rw [ratio_eq hy]; exact div_pos (rS_pos hy h4) (rS1_pos hy)⟩

theorem smooth_scale (y : ℝ) : ContDiffAt ℝ ∞ scale y := by
  by_cases h : y<1
  · have he : scale =ᶠ[𝓝 y] (fun _ => (1:ℝ)) := (eventually_lt_nhds h).mono (fun _ h => scale_low h)
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hy : 0<y := by linarith
    have he : scale =ᶠ[𝓝 y] (fun u => rS1 u/u) := (eventually_gt_nhds hy).mono (fun _ h => scale_eq h)
    exact (rS1_contDiff.contDiffAt.div contDiffAt_id hy.ne').congr_of_eventuallyEq he

theorem smooth_mult (μ : ℝ) {y : ℝ} (h4 : y<4) : ContDiffAt ℝ ∞ (mult μ) y :=
  (Real.contDiffAt_rpow_const_of_ne (p:=μ) (ratio_smooth h4).2.ne').comp y (ratio_smooth h4).1

theorem smooth_derivative {g : ℝ → ℝ} (hg : ∀ y : ℝ, y<4 → ContDiffAt ℝ ∞ g y)
    {y : ℝ} (hy : y<4) : ContDiffAt ℝ ∞ (deriv g) y := by
  have h : ContDiffOn ℝ ∞ g (Iio 4) := fun u hu => (hg u hu).contDiffWithinAt
  exact ((h.deriv_of_isOpen isOpen_Iio (m:=∞) (by simp)) y hy).contDiffAt (Iio_mem_nhds hy)

theorem coeff_laws {g : ℝ → ℝ} (hg : ∀ y : ℝ, y<4 → ContDiffAt ℝ ∞ g y) :
    ∃ L : ℝ, 0≤L ∧ (∀ y∈Icc (0:ℝ) 3, |g y|≤L) ∧
    ∀ y∈Icc (0:ℝ) 3, ∀ z∈Icc (0:ℝ) 3, |g y-g z|≤L*|y-z| := by
  have c0 : ContinuousOn g (Icc (0:ℝ) 3) := fun y hy => (hg y (by linarith [hy.2])).continuousAt.continuousWithinAt
  have c1 : ContinuousOn (deriv g) (Icc (0:ℝ) 3) := fun y hy =>
    (smooth_derivative hg (by linarith [hy.2])).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn c0
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn c1
  let K := max 0 (max A B)
  have ha : A≤K := (le_max_left ..).trans (le_max_right ..)
  have hb : B≤K := (le_max_right ..).trans (le_max_right ..)
  refine ⟨K,le_max_left ..,fun u hu => (hA u hu).trans ha,?_⟩
  intro y hy z hz
  have HH := (convex_Icc (0:ℝ) 3).norm_image_sub_le_of_norm_deriv_le
    (fun u hu => (hg u (by linarith [hu.2])).differentiableAt (by simp))
    (fun u hu => (hB u hu).trans hb) hz hy
  simpa only [Real.norm_eq_abs] using HH

end Input3OneSidedCut
