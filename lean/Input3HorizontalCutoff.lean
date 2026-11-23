import Input3PeriodSlabEstimate
import HordSmoothLatticePeriodization109
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3Localization

noncomputable def bump1 (s : ℝ) : ℝ := Real.smoothTransition (4*(s+5/2))*Real.smoothTransition (4*(5/2-s))
noncomputable def cutoff (p : Point) : ℝ := ∏ j : Fin 3, bump1 (p j.castSucc)
noncomputable def coef (i : Fin 4) (p : Point) := fderiv ℝ cutoff p (Pi.single i 1)

theorem bump1_smooth : ContDiff ℝ ∞ bump1 := by
  unfold bump1
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.add contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  unfold cutoff
  exact contDiff_prod (fun j _ => bump1_smooth.comp (contDiff_apply ℝ ℝ j.castSucc))

theorem coef_smooth (i : Fin 4) : ContDiff ℝ ∞ (coef i) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ cutoff) := cutoff_smooth.fderiv_right (by simp)
  exact h.clm_apply contDiff_const

theorem cutoff_one {p : Point} (hp : ∀ j : Fin 3, |p j.castSucc|≤9/4) : cutoff p=1 := by
  apply Finset.prod_eq_one
  intro j _
  have h := abs_le.mp (hp j)
  rw [bump1,Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le (by linarith),one_mul]

theorem cutoff_zero {p : Point} {j : Fin 3} (hp : 5/2≤|p j.castSucc|) : cutoff p=0 := by
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rcases le_abs.mp hp with h|h
  · rw [bump1,Real.smoothTransition.zero_of_nonpos (show 4*(5/2-p j.castSucc)≤0 by linarith),mul_zero]
  · rw [bump1,Real.smoothTransition.zero_of_nonpos (show 4*(p j.castSucc+5/2)≤0 by linarith),zero_mul]

theorem core {p : Point} (hp : ∀ j : Fin 3, |p j.castSucc|≤2) : cutoff =ᶠ[𝓝 p] fun _ => 1 := by
  have ho : IsOpen {q : Point | ∀ j : Fin 3, |q j.castSucc|<9/4} := by
    simp only [Set.setOf_forall];exact isOpen_iInter_of_finite (fun j => isOpen_lt (continuous_apply j.castSucc).abs continuous_const)
  apply eventuallyEq_of_mem (ho.mem_nhds (show p∈_ from fun j => lt_of_le_of_lt (hp j) (by norm_num)))
  intro q hq;exact cutoff_one (fun j => (hq j).le)

theorem shift_slab {v : Point} (hv : v 3=0) {p : Point} (hp : p∈Slab) : p+v∈Slab := by
  change 0<p 3+v 3 ∧ p 3+v 3<4;simpa only [hv,add_zero] using hp

theorem compact_coefficients (b : Point → ℝ) (h : ContDiff ℝ ∞ b) :
    ∃ K : ℝ, 0≤K ∧ (∀ p∈Q0box 0, |b p|≤K) ∧
      ∀ p∈Q0box 0, ∀ q∈Q0box 0, |b p-b q|≤K*dist p q := by
  let D := Metric.closedBall (0:Point) 5
  have hm {p : Point} (hp : p∈Q0box 0) : p∈D := by
    rw [Metric.mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤5)).mpr
    intro i;rw [Real.norm_eq_abs,abs_le]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change -(5:ℝ)≤p 3 ∧ p 3≤5;constructor <;> linarith [hp.2.1,hp.2.2]
    · have H := hp.1 j;norm_num [a] at H
      constructor <;> linarith [H.1,H.2]
  obtain ⟨S,hS⟩ := (isCompact_closedBall (0:Point) 5).exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨L,hL⟩ := (isCompact_closedBall (0:Point) 5).exists_bound_of_continuousOn (h.continuous_fderiv (by simp)).continuousOn
  let K := max 0 (max S L)
  refine ⟨K,le_max_left ..,fun p hp => (hS p (hm hp)).trans ((le_max_left ..).trans (le_max_right ..)),?_⟩
  intro p hp q hq
  have H := (convex_closedBall (0:Point) 5).norm_image_sub_le_of_norm_fderiv_le (fun z _ => (h.differentiable (by simp)) z)
    hL (hm hq) (hm hp)
  exact H.trans (mul_le_mul_of_nonneg_right ((le_max_right S L).trans (le_max_right ..)) (norm_nonneg _))

end Input3Localization
