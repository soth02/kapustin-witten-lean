import ScalarBoxComparison
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

noncomputable section
open Set Filter MeasureTheory KWCoordinateLaplacian KWRLap453 KWEJoin467
open scoped Topology ContDiff
namespace KWScalarBox

noncomputable def first (v : Point) (f : Point → ℝ) (x : Point) := fderiv ℝ f x v
noncomputable def second (v : Point) (f : Point → ℝ) (x : Point) := fderiv ℝ (fderiv ℝ f) x v v

private theorem first_c1 {f : Point → ℝ} {x : Point} (h : ContDiffAt ℝ 2 f x) (v : Point) :
    ContDiffAt ℝ 1 (first v f) x :=
  (h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).clm_apply contDiffAt_const

private theorem twice {f : Point → ℝ} {x : Point} (h : ContDiffAt ℝ 2 f x) (v : Point) :
    first v (first v f) x = second v f x := by
  unfold first second
  rw [fderiv_clm_apply ((h.fderiv_right (by norm_num : (1:WithTop ℕ∞)+1 ≤ 2)).differentiableAt (by norm_num))
    (differentiableAt_const v)]
  simp

private theorem zero_off {f : Point → ℝ} {x : Point} (hx : x ∉ tsupport f) (v : Point) :
    f x = 0 ∧ first v f x = 0 ∧ second v f x = 0 := by
  have h := fderiv_of_not_mem_tsupport (𝕜 := ℝ) hx
  have h' := fderiv_of_not_mem_tsupport (𝕜 := ℝ) (f := fderiv ℝ f)
    (fun he => hx (tsupport_fderiv_subset ℝ he))
  exact ⟨image_eq_zero_of_nmem_tsupport hx,by simp [first,h],by simp [second,h']⟩

private theorem second_cont {f : Point → ℝ} (h : ContDiff ℝ 2 f) (v : Point) :
    Continuous (second v f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have h0 := h1.continuous_fderiv (by norm_num)
  exact (h0.clm_apply continuous_const).clm_apply continuous_const

theorem lap_cont {f : Point → ℝ} (h : ContDiff ℝ 2 f) : Continuous (classicalLap f) :=
  ((second_cont h _).add (second_cont h _)).add (second_cont h _)

theorem lap_zero_off {f : Point → ℝ} {p : Point} (hp : p ∉ tsupport f) : classicalLap f p = 0 := by
  change second _ f p + second _ f p + second _ f p = 0
  rw [(zero_off hp _).2.2,(zero_off hp _).2.2,(zero_off hp _).2.2,add_zero,add_zero]

private theorem green_direction {K : Set Point} {u φ : Point → ℝ} (h : ContDiffOn ℝ 2 u (interior K))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ interior K) (v : Point) :
    ∫ x, (u x * second v φ x - φ x * second v u x) = 0 := by
  let F : Point → ℝ := fun x => u x * first v φ x - φ x * first v u x
  have hzero (x : Point) (hx : x ∉ tsupport φ) : F x = 0 := by
    simp [F,(zero_off hx v).1,(zero_off hx v).2.1]
  have hsub : tsupport F ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra he
    exact hx (hzero x he)
  have hF : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hu := h.contDiffAt (isOpen_interior.mem_nhds (hs hx))
      exact ((hu.of_le (by norm_num)).mul (first_c1 hφ.contDiffAt v)).sub
        ((hφ.contDiffAt.of_le (by norm_num)).mul (first_c1 hu v))
    · exact contDiffAt_const.congr_of_eventuallyEq
        ((not_mem_tsupport_iff_eventuallyEq.mp (fun h' => hx (hsub h'))))
  have hcF : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport F) hsub
  have hdF : Integrable (first v F) := by
    have hh : HasCompactSupport (first v F) := hcF.fderiv_apply ℝ v
    exact ((hF.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport hh
  have hInt : (∫ x, first v F x) = 0 := by
    letI : (volume : Measure Point).IsAddHaarMeasure := by
      change ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure
      infer_instance
    have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure Point))
      (f := fun _ => (1:ℝ)) (g := F) (v := v)
      (by simp) (by simpa [first] using hdF)
      (by simpa using hF.continuous.integrable_of_hasCompactSupport hcF)
      (differentiable_const _) (hF.differentiable (by norm_num))
    simpa [first] using hh
  rw [← hInt]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ tsupport φ
    · have hu := h.contDiffAt (isOpen_interior.mem_nhds (hs hx))
      have hdu := hu.differentiableAt (by norm_num)
      have hdφ := hφ.contDiffAt (x := x) |>.differentiableAt (by norm_num)
      have hu1 := (first_c1 hu v).differentiableAt (by norm_num)
      have hφ1 := (first_c1 (hφ.contDiffAt (x := x)) v).differentiableAt (by norm_num)
      change _ = fderiv ℝ (fun x => u x * first v φ x - φ x * first v u x) x v
      rw [fderiv_sub (hdu.mul hφ1) (hdφ.mul hu1), fderiv_mul hdu hφ1, fderiv_mul hdφ hu1]
      simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
      change _ = u x * first v (first v φ) x + first v φ x * first v u x -
        (φ x * first v (first v u) x + first v u x * first v φ x)
      rw [twice hu,twice hφ.contDiffAt]; ring
    · have hFx := (zero_off (fun he => hx (hsub he)) v).2.1
      simp [hFx,(zero_off hx v).1,(zero_off hx v).2.2]

/-- The compact test integrand uses the coefficient and sign of the physical scalar equation. -/
noncomputable def weakIntegrand (u φ : Point → ℝ) (p : Point) : ℝ :=
  u p * classicalLap φ p + coefficient p * Real.exp (-2*u p) * φ p

theorem weak_zero_off {φ : Point → ℝ} {p : Point} (hp : p ∉ tsupport φ) (u : Point → ℝ) :
    weakIntegrand u φ p = 0 := by
  simp [weakIntegrand,lap_zero_off hp,image_eq_zero_of_nmem_tsupport hp]

private theorem dir_integrable {K : Set Point} {u φ : Point → ℝ} (h : ContDiffOn ℝ 2 u (interior K))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ interior K) (v : Point) :
    Integrable (fun x => u x * second v φ x - φ x * second v u x) := by
  let g : Point → ℝ := fun x => u x * second v φ x - φ x * second v u x
  have hsub : tsupport g ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra he
    exact hx (by simp [g,(zero_off he v).1,(zero_off he v).2.2])
  have hcont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ tsupport φ
    · have hu := h.contDiffAt (isOpen_interior.mem_nhds (hs hx))
      have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (by norm_num)
      have h0 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ u)) x := h1.fderiv_right (by norm_num)
      exact (hu.continuousAt.mul (second_cont hφ v).continuousAt).sub
        (hφ.continuous.continuousAt.mul ((h0.clm_apply (contDiffAt_const (c := v))).clm_apply (contDiffAt_const (c := v))).continuousAt)
    · exact continuousAt_const.congr
        (not_mem_tsupport_iff_eventuallyEq.mp (fun he => hx (hsub he))).symm
  exact hcont.integrable_of_hasCompactSupport (hc.of_isClosed_subset (isClosed_tsupport g) hsub)

theorem green_zero {K : Set Point} {u φ : Point → ℝ} (h : ContDiffOn ℝ 2 u (interior K))
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ interior K) :
    ∫ x, (u x * classicalLap φ x - φ x * classicalLap u x) = 0 := by
  let g (v : Point) (x : Point) := u x * second v φ x - φ x * second v u x
  let a : Point := (1,0,0)
  let b : Point := (0,1,0)
  let c : Point := (0,0,1)
  have eq (x : Point) : u x * classicalLap φ x - φ x * classicalLap u x = (g a x + g b x) + g c x := by
    change u x * (second a φ x + second b φ x + second c φ x) -
      φ x * (second a u x + second b u x + second c u x) = _
    dsimp only [g]
    ring
  calc
    _ = ∫ x, (g a x + g b x) + g c x := integral_congr_ae (Eventually.of_forall eq)
    _ = 0 := by
      have ig (v : Point) : Integrable (g v) := dir_integrable h hφ hc hs v
      have iab : Integrable (fun x => g a x + g b x) := (ig a).add (ig b)
      have iz (v : Point) : (∫ x, g v x) = 0 := green_direction h hφ hc hs v
      rw [integral_add iab (ig c), integral_add (ig a) (ig b), iz a, iz b, iz c]
      norm_num

theorem finite_green {K : Set Point} {u φ : Point → ℝ} (h : TrappedOn K u)
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ interior K) :
    ∫ x, weakIntegrand u φ x = 0 := by
  rw [← green_zero h.regular hφ hc hs]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ tsupport φ
    · have e := h.equation x (hs hx)
      unfold KWEJoin467.residual at e
      unfold weakIntegrand
      linear_combination φ x * e
    · simp [weak_zero_off hx,lap_zero_off hx,image_eq_zero_of_nmem_tsupport hx]

end KWScalarBox
