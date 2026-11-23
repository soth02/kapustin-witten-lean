import ActualNormalizedSource
import A3HolderSpace

noncomputable section
namespace KWA3ActualSourceHolderPolynomial
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA3HolderSpace KWActualNormalizedSource Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weight-zero Holder composition with an actual locally Lipschitz finite
map. No differentiability or Holder bound of the composed output is assumed. -/
theorem holder_comp_of_ball_lipschitz {Ω : Set Point} {gamma : ℝ}
    (hΩ : HeightPatch Ω) {f : Point → E} (hf : WeightedHolderOn Ω 0 gamma f) (P : E → F)
    (hP : ∀M : ℝ,0≤M → ∃L : ℝ,0≤L ∧ ∀x y : E,‖x‖≤M → ‖y‖≤M →
      ‖P x-P y‖≤L*‖x-y‖) :
    WeightedHolderOn Ω 0 gamma (fun p => P (f p)) := by
  obtain ⟨C,hC,hval,hdiff⟩ := hf
  simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul] at hval hdiff
  obtain ⟨L,hL,hLip⟩ := hP C hC
  refine ⟨‖P 0‖+L*C,by positivity,?_,?_⟩
  · intro p hp
    simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul]
    have h := hLip (f p) 0 (hval p hp) (by simpa using hC)
    rw [sub_zero] at h
    calc
      ‖P (f p)‖ ≤ ‖P (f p)-P 0‖+‖P 0‖ := by simpa only [sub_add_cancel] using norm_add_le (P (f p)-P 0) (P 0)
      _ ≤ L*C+‖P 0‖ := add_le_add_right (h.trans (mul_le_mul_of_nonneg_left (hval p hp) hL)) _
      _ = _ := add_comm _ _
  · intro p hp q hq hpq
    simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul]
    have h := (hLip (f p) (f q) (hval p hp) (hval q hq)).trans
      (mul_le_mul_of_nonneg_left (hdiff p hp q hq hpq) hL)
    have ht : 0≤(dist p q/p 3)^gamma := Real.rpow_nonneg (div_nonneg dist_nonneg
      (hΩ p hp).1.le) _
    calc
      _ ≤ L*(C*(dist p q/p 3)^gamma) := h
      _ ≤ (‖P 0‖+L*C)*(dist p q/p 3)^gamma := by nlinarith [mul_nonneg (norm_nonneg (P 0)) ht]

/-- A finite smooth map has a Lipschitz constant on each bounded input ball. -/
theorem holder_comp_of_contDiff [ProperSpace E] {Ω : Set Point} {gamma : ℝ}
    (hΩ : HeightPatch Ω) {f : Point → E}
    (hf : WeightedHolderOn Ω 0 gamma f) (P : E → F) (hP : ContDiff ℝ 1 P) :
    WeightedHolderOn Ω 0 gamma (fun p => P (f p)) := by
  apply holder_comp_of_ball_lipschitz hΩ hf P
  intro M _
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:E) M).exists_bound_of_continuousOn
    (hP.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x y hx hy
  have hmem (z:E) (hz:‖z‖≤M) : z∈Metric.closedBall (0:E) M := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hz
  exact (convex_closedBall (0:E) M).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>hP.differentiable (by norm_num) z)
    (fun z hz=>(hB z hz).trans (le_max_left _ _)) (hmem y hy) (hmem x hx)
/-- Product assembly keeps the concrete functions, rather than introducing
an opaque slot predicate. -/
theorem weightedHolder_prod {Ω : Set Point} {a gamma : ℝ}
    {f : Point → E} {g : Point → F}
    (hf : WeightedHolderOn Ω a gamma f) (hg : WeightedHolderOn Ω a gamma g) :
    WeightedHolderOn Ω a gamma (fun p => (f p,g p)) := by
  have h := weightedHolder_add
    (weightedHolder_linear (ContinuousLinearMap.inl ℝ E F) hf)
    (weightedHolder_linear (ContinuousLinearMap.inr ℝ E F) hg)
  simpa only [ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply,
    Prod.mk_add_mk,add_zero,zero_add] using h

theorem weightedHolder_congr {Ω : Set Point} {a gamma : ℝ}
    {f g : Point → E} (he : EqOn f g Ω) (hf : WeightedHolderOn Ω a gamma f) :
    WeightedHolderOn Ω a gamma g := by
  obtain ⟨C,hC,hv,hd⟩ := hf
  refine ⟨C,hC,?_,?_⟩
  · intro p hp
    simpa only [normalizedField,←he hp] using hv p hp
  · intro p hp q hq hpq
    simpa only [normalizedField,←he hp,←he hq] using hd p hp q hq hpq

/-- Exact weight conversion: the polynomial sees the literal normalized
source, not an independently supplied replacement field. -/
theorem holder_of_normalized {Ω : Set Point} {a gamma : ℝ} {f : Point → E}
    (hf : WeightedHolderOn Ω 0 gamma (normalizedField a f)) :
    WeightedHolderOn Ω a gamma f := by
  have he : normalizedField 0 (normalizedField a f)=normalizedField a f := by
    funext p
    simp [normalizedField]
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,he ▸ h⟩

theorem holder_normalized {Ω : Set Point} {a gamma : ℝ} {f : Point → E}
    (hf : WeightedHolderOn Ω a gamma f) :
    WeightedHolderOn Ω 0 gamma (normalizedField a f) := by
  have he : normalizedField 0 (normalizedField a f)=normalizedField a f := by
    funext p
    simp [normalizedField]
  obtain ⟨C,hC,h⟩ := hf
  exact ⟨C,hC,he.symm ▸ h⟩

/-- Finite array assembly uses the given component functions and a common
sum of their constants. No uniform-in-an-infinite-index hypothesis is hidden. -/
theorem weightedHolder_pi {ι : Type*} [Fintype ι] {Ω : Set Point}
    (hΩ : HeightPatch Ω) {a gamma : ℝ} (f : Point → ι → E)
    (hf : ∀i,WeightedHolderOn Ω a gamma (fun p=>f p i)) :
    WeightedHolderOn Ω a gamma f := by
  classical
  choose C hC hv hd using hf
  have hsum : 0≤∑i,C i := Finset.sum_nonneg (fun i _=>hC i)
  have hle (i:ι) : C i≤∑j,C j := Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)
  refine ⟨∑i,C i,hsum,?_,?_⟩
  · intro p hp
    apply (pi_norm_le_iff_of_nonneg hsum).mpr
    intro i
    exact (hv i p hp).trans (hle i)
  · intro p hp q hq hpq
    have ht : 0≤(dist p q/p 3)^gamma :=
      Real.rpow_nonneg (div_nonneg dist_nonneg (hΩ p hp).1.le) _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hsum ht)).mpr
    intro i
    exact (hd i p hp q hq hpq).trans (mul_le_mul_of_nonneg_right (hle i) ht)
/-- Intermediate consumer of the eleven literal slots. This theorem does
not claim that their Holder hypotheses follow from scalar data. -/
theorem actual_frame_source_holder (d : Data) (hs : ScalarSmooth d)
    (beta gamma : ℝ) (s : Amplitude) (hg : ValidGeometry d s)
    (Ω : Set Point) (hΩ : HeightPatch Ω)
    (ho : ∀p∈Ω,boundaryPoint p∈ordinaryBoundary d)
    (hInput : WeightedHolderOn Ω 0 gamma (normalizedInput d beta s)) :
    WeightedHolderOn Ω (beta-2) gamma (KWActualSourceDifference.actualFrameSource d s) := by
  have hP := holder_comp_of_ball_lipschitz hΩ hInput
    KWNormalizedSourcePolynomial.evaluate (fun M _ => KWNormalizedSourcePolynomial.polynomial_lipschitz M)
  apply holder_of_normalized
  apply weightedHolder_congr (f := fun p => KWNormalizedSourcePolynomial.evaluate (normalizedInput d beta s p)) _ hP
  intro p hp
  change KWNormalizedSourcePolynomial.evaluate (normalizedInput d beta s p) = _
  rw [←actual_normalization d hs beta s hg p (hΩ p hp).1 (ho p hp)]
  simp only [normalizedField,heightWeight,show -(beta-2)=2-beta by ring]

end KWA3ActualSourceHolderPolynomial




