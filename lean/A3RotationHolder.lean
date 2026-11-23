import A3HolderSpace
import A3LocalizedCoefficient
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace KWA3RotationHolder
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace KWA3LocalizedCoefficient Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def boundaryCylinder (K : Set BoundaryPoint) : Set Point :=
  {p | boundaryPoint p ∈ K ∧ 0 < p 3 ∧ p 3 ≤ 1}

theorem cylinder_height (K : Set BoundaryPoint) : HeightPatch (boundaryCylinder K) :=
  fun _ hp => hp.2

theorem boundaryPoint_dist_le (p q : Point) :
    dist (boundaryPoint p) (boundaryPoint q) ≤ dist p q := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : boundaryPoint p-boundaryPoint q=boundaryPoint (p-q) := by
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact boundaryPoint_norm_le (p-q)

/-- C1 regularity on a compact convex ordinary window supplies the actual
height-scaled Holder bound for its height-independent coefficient. No
coefficient Holder bound is assumed. No estimate on the correction is proved. -/
theorem smooth_coefficient_holder (U K : Set BoundaryPoint) (f : BoundaryPoint → E)
    (hU : IsOpen U) (hK : IsCompact K) (hconv : Convex ℝ K) (hKU : K ⊆ U)
    (hf : ContDiffOn ℝ 1 f U) (gamma : ℝ) (hg : 0 < gamma) (hg1 : gamma ≤ 1) :
    WeightedHolderOn (boundaryCylinder K) 0 gamma (fun p => f (boundaryPoint p)) := by
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hf.continuousOn.mono hKU)
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hKU)
  let C := max 0 (max A B)
  have hC : 0 ≤ C := le_max_left _ _
  have hAC : A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hBC : B ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hd : ∀ q ∈ K, DifferentiableAt ℝ f q := by
    intro q hq
    exact ((hf q (hKU hq)).differentiableWithinAt (by norm_num)).differentiableAt
      (hU.mem_nhds (hKU hq))
  have hdB : ∀ q ∈ K, ‖fderiv ℝ f q‖ ≤ C := fun q hq => (hB q hq).trans hBC
  refine ⟨C,hC,?_,?_⟩
  · intro p hp
    simpa only [normalizedField,neg_zero,Real.rpow_zero,one_smul] using (hA _ hp.1).trans hAC
  · intro p hp q hq hpq
    simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul]
    have hm := hconv.norm_image_sub_le_of_norm_fderiv_le hd hdB hq.1 hp.1
    have hdist : ‖boundaryPoint p-boundaryPoint q‖ ≤ dist p q := by
      simpa only [dist_eq_norm] using boundaryPoint_dist_le p q
    have hx0 : 0 ≤ dist p q / p 3 := div_nonneg dist_nonneg hp.2.1.le
    have hx1 : dist p q / p 3 ≤ 1 := (div_le_iff₀ hp.2.1).mpr
      (by simpa only [one_mul] using hpq.trans (half_le_self hp.2.1.le))
    have hp1 : dist p q ≤ dist p q / p 3 :=
      (le_div_iff₀ hp.2.1).mpr (mul_le_of_le_one_right dist_nonneg hp.2.2)
    have hpow : dist p q / p 3 ≤ (dist p q / p 3)^gamma := by
      by_cases hz : dist p q / p 3=0
      · simp [hz,Real.zero_rpow hg.ne']
      · have hx : 0 < dist p q / p 3 := lt_of_le_of_ne hx0 (Ne.symm hz)
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx1 hg1
    exact hm.trans (mul_le_mul_of_nonneg_left (hdist.trans (hp1.trans hpow)) hC)

/-- A genuinely C1 family of linear actions preserves every supplied
weighted Holder class on the same physical cylinder. -/
theorem smooth_action_preserves_holder (U K : Set BoundaryPoint)
    (T : BoundaryPoint → E →L[ℝ] F)
    (hU : IsOpen U) (hK : IsCompact K) (hconv : Convex ℝ K) (hKU : K ⊆ U)
    (hT : ContDiffOn ℝ 1 T U) (a gamma : ℝ) (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (f : Point → E) (hf : WeightedHolderOn (boundaryCylinder K) a gamma f) :
    WeightedHolderOn (boundaryCylinder K) a gamma (fun p => T (boundaryPoint p) (f p)) := by
  have hcoef := smooth_coefficient_holder U K T hU hK hconv hKU hT gamma hg hg1
  have h := weightedHolder_bilinear (cylinder_height K)
    (ContinuousLinearMap.apply ℝ F) hf hcoef
  simpa only [add_zero,ContinuousLinearMap.apply_apply] using h

end KWA3RotationHolder
