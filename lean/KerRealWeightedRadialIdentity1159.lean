import LeafStatements1157
import Axis647

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace KerRealWeightedRadialIdentity1159
open BallMeanBinding1157

theorem axis_agreement (i : Fin 3) : axis i = KWP7Ball459.axis i := rfl

theorem coordinate_expansion (v : E) : (∑ i : Fin 3, (v i) • axis i) = v := by
  ext j
  change (EuclideanSpace.proj j) (∑ i : Fin 3, (v i) • axis i) = v j
  rw [map_sum]
  simp [axis, EuclideanSpace.single_apply]

theorem affine_hasFDerivAt (a : E) (t : ℝ) (v : E) :
    HasFDerivAt (fun w : E => a + t • w) (t • ContinuousLinearMap.id ℝ E) v := by
  simpa using ((hasFDerivAt_id v).const_smul t).const_add a

theorem weighted_radial_identity1159 :
  ∀ (g : E → ℝ) (U : Set E),
  IsOpen U → ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) g U →
  ∀ (a : E) (R : ℝ), 0 < R → Metric.closedBall a R ⊆ U →
  ∀ t ∈ Ioo (0 : ℝ) R, radialIntegral g a t = t * weightedTrace g a t := by
  intro g U hU hg a R hR hBU t ht
  let A : E → E := fun v => a + t • v
  let V : Set E := A ⁻¹' U
  have hAc : Continuous A := continuous_const.add (continuous_const.smul continuous_id)
  have hV : IsOpen V := hU.preimage hAc
  have hBV : Metric.closedBall (0 : E) 1 ⊆ V := by
    intro v hv
    apply hBU
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hv1 : ‖v‖ ≤ 1 := by simpa using hv
    change ‖a + t • v - a‖ ≤ R
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    calc
      t * ‖v‖ ≤ t * 1 := mul_le_mul_of_nonneg_left hv1 ht.1.le
      _ ≤ R := by linarith [ht.2]
  have hAcd : ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) A V :=
    contDiffOn_const.add (contDiffOn_const.smul contDiffOn_id)
  let F : Fin 3 → E → ℝ := fun i x => fderiv ℝ g x (axis i)
  let G : Fin 3 → E → ℝ := fun i v => F i (A v)
  have hF : ∀ i, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (F i) U := by
    intro i
    exact (hg.fderiv_of_isOpen hU (by norm_num)).clm_apply contDiffOn_const
  have hG : ∀ i, ContDiffOn ℝ ((1 : ℕ) : WithTop ℕ∞) (G i) V := by
    intro i
    exact (hF i).comp hAcd (fun _ hx => hx)
  have hDG : ∀ i, ContinuousOn (fun v => fderiv ℝ (G i) v (axis i)) V := by
    intro i
    exact ((hG i).fderiv_of_isOpen hV (m := 0) (by norm_num)).continuousOn.clm_apply
      continuousOn_const
  have chain : ∀ i v, v ∈ V →
      fderiv ℝ (G i) v (axis i) = t * fderiv ℝ (F i) (A v) (axis i) := by
    intro i v hv
    have hdF := ((hF i).contDiffAt (hU.mem_nhds hv)).differentiableAt (by norm_num)
    have hdA := affine_hasFDerivAt a t v
    change fderiv ℝ (F i ∘ A) v (axis i) = _
    rw [fderiv_comp v hdF hdA.differentiableAt, hdA.fderiv]
    simp [ContinuousLinearMap.comp_apply]
  have hchord : ∀ i, ∫ v in Metric.ball (0 : E) 1, KWCH647.chordF i (G i) v = 0 := by
    intro i
    apply KWCH647.axisIBP i (G i) V hV hBV ((hG i).differentiableOn (by norm_num))
    simpa only [← axis_agreement] using hDG i
  have hsum : (∫ v in Metric.ball (0 : E) 1,
      ∑ i : Fin 3, KWCH647.chordF i (G i) v) = 0 := by
    rw [integral_finset_sum]
    · simp [hchord]
    · intro i _
      exact ((KWCH647.chordF_cont i (G i) V hBV
        ((hG i).differentiableOn (by norm_num))
        (by simpa only [← axis_agreement] using hDG i)).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hpoint : ∀ v ∈ Metric.ball (0 : E) 1,
      (∑ i : Fin 3, KWCH647.chordF i (G i) v) =
        -(fderiv ℝ g (A v) v) + t * (((1 - ‖v‖^2)/2) * trace g (A v)) := by
    intro v hv
    have hvV := hBV (Metric.ball_subset_closedBall hv)
    have hlin : fderiv ℝ g (A v) v = ∑ i : Fin 3, v i * F i (A v) := by
      calc
        fderiv ℝ g (A v) v = fderiv ℝ g (A v) (∑ i : Fin 3, (v i) • axis i) :=
          congrArg (fderiv ℝ g (A v)) (coordinate_expansion v).symm
        _ = _ := by simp [map_sum, F]
    simp only [KWCH647.chordF, ← axis_agreement]
    simp_rw [chain _ _ hvV]
    simp only [Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib]
    rw [← hlin]
    simp only [trace, F, G]
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
    ring
  have hDg : ContinuousOn (fderiv ℝ g) U :=
    (hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).continuousOn
  have hradc : ContinuousOn (fun v => fderiv ℝ g (A v) v)
      (Metric.closedBall (0 : E) 1) :=
    (hDg.comp hAc.continuousOn hBV).clm_apply continuousOn_id
  have htrc : ContinuousOn (fun v => ((1 - ‖v‖^2)/2) * trace g (A v))
      (Metric.closedBall (0 : E) 1) := by
    apply ((continuous_const.sub (continuous_norm.pow 2)).div_const 2).continuousOn.mul
    unfold trace
    apply continuousOn_finset_sum
    intro i _
    exact (((hF i).fderiv_of_isOpen hU (m := 0) (by norm_num)).continuousOn.comp
      hAc.continuousOn hBV).clm_apply continuousOn_const
  have hrad : IntegrableOn (fun v => fderiv ℝ g (A v) v) (Metric.ball (0 : E) 1) volume :=
    (hradc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall
  have htr : IntegrableOn (fun v => ((1 - ‖v‖^2)/2) * trace g (A v))
      (Metric.ball (0 : E) 1) volume :=
    (htrc.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
    Metric.ball_subset_closedBall
  have heq := integral_congr_ae (μ := volume.restrict (Metric.ball (0 : E) 1))
    (ae_restrict_of_forall_mem measurableSet_ball hpoint)
  rw [heq] at hsum
  rw [integral_add (f := fun v => -(fderiv ℝ g (A v) v))
    (g := fun v => t * (((1 - ‖v‖^2)/2) * trace g (A v)))
    hrad.neg (htr.const_mul t), integral_neg, integral_const_mul] at hsum
  change radialIntegral g a t = t * weightedTrace g a t
  change -(radialIntegral g a t) + t * weightedTrace g a t = 0 at hsum
  linarith

theorem consumes_literal_statement : WeightedRadialStatement := weighted_radial_identity1159

end KerRealWeightedRadialIdentity1159
