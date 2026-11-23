import ScaledSourcePolynomial

/-! The full normalized source polynomial retains the unrestricted full
connection jet. The finite identity has no zero-curvature hypothesis. -/
noncomputable section
set_option maxRecDepth 4000
namespace KWNormalizedSourcePolynomial
open KWStaticKWAlgebra KWTargetFermiResidual KWSharedConnectionJetExpansion
open scoped ContDiff

attribute [local fun_prop] contDiff_id contDiff_const ContDiff.comp contDiff_fst
  contDiff_snd contDiff_apply ContDiff.add ContDiff.sub ContDiff.neg ContDiff.mul
  ContDiff.smul ContDiff.sum ContDiff.prodMk

def curvatureRow (tau:ℝ) (C:Structure) (B:Fields) (dA:Jets) (i j:Fin 4) : Vec :=
  dA i j-dA j i+tau • (bracket (B i) (B j)-∑k:Fin 4,C i j k • B k)

def connectionPart (tau:ℝ) (C:Structure) (B:Fields) (dA:Jets) : Fin 7→Vec :=
  ![curvatureRow tau C B dA 0 1,curvatureRow tau C B dA 0 2,
    curvatureRow tau C B dA 0 3,curvatureRow tau C B dA 1 2,
    curvatureRow tau C B dA 1 3,curvatureRow tau C B dA 2 3,0]

abbrev Input := ℝ × Jets × KWScaledSourcePolynomial.Input

def baseEvaluate (x:Input) : Fin 7→Vec :=
  connectionPart x.1 x.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.1

def evaluate (x:Input) : Fin 7→Vec :=
  baseEvaluate x+KWScaledSourcePolynomial.evaluate x.2.2

set_option maxHeartbeats 0 in
/-- The normalized connection part includes every curvature coefficient. -/
theorem rescaled_connection (tau:ℝ) (ht:tau≠0) (C:Structure) (div:Fin 4→ℝ)
    (B:Fields) (dA:Jets) :
    tau • frameSource C div B 0 (tau⁻¹ • dA) 0=connectionPart tau C B dA := by
  ext row k
  fin_cases row <;> fin_cases k <;>
    simp [frameSource,frameKWRow,frameExterior,frameCodivergence,
      frameCurvature,curvature,KWStaticKWAlgebra.exterior,codivergence,
      connectionPart,curvatureRow,hodge,bracket,Fin.sum_univ_succ,
      Matrix.vecHead,Matrix.vecTail,Finset.sum_apply,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  all_goals field_simp [ht]; ring

/-- The exact full base-plus-increment expression is the normalized finite
polynomial. Actual field/jet substitution remains the consumer's obligation. -/
theorem rescaled_source (tau y:ℝ) (ht:tau≠0) (hy:y≠0)
    (C:Structure) (div:Fin 4→ℝ) (B T a b:Fields) (dA db:Jets) :
    tau • (frameSource C div B 0 (tau⁻¹ • dA) 0+
      sourceIncrement C div B (y⁻¹ • T) ((y/tau) • a) ((y/tau) • b) (tau⁻¹ • db))=
      evaluate (tau,dA,y,y^2/tau,C,div,B,T,a,b,db) := by
  rw [smul_add,rescaled_connection tau ht,
    KWScaledSourcePolynomial.rescaled_increment tau y ht hy]
  rfl

set_option maxHeartbeats 0 in
private theorem base_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) baseEvaluate := by
  apply contDiff_pi.mpr
  intro row
  apply contDiff_pi.mpr
  intro k
  fin_cases row <;> fin_cases k <;>
    simp [baseEvaluate,connectionPart,curvatureRow,bracket,Fin.sum_univ_succ,
      Matrix.vecHead,Matrix.vecTail,Finset.sum_apply,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply,smul_eq_mul]
  all_goals fun_prop

private theorem base_lipschitz (M:ℝ) : ∃C:ℝ,0≤C ∧
    ∀x x':Input, ‖x‖≤M → ‖x'‖≤M → ‖baseEvaluate x-baseEvaluate x'‖≤C*‖x-x'‖ := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Input) M).exists_bound_of_continuousOn
    (base_smooth.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro x x' hx hx'
  have hmem (z:Input) (hz:‖z‖≤M) : z∈Metric.closedBall (0:Input) M := by
    simpa [Metric.mem_closedBall,dist_zero_right] using hz
  exact (convex_closedBall (0:Input) M).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>base_smooth.differentiable (by norm_num) z)
    (fun z hz=>(hB z hz).trans (le_max_left _ _)) (hmem x' hx') (hmem x hx)

/-- Uniform Lipschitz dependence for all normalized input slots, including
the scaled full connection jet and curvature multiplier tau. -/
theorem polynomial_lipschitz (M:ℝ) : ∃C:ℝ,0≤C ∧
    ∀x x':Input, ‖x‖≤M → ‖x'‖≤M → ‖evaluate x-evaluate x'‖≤C*‖x-x'‖ := by
  obtain ⟨C,hC,hbase⟩ := base_lipschitz M
  obtain ⟨D,hD,hinc⟩ := KWScaledSourcePolynomial.polynomial_lipschitz M
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro x x' hx hx'
  have hnorm (z:Input) : ‖z.2.2‖≤‖z‖ := (norm_snd_le z.2).trans (norm_snd_le z)
  have hb := hbase x x' hx hx'
  have hi := (hinc x.2.2 x'.2.2 ((hnorm x).trans hx) ((hnorm x').trans hx')).trans
    (mul_le_mul_of_nonneg_left (hnorm (x-x')) hD)
  have he : evaluate x-evaluate x'=(baseEvaluate x-baseEvaluate x')+
      (KWScaledSourcePolynomial.evaluate x.2.2-KWScaledSourcePolynomial.evaluate x'.2.2) := by
    unfold evaluate
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by nlinarith [hb,hi])

end KWNormalizedSourcePolynomial
