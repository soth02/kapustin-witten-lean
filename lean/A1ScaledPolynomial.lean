import A1ScaledAlgebra
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FunProp

/-! The height-normalized coefficient map is an actual finite polynomial.
Its operator-norm Lipschitz bound is proved from smoothness and compactness. -/
noncomputable section
namespace KWA1ScaledPolynomial
open KWA1ScaledAlgebra KWA1LocalRows KWA1JetCoefficients KWA1PullbackJets
open KWStaticKWAlgebra KWAlignedAugmentedSource KWA1BackgroundInteraction
open scoped ContDiff
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

attribute [fun_prop] ContDiff
attribute [local fun_prop] contDiff_id contDiff_const ContDiff.comp contDiff_fst
  contDiff_snd contDiff_apply ContDiff.add ContDiff.sub ContDiff.neg ContDiff.mul
  ContDiff.smul ContDiff.sum ContDiff.prodMk

private theorem rows_smooth : ContDiff ℝ (∞:WithTop ℕ∞)
    (fun B:Background=>rowsMap B) := by
  apply contDiff_clm_apply_iff.mpr
  intro z
  change ContDiff ℝ (∞:WithTop ℕ∞) (fun B:Background=>rows B z)
  simp_rw [rows_split]
  exact (boundedInteraction.contDiff.clm_apply contDiff_const).add contDiff_const

private theorem output_smooth : ContDiff ℝ (∞:WithTop ℕ∞)
    (fun J:Mat=>outputMap J) := by
  apply contDiff_clm_apply_iff.mpr
  intro x
  change ContDiff ℝ (∞:WithTop ℕ∞) (fun J:Mat=>pullbackValue J x)
  apply contDiff_pi.mpr
  intro r
  apply contDiff_pi.mpr
  intro k
  fin_cases r <;>
    simp [pullbackValue,Matrix.vecHead,Matrix.vecTail,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,minor]
  all_goals fun_prop

private theorem value_smooth (a:Fields) :
    ContDiff ℝ (∞:WithTop ℕ∞) (fun K:Mat=>valuePull K a) := by
  apply contDiff_pi.mpr; intro i
  apply contDiff_pi.mpr; intro k
  unfold valuePull
  fun_prop

private theorem jet_smooth (a:Fields) (da:Jets) :
    ContDiff ℝ (∞:WithTop ℕ∞) (fun q:Mat×(Fin 4→Mat)=>jetPull q.1 q.2 a da) := by
  apply contDiff_pi.mpr; intro axis
  apply contDiff_pi.mpr; intro i
  apply contDiff_pi.mpr; intro k
  unfold jetPull
  fun_prop

private theorem pulled_smooth : ContDiff ℝ (∞:WithTop ℕ∞)
    (fun q:Mat×(Fin 4→Mat)=>pulledMap q.1 q.2) := by
  apply contDiff_clm_apply_iff.mpr
  intro z
  change ContDiff ℝ (∞:WithTop ℕ∞) (fun q:Mat×(Fin 4→Mat)=>pulledData q.1 q.2 z)
  exact (((value_smooth z.1.1).comp contDiff_fst).prodMk
    ((value_smooth z.1.2).comp contDiff_fst)).prodMk
    ((jet_smooth z.1.1 z.2.1).prodMk (jet_smooth z.1.2 z.2.2))

theorem evaluate_smooth : ContDiff ℝ (∞:WithTop ℕ∞) evaluate := by
  have hJ:=output_smooth.comp (contDiff_fst (F:=Mat×(Fin 4→Mat)×Background))
  have hB:=rows_smooth.comp
    (show ContDiff ℝ (∞:WithTop ℕ∞) (fun q:Input=>q.2.2.2) from contDiff_snd.snd.snd)
  have hK:=pulled_smooth.comp
    (show ContDiff ℝ (∞:WithTop ℕ∞) (fun q:Input=>(q.2.1,q.2.2.1)) from
      contDiff_snd.fst.prodMk contDiff_snd.snd.fst)
  exact hJ.clm_comp (hB.clm_comp (hK.clm_comp contDiff_const))

/-- The constant depends only on the bound for the normalized input;
it is uniform over all coefficient maps and all120-slot correction jets. -/
theorem coefficient_lipschitz (M:ℝ) : ∃C:ℝ,0≤C ∧
    ∀q q':Input, ‖q‖≤M → ‖q'‖≤M →
      ‖evaluate q-evaluate q'‖≤C*‖q-q'‖ := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:Input) M).exists_bound_of_continuousOn
    (evaluate_smooth.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max B 0,le_max_right _ _,?_⟩
  intro q q' hq hq'
  have hm (z:Input) (hz:‖z‖≤M):z∈Metric.closedBall (0:Input) M:=by
    simpa [Metric.mem_closedBall,dist_zero_right] using hz
  exact (convex_closedBall (0:Input) M).norm_image_sub_le_of_norm_fderiv_le
    (fun z _=>evaluate_smooth.differentiable (by norm_num) z)
    (fun z hz=>(hB z hz).trans (le_max_left _ _)) (hm q' hq') (hm q hq)

end KWA1ScaledPolynomial
