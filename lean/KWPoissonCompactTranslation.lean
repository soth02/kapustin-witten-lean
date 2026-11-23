import KWPoissonWeakDirichlet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
open Set MeasureTheory Metric Filter KWCoordinateLaplacian
open scoped ContDiff Topology
set_option autoImplicit false
namespace KWPoissonBootstrap

noncomputable def dir (v : Point) (f : Point→ℝ) (x : Point) := fderiv ℝ f x v

theorem shift_tube {O K : Set Point} (ho : IsOpen O) (hk : IsCompact K) (hs : K ⊆ O) (v : Point) :
    ∃ D : Set Point, IsCompact D ∧ D ⊆ O ∧ ∃ ε : ℝ, 0<ε ∧
      ∀ t∈ball (0:ℝ) ε, ∀ x∈K, x+t • v∈D := by
  obtain ⟨δ,hδ,hT⟩ := hk.exists_cthickening_subset_open ho hs
  let ε := δ/(‖v‖+1)
  have hV : 0<‖v‖+1 := by positivity
  refine ⟨cthickening δ K,hk.cthickening,hT,ε,div_pos hδ hV,?_⟩
  intro t ht x hx
  apply mem_cthickening_of_dist_le _ x _ _ hx
  have ht' : ‖t‖<ε := by simpa only [mem_ball,dist_zero_right] using ht
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul]
  have H := (lt_div_iff₀ hV).mp ht'
  nlinarith only [H,norm_nonneg t]

theorem compact_shift_deriv {O K : Set Point} (ho : IsOpen O) (hk : IsCompact K)
    (hs : K⊆O) {u : Point→ℝ} (hu : ContDiffOn ℝ 1 u O) (a : Point→ℝ) (ha : ContinuousOn a K)
    (v : Point) :
    HasDerivAt (fun t:ℝ=>∫ x in K, u (x+t • v)*a x) (∫ x in K, dir v u x*a x) 0 := by
  obtain ⟨D,hD,hDO,ε,hε,ht⟩ := shift_tube ho hk hs v
  have hV : ContinuousOn (dir v u) O := by
    intro x hx
    exact (((hu.contDiffAt (ho.mem_nhds hx)).fderiv_right (show (0:WithTop ℕ∞)+1≤1 by norm_num)).clm_apply
      (contDiffAt_const (c:=v))).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := hD.exists_bound_of_continuousOn (hV.mono hDO)
  let F := fun (t:ℝ) (x:Point)=>u (x+t • v)*a x
  let J := fun (t:ℝ) (x:Point)=>dir v u (x+t • v)*a x
  have hi : Integrable (F 0) (volume.restrict K) := by
    simpa only [F,zero_smul,add_zero] using ((hu.continuousOn.mono hs).mul ha).integrableOn_compact hk
  have hj : AEStronglyMeasurable (J 0) (volume.restrict K) := by
    simpa only [J,zero_smul,add_zero] using ((hV.mono hs).mul ha).aestronglyMeasurable hk.measurableSet
  have hf (t : ℝ) (ht' : t∈ball (0:ℝ) ε) : AEStronglyMeasurable (F t) (volume.restrict K) :=
    ((hu.continuousOn.comp (continuous_id.add (continuous_const (y:=t • v))).continuousOn (fun x hx=>hDO (ht t ht' x hx))).mul ha).aestronglyMeasurable hk.measurableSet
  have bd : ∀ᵐ x ∂volume.restrict K, ∀ t∈ball (0:ℝ) ε, ‖J t x‖≤C*‖a x‖ := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    intro t hT
    exact (norm_mul ..).le.trans (mul_le_mul_of_nonneg_right (hC _ (ht t hT x hx)) (norm_nonneg _))
  have hdiff : ∀ᵐ x ∂volume.restrict K, ∀ t∈ball (0:ℝ) ε, HasDerivAt (fun s=>F s x) (J t x) t := by
    filter_upwards [ae_restrict_mem hk.measurableSet] with x hx
    intro t hT
    have h1 : HasDerivAt (fun s:ℝ=>x+s • v) v t := by
      simpa using (((hasDerivAt_id t).smul_const v).const_add x)
    have h2 := (hu.contDiffAt (ho.mem_nhds (hDO (ht t hT x hx)))).differentiableAt (by norm_num)
    exact (h2.hasFDerivAt.comp_hasDerivAt _ h1).mul_const (a x)
  have res := hasDerivAt_integral_of_dominated_loc_of_deriv_le hε
    (Filter.mem_of_superset (Metric.ball_mem_nhds (0:ℝ) hε) hf) hi hj bd ((ha.norm.integrableOn_compact hk).const_mul C) hdiff
  simpa only [F,J,zero_smul,add_zero] using res.2

end KWPoissonBootstrap
