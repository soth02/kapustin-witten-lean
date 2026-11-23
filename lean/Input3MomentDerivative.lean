import Input3ProjectedMoment
import Mathlib.Analysis.Calculus.ParametricIntegral

open KWTargetPerturbation KWXprimeU1
open Input3PhysicalKernel (pt pt_height pt_slab)
open KWFmu370 (St)
open Input3FiniteChart (Space)
open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OriginalProjectors

theorem rho_cont (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab) (i : Fin 4) :
    ContinuousOn (RhoD U i) KWMW272.Slab :=
  (continuous_apply 3).continuousOn.smul
    ((hU.continuousOn_fderiv_of_isOpen KWMW272.Slab_open le_rfl).clm_apply continuousOn_const)

theorem pt_deriv (z : Space) (t : ℝ) :
    HasDerivAt (pt z) (Pi.single (3:Fin 4) 1 : Point) t := by
  have e : pt z = fun t => pt z 0 + t • (Pi.single (3:Fin 4) 1 : Point) := by
    funext t i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change pt z t 3 = pt z 0 3 + t * (Pi.single (3:Fin 4) 1 : Point) 3
      simp [pt_height]
    · simp [pt,Fin.snoc_castSucc,Pi.single_eq_of_ne (show j.castSucc ≠ (3:Fin 4) from Fin.castSucc_ne_last j)]
  rw [e]
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (Pi.single (3:Fin 4) 1 : Point)).const_add (pt z 0)

noncomputable def jac (n : Label) (x : Space) (U : Point → St) (t : ℝ) (z : Space) : St :=
  t⁻¹ • (weight n x z • RhoD U 3 (pt z t))

theorem jacobian (n : Label) (x : Space) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    (z : Space) {t : ℝ} (ht : t ∈ band) :
    HasDerivAt (fun s : ℝ => weight n x z • U (pt z s)) (jac n x U t z) t := by
  have hp := (pt_slab z t).2 ht
  have e := (hU.differentiableOn le_rfl _ hp).differentiableAt (KWMW272.Slab_open.mem_nhds hp)
  have du : HasDerivAt (fun r : ℝ => U (pt z r)) (fderiv ℝ U (pt z t) (Pi.single 3 1)) t :=
    e.hasFDerivAt.comp_hasDerivAt t (pt_deriv z t)
  apply (du.const_smul (weight n x z)).congr_deriv
  rw [jac,RhoD,pt_height,smul_comm t⁻¹ (weight n x z),inv_smul_smul₀ ht.1.ne']

theorem jac_norm (n : Label) (x : Space) (U : Point → St)
    {C : ℝ} (hD : KWFprime255.RhoBound C (RhoD U 3)) {s t : ℝ} (hs : 0<s)
    (ht : t ∈ band) (hst : s/2 ≤ t) {z : Space} (hz : z∈cell) :
    ‖jac n x U t z‖ ≤ (s/2)⁻¹*(2*C) := by
  have hb : ‖RhoD U 3 (pt z t)‖ ≤ C := hD.1 _ (Input3FiniteChart.chart_pt ht hz)
  rw [jac,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1),norm_smul,Real.norm_eq_abs]
  exact mul_le_mul (inv_anti₀ (half_pos hs) hst) (mul_le_mul (weight_le n x z) hb (norm_nonneg _) (by norm_num))
    (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr (half_pos hs).le)

theorem moment_derivative (n : Label) (x : Space) (U : Point → St) (hU : ContDiffOn ℝ 1 U KWMW272.Slab)
    {C : ℝ} (hD : KWFprime255.RhoBound C (RhoD U 3)) {s : ℝ} (hs : s ∈ band) :
    HasDerivAt (moment n x U) (s⁻¹ • moment n x (RhoD U 3) s) s := by
  let μ := volume.restrict cell
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ,cell] using Input3SmoothPeriodicTests.finite_cube⟩
  let δ := min s (4-s)/2
  have hδ : 0 < δ := half_pos (lt_min hs.1 (sub_pos.mpr hs.2))
  have near (t : ℝ) (ht : t ∈ Metric.ball s δ) : t ∈ band ∧ s/2 < t := by
    rw [Real.ball_eq_Ioo] at ht
    have ha := min_le_left s (4-s)
    have hb := min_le_right s (4-s)
    dsimp [δ] at ht
    have hp := hs.1
    have htop := hs.2
    exact ⟨⟨by linarith [ht.1],by linarith [ht.2]⟩,by linarith [ht.1]⟩
  let F := fun (t : ℝ) (z : Space) => weight n x z • U (pt z t)
  have hm : ∀ᶠ t in 𝓝 s, AEStronglyMeasurable (F t) μ := by
    filter_upwards [Metric.ball_mem_nhds s hδ] with t ht
    exact (slice_int n x U hU.continuousOn (near t ht).1).aestronglyMeasurable
  have hc : AEStronglyMeasurable (jac n x U s) μ := by
    unfold jac
    exact ((continuous_const (y := s⁻¹)).smul ((weight_cont n x).smul
      (slice_cont (RhoD U 3) (rho_cont U hU 3) hs))).aestronglyMeasurable
  have hb : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball s δ, ‖jac n x U t z‖ ≤ (s/2)⁻¹*(2*C) := by
    filter_upwards [ae_restrict_mem (CubeOrthogonality1160.measurableSet_Q 3)] with z hz
    exact fun t ht => jac_norm n x U hD hs.1 (near t ht).1 (near t ht).2.le hz
  have hd : ∀ᵐ z ∂μ, ∀ t ∈ Metric.ball s δ, HasDerivAt (fun a => F a z) (jac n x U t z) t :=
    Eventually.of_forall fun z t ht => jacobian n x U hU z (near t ht).1
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (F := F) (F' := jac n x U)
    (x₀ := s) (bound := fun _ : Space => (s/2)⁻¹*(2*C)) hδ hm
    (slice_int n x U hU.continuousOn hs) hc hb (integrable_const _) hd
  apply (d.2.const_smul (1/216:ℝ)).congr_deriv
  simp only [jac,moment,integral_smul,smul_comm (1/216:ℝ) s⁻¹]
  rfl

end Input3OriginalProjectors
