import Input3PositiveMeanBounds
import Input3PositiveMeanLimit
import Input3OriginalSlotBounds
import Input3OriginalFullInverse

open Filter Set MeasureTheory KWTargetPerturbation KWXprimeU1
open Input3OriginalProjectors (cell Q band)
open Input3PhysicalKernel (pt pt_height)
open Input3FiniteChart (Space)
open KWFprime255
open Input3ModeCommutation (Fchart)
open KWFmu370 (St)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

theorem weighted_mean (n : ℕ) (U : Point → St) (p : Point) :
    p 3 • mean (kernel n) U p = mean (kernel n) (fun q => q 3 • U q) p := by
  unfold mean
  rw [←integral_smul]
  apply setIntegral_congr_fun (CubeOrthogonality1160.measurableSet_Q 3)
  intro r _
  exact smul_comm (p 3) (kernel n (Input3PeriodicHolder.horiz p-r)) (U (pt r (p 3)))

theorem mean_converges (U : Point → St) (hc : ContinuousOn U KWMW272.Slab)
    (hp : KWGraph545.PeriodicInterior 0 U) (p : Point) (hs : p∈KWMW272.Slab) :
    Tendsto (fun n => mean (kernel n) U p) atTop (𝓝 (U p)) := by
  let G := fun r : Space => U (shifted p r)
  have hG : Continuous G := shifted_cont U hc p hs
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0:Space) 3).exists_bound_of_continuousOn
    (hG.sub (continuous_const (y:=G 0))).continuousOn
  have hb (r : Space) (hr : r∈cell) : r∈Metric.closedBall (0:Space) 3 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤3)).mpr (fun j => (abs_lt.mpr (hr j)).le)
  have hh := mean_limit G hG D (fun r hr => hD r (hb r hr))
  have h0 : G 0=U p := by simp only [G,shifted,zero_add,Input3PeriodicHolder.pt_horiz]
  rw [h0] at hh
  exact hh.congr (fun n => (kernel_recenter n U hc hp hs).symm)

theorem original_approximation (f : Fprime) : ∃ b : ℕ → Fprime,
    (∀ n, Input3FiniteForcing.IsFinF (b n) ∧ ‖b n‖≤8*‖f‖) ∧
    ∀ p∈Q, Tendsto (fun n => Fchart (b n) p) atTop (𝓝 (Fchart f p)) := by
  obtain ⟨U,hc,hp,he,hh⟩ := f.property
  let W := fun p : Point => p 3 • U p
  have hW : ContinuousOn W KWMW272.Slab := (continuous_apply (3:Fin 4)).continuousOn.smul hc
  have hWp : KWGraph545.PeriodicInterior 0 W := by
    intro p hs j
    have hne : (3:Fin 4) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
    simp only [W,Pi.add_apply,Pi.single_eq_of_ne hne,add_zero,hp p hs j]
  have hw : RhoBound ‖f‖ (yField f) := MWLitXprimeUniformSlotLimit755.rho_of_NN_le (norm_nonneg f) (Nf_bdd f)
    (by rw [MWLitLprimeCLM775.fprime_norm_formula]; exact le_rfl)
  have hρ : RhoBound ‖f‖ W := RhoBound_congr (fun p hq => congrArg (fun x : St => p 3 • x) (he hq).symm) hw
  choose b hfin hfield using fun n => realize (kernel_laws n).2.2.2 f U he hc
  refine ⟨b,fun n => ⟨hfin n,?_⟩,fun p hq => ?_⟩
  · rw [MWLitLprimeCLM775.fprime_norm_formula,Nf_witness_indep (b n) (mean (kernel n) U) (hfield n).symm]
    have e : (fun p : Point => p 3 • mean (kernel n) U p) = mean (kernel n) W :=
      funext (weighted_mean n U)
    rw [e]
    exact norm_of_mean n W hW hWp (norm_nonneg f) hρ
  · rw [←show U p=Fchart f p from he hq]
    exact (mean_converges U hc hp p (Q_sub_slab hq)).congr (fun n => (hfield n hq).symm)

theorem bounded_finite_approximation : Input3FiniteForcing.BoundedFiniteApproximation := by
  intro f
  obtain ⟨b,hb,hh⟩ := original_approximation f
  exact ⟨b,fun n => ⟨(hb n).1,(hb n).2.trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg f))⟩,hh⟩

end Input3PositiveApprox
