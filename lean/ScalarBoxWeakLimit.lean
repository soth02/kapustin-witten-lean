import ScalarBoxExhaustion
import ScalarBoxGreenIdentity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open Set Filter MeasureTheory KWCoordinateLaplacian KWDataExist212 KWRLap453 KWBarrier437 KWEJoin467 KWMinimumTarget
open scoped Topology ContDiff
namespace KWScalarBox

/-- Distributional form of Δu + Q exp(-2u) = 0 on the open half-space. -/
def WeakEquation (u : Point → ℝ) : Prop :=
  ∀ φ : Point → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ scalarHalfSpace →
    (∫ p, weakIntegrand u φ p) = 0

private theorem weak_of_limit {f : ℕ → Point → ℝ} {u : Point → ℝ}
    (hf : ∀ n, TrappedOn (box (step n)) (f n))
    (hunif : ∀ K : Set Point, IsCompact K → K ⊆ scalarHalfSpace → TendstoUniformlyOn f u atTop K) :
    WeakEquation u := by
  intro φ hφ hc hs
  let S := tsupport φ
  obtain ⟨N,hN⟩ := compact_in_box hc hs
  have hm : MeasurableSet S := (isClosed_tsupport φ).measurableSet
  have in_box {n : ℕ} (hn : N ≤ n) : S ⊆ interior (box (step n)) := hN.trans (interior_mono (nested hn))
  have hu := hunif S hc hs
  let B := fun p : Point => (|scal p| + |upper p|)*|classicalLap φ p| +
    |coefficient p| * Real.exp (-2*scal p) * |φ p|
  have hfloor : ContinuousOn scal S := floor_contDiffOn.continuousOn.mono hs
  have hceil : ContinuousOn upper S := upper_contDiffOn.continuousOn.mono hs
  have hcoef : ContinuousOn coefficient S := coefficient_smooth.continuousOn.mono hs
  have hB : ContinuousOn B S :=
    ((hfloor.abs.add hceil.abs).mul (lap_cont hφ).abs.continuousOn).add
      ((hcoef.abs.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hfloor))).mul hφ.continuous.abs.continuousOn)
  have hlim : Tendsto (fun n => ∫ p in S, weakIntegrand (f n) φ p) atTop
      (𝓝 (∫ p in S, weakIntegrand u φ p)) := by
    apply tendsto_integral_filter_of_dominated_convergence B
    · filter_upwards [eventually_ge_atTop N] with n hn
      have hfn := (hf n).continuous.mono ((in_box hn).trans interior_subset)
      exact (((hfn.mul (lap_cont hφ).continuousOn).add
        ((hcoef.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hfn))).mul hφ.continuous.continuousOn))).aestronglyMeasurable hm
    · filter_upwards [eventually_ge_atTop N] with n hn
      apply (ae_restrict_mem hm).mono
      intro p hp
      obtain ⟨hl,hh⟩ := (hf n).bounds p (interior_subset (in_box hn hp))
      have hab : |f n p| ≤ |scal p|+|upper p| := abs_le.mpr
        ⟨by linarith [neg_abs_le (scal p),abs_nonneg (upper p)],by linarith [le_abs_self (upper p),abs_nonneg (scal p)]⟩
      have he : Real.exp (-2*f n p) ≤ Real.exp (-2*scal p) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.norm_eq_abs]
      apply (abs_add_le _ _).trans
      simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
      exact add_le_add (mul_le_mul_of_nonneg_right hab (abs_nonneg _))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (abs_nonneg _)) (abs_nonneg _))
    · exact hB.integrableOn_compact hc
    · apply (ae_restrict_mem hm).mono
      intro p hp
      have hb := hu.tendsto_at hp
      exact (hb.mul tendsto_const_nhds).add
        ((tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hb))).mul tendsto_const_nhds)
  have hevent : ∀ᶠ n : ℕ in atTop, (∫ p in S, weakIntegrand (f n) φ p) = 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hp => weak_zero_off hp _)]
    exact finite_green (hf n) hφ hc (in_box hn)
  have hz := tendsto_nhds_unique hlim ((tendsto_const_nhds (x := (0:ℝ))).congr' (hevent.mono fun _ h => h.symm))
  rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hp => weak_zero_off hp _)] at hz

/-- Only finite-box existence is supplied. The limit, weak PDE, global comparison and the
actual uniform boundary trace are conclusions. -/
theorem weak_background_of_boxes
    (hbox : ∀ n : ℕ, ∃ f : Point → ℝ, TrappedOn (box (step n)) f) :
    ∃ u : Point → ℝ, ContinuousOn u scalarHalfSpace ∧ WeakEquation u ∧
      (∀ p ∈ scalarHalfSpace, scal p ≤ u p ∧ u p ≤ upper p) ∧
      S2 (withScalar u) ∧ S3 (withScalar u) := by
  choose f hf using hbox
  obtain ⟨u,hu,htrap,_,hlim⟩ := exhaustion_limit hf
  exact ⟨u,hu,weak_of_limit hf hlim,htrap,S2_of_sandwich u htrap,S3_of_sandwich u htrap⟩

end KWScalarBox
