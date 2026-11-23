import TwoStrandApproximation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Compactness.Compact

/-! A smooth family, zero at zero amplitude and supported in one fixed
compact spatial set, is globally contracting for sufficiently small
amplitudes. The spatial derivative bound is derived, not assumed. -/
noncomputable section
namespace KWCompactFamilySmallness
open KWTargetApproximation
open Set Filter
open scoped Topology ContDiff NNReal

private theorem spatial_derivative_continuous
    (D : Amplitude → BoundaryPoint → BoundaryPoint)
    (hsmooth : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry D)) :
    Continuous (fun p : Amplitude × BoundaryPoint => fderiv ℝ (D p.1) p.2) := by
  have ht : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p : (Amplitude × BoundaryPoint) × BoundaryPoint => D p.1.1 p.2) :=
    hsmooth.comp (contDiff_fst.fst.prodMk contDiff_snd)
  exact Continuous.fderiv ht continuous_snd (by norm_num)

private theorem derivative_zero_outside
    (D : Amplitude → BoundaryPoint → BoundaryPoint) (K : Set BoundaryPoint)
    (hK : IsClosed K) (hsupport : ∀ s q, q ∉ K → D s q=0)
    (s : Amplitude) (q : BoundaryPoint) (hq : q ∉ K) :
    fderiv ℝ (D s) q=0 := by
  have he : D s =ᶠ[𝓝 q] (fun _ => 0) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hq] with p hp
    exact hsupport s p hp
  exact ((hasFDerivAt_const (0 : BoundaryPoint) q).congr_of_eventuallyEq he).fderiv

/-- One amplitude radius works at every spatial point. Compact localization
is uniform in the amplitude; no derivative, Lipschitz, inverse, or smallness
condition is hidden in the hypotheses. -/
theorem lipschitz_half_small
    (D : Amplitude → BoundaryPoint → BoundaryPoint)
    (hzero : ∀ q, D 0 q=0)
    (hsmooth : ContDiff ℝ (∞ : WithTop ℕ∞) (Function.uncurry D))
    (hsupport : ∃ K : Set BoundaryPoint, IsCompact K ∧ ∀ s q, q ∉ K → D s q=0) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ s : Amplitude, ‖s‖ < delta →
      LipschitzWith (1/2) (D s) := by
  obtain ⟨K,hK,hlocalization⟩ := hsupport
  have hDc := spatial_derivative_continuous D hsmooth
  have hzeroFn : D 0=(fun _ => 0) := funext hzero
  have hevent : ∀ᶠ s : Amplitude in 𝓝 0, ∀ q ∈ K, ‖fderiv ℝ (D s) q‖ < (1/2 : ℝ) := by
    apply hK.eventually_forall_of_forall_eventually
    intro q hq
    have hh : ‖fderiv ℝ (D 0) q‖ < (1/2 : ℝ) := by rw [hzeroFn]; norm_num
    have hc : ContinuousAt (fun p : Amplitude × BoundaryPoint => ‖fderiv ℝ (D p.1) p.2‖) (0,q) := hDc.norm.continuousAt
    exact hc.tendsto.eventually (eventually_lt_nhds hh)
  obtain ⟨delta,hdelta,hball⟩ := Metric.mem_nhds_iff.mp hevent
  refine ⟨delta,hdelta,?_⟩
  intro s hs
  have hb : ∀ q ∈ K, ‖fderiv ℝ (D s) q‖ < (1/2 : ℝ) :=
    hball (by simpa only [Metric.mem_ball,dist_zero_right] using hs)
  have hDs : ContDiff ℝ (∞ : WithTop ℕ∞) (D s) :=
    hsmooth.comp (contDiff_const.prodMk contDiff_id)
  apply lipschitzWith_of_nnnorm_fderiv_le (hDs.differentiable (by norm_num))
  intro q
  apply NNReal.coe_le_coe.mp
  change ‖fderiv ℝ (D s) q‖ ≤ (1/2 : ℝ)
  by_cases hq : q ∈ K
  · exact (hb q hq).le
  · rw [derivative_zero_outside D K hK.isClosed hlocalization s q hq]
    norm_num

end KWCompactFamilySmallness
