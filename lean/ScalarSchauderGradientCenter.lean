import ScalarSchauderGradientDifference
import ScalarAffineJets

noncomputable section
namespace KWScalarSchauderGradient
open KWA3ScalarForcingHolder KWA3ScalarSchauder Set
open KWA3ScalarRescaleDefs (spatialDeriv hessian)
open KWA3ScalarFirstJetLipschitz KWScalarAffineJets
open scoped ContDiff

theorem single_line_derivative (f : Spatial → ℝ) (i : Fin 3) (t : ℝ)
    (hf : DifferentiableAt ℝ f (Pi.single i t)) :
    HasDerivAt (fun r : ℝ => f (Pi.single i r))
      (spatialDeriv f (Pi.single i t) i) t := by
  rw [spatialDeriv_eq_fderiv hf]
  have hh : HasDerivAt (fun r : ℝ => (Pi.single i r : Spatial)) (Pi.single i 1) t := by
    simpa only [Pi.single] using hasDerivAt_update (0 : Spatial) i t
  exact hf.hasFDerivAt.comp_hasDerivAt t hh

/-- Canonical coordinate gradient at the center, bounded by actual values
and Hessian on a buffered cube. No bound on the gradient is a premise. -/
theorem center_gradient_from_hessian (f : Spatial → ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f scalarBall)
    (A H : ℝ) (hA : 0≤A) (hH : 0≤H)
    (hv : ∀z∈scalarBall, |f z|≤A)
    (hh : ∀z∈innerScalarBall, ‖hessian f z‖≤H) :
    ‖canonicalGradient f 0‖≤32*A+H := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤32*A+H)).mpr
  intro i
  have hin (t : ℝ) (ht : t∈Icc (0:ℝ) (1/16)) :
      (Pi.single i t : Spatial)∈innerScalarBall := by
    simp only [innerScalarBall,Metric.mem_ball,dist_zero_right,Pi.norm_single,Real.norm_eq_abs]
    rw [abs_of_nonneg ht.1]
    linarith [ht.2]
  have hout (t : ℝ) (ht : t∈Icc (0:ℝ) (1/16)) :
      (Pi.single i t : Spatial)∈scalarBall := by
    have h := hin t ht
    simp only [innerScalarBall,scalarBall,Metric.mem_ball,dist_zero_right] at h ⊢
    linarith
  have hg (t : ℝ) (ht : t∈Icc (0:ℝ) (1/16)) :=
    single_line_derivative f i t ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hout t ht))).differentiableAt (by simp))
  have hs := spatialDeriv_smoothOn scalarBall Metric.isOpen_ball f hf i
  have hg' (t : ℝ) (ht : t∈Icc (0:ℝ) (1/16)) :=
    single_line_derivative (fun z => spatialDeriv f z i) i t
      ((hs.contDiffAt (Metric.isOpen_ball.mem_nhds (hout t ht))).differentiableAt (by simp))
  have h := first_difference_bound
    (fun t => f (Pi.single i t)) (fun t => spatialDeriv f (Pi.single i t) i)
    (fun t => hessian f (Pi.single i t) i i) A H hH hg hg'
    (hv _ (hout 0 (by norm_num))) (hv _ (hout (1/16) (by norm_num)))
    (fun t ht => by
      have h1 := norm_le_pi_norm (hessian f (Pi.single i t)) i
      have h2 := norm_le_pi_norm (hessian f (Pi.single i t) i) i
      exact (h2.trans h1).trans (hh _ (hin t ht)))
  simpa only [canonicalGradient,Pi.single_zero,Real.norm_eq_abs] using h

end KWScalarSchauderGradient
