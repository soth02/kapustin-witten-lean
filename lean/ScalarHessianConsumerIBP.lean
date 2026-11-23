import ScalarAffineJets
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Coordinate integration by parts for the original three-dimensional scalar
derivatives. Only the test factor needs compact support. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs KWA3ScalarFirstJetLipschitz KWScalarAffineJets
open MeasureTheory Set
open scoped ContDiff

theorem derivative_smooth (f : Spatial → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => spatialDeriv f z i) := by
  have he : (fun z => spatialDeriv f z i) =
      fun z => fderiv ℝ f z (Pi.single i 1) := by
    funext z
    exact spatialDeriv_eq_fderiv (hf.differentiable (by simp) z) i
  rw [he]
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

theorem derivative_compact (f : Spatial → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hc : HasCompactSupport f) (i : Fin 3) :
    HasCompactSupport (fun z => spatialDeriv f z i) := by
  have he : (fun z => spatialDeriv f z i) =
      fun z => fderiv ℝ f z (Pi.single i 1) := by
    funext z
    exact spatialDeriv_eq_fderiv (hf.differentiable (by simp) z) i
  rw [he]
  exact hc.fderiv_apply ℝ (Pi.single i 1)

theorem compact_product_integrable (f g : Spatial → ℝ)
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun z => f z*g z) :=
  (hf.mul hg).integrable_of_hasCompactSupport
    (hc.mono (by intro z hz he; exact hz (by simp [he])))

theorem integral_mul_derivative (f g : Spatial → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) (i : Fin 3) :
    (∫ z, f z*spatialDeriv g z i) = -(∫ z, spatialDeriv f z i*g z) := by
  have hdf := derivative_smooth f hf i
  have hdg := derivative_smooth g hg i
  have hdc := derivative_compact g hg hc i
  have h1 := compact_product_integrable _ _ hdf.continuous hg.continuous hc
  have h2 := compact_product_integrable _ _ hf.continuous hdg.continuous hdc
  have h3 := compact_product_integrable _ _ hf.continuous hg.continuous hc
  simp_rw [spatialDeriv_eq_fderiv (hf.differentiable (by simp) _) i] at h1 ⊢
  simp_rw [spatialDeriv_eq_fderiv (hg.differentiable (by simp) _) i] at h2 ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
    (hf.differentiable (by simp)) (hg.differentiable (by simp))

theorem integral_mul_hessian (f g : Spatial → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) (i j : Fin 3) :
    (∫ z, f z*hessian g z i j) = ∫ z, hessian f z j i*g z := by
  unfold hessian
  rw [integral_mul_derivative f _ hf (derivative_smooth g hg i)
    (derivative_compact g hg hc i) j]
  rw [integral_mul_derivative _ g (derivative_smooth f hf j) hg hc i, neg_neg]

theorem integral_mul_laplacian (f g : Spatial → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hc : HasCompactSupport g) :
    (∫ z, f z*laplacian g z) = ∫ z, laplacian f z*g z := by
  have hi (i : Fin 3) : Integrable (fun z => f z*hessian g z i i) :=
    compact_product_integrable _ _ hf.continuous
      (derivative_smooth _ (derivative_smooth g hg i) i).continuous
      (derivative_compact _ (derivative_smooth g hg i)
        (derivative_compact g hg hc i) i)
  have hj (i : Fin 3) : Integrable (fun z => hessian f z i i*g z) :=
    compact_product_integrable _ _
      (derivative_smooth _ (derivative_smooth f hf i) i).continuous hg.continuous hc
  simp only [laplacian, mul_add, add_mul]
  have hiadd := integral_add ((hi 0).add (hi 1)) (hi 2)
  have hjadd := integral_add ((hj 0).add (hj 1)) (hj 2)
  simp only [Pi.add_apply] at hiadd hjadd
  rw [hiadd, hjadd, integral_add (hi 0) (hi 1), integral_add (hj 0) (hj 1)]
  rw [integral_mul_hessian f g hf hg hc 0 0,
    integral_mul_hessian f g hf hg hc 1 1, integral_mul_hessian f g hf hg hc 2 2]

end KWScalarHessianConsumer
