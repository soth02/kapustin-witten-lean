import ScalarHessianConsumerProduct
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Fourth-order commutation follows from actual smoothness, not supplied jets. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs KWA3ScalarFirstJetLipschitz
open scoped ContDiff

abbrev D3 (f : Spatial→ℝ) (i : Fin 3) : Spatial→ℝ := fun z=>spatialDeriv f z i

theorem partial_commute (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i j : Fin 3) :
    D3 (D3 f i) j=D3 (D3 f j) i := by
  funext z
  simp only [D3]
  rw [spatialDeriv_eq_fderiv ((derivative_smooth f hf i).differentiable (by simp) z),
    spatialDeriv_eq_fderiv ((derivative_smooth f hf j).differentiable (by simp) z)]
  have he (k : Fin 3) : (fun w=>spatialDeriv f w k)=
      fun w=>fderiv ℝ f w (Pi.single k 1) := by
    funext w
    exact spatialDeriv_eq_fderiv (hf.differentiable (by simp) w) k
  rw [he i,he j]
  have hdf := ((contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp)) z
  rw [fderiv_clm_apply hdf (differentiableAt_const (Pi.single i 1)),
    fderiv_clm_apply hdf (differentiableAt_const (Pi.single j 1))]
  simp only [fderiv_const,Pi.zero_apply,ContinuousLinearMap.comp_zero,
    zero_add,ContinuousLinearMap.flip_apply]
  have htwo : (2 : WithTop ℕ∞)≤∞ :=
    WithTop.coe_le_coe.mpr (show (2 : ℕ∞)≤⊤ from le_top)
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simpa using htwo)).eq _ _

theorem laplacian_smooth (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (laplacian f) :=
  (((derivative_smooth _ (derivative_smooth f hf 0) 0).add
    (derivative_smooth _ (derivative_smooth f hf 1) 1)).add
    (derivative_smooth _ (derivative_smooth f hf 2) 2))

theorem partial_laplacian (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i : Fin 3) :
    D3 (laplacian f) i=laplacian (D3 f i) := by
  have ht (k : Fin 3) : D3 (D3 (D3 f k) k) i=
      D3 (D3 (D3 f i) k) k := by
    rw [partial_commute _ (derivative_smooth f hf k) k i,
      partial_commute f hf k i]
  funext z
  change spatialDeriv (fun w=>D3 (D3 f 0) 0 w+
      D3 (D3 f 1) 1 w+D3 (D3 f 2) 2 w) z i = _
  rw [derivative_add _ _
    ((derivative_smooth _ (derivative_smooth f hf 0) 0).add
      (derivative_smooth _ (derivative_smooth f hf 1) 1))
    (derivative_smooth _ (derivative_smooth f hf 2) 2),
    derivative_add _ _ (derivative_smooth _ (derivative_smooth f hf 0) 0)
      (derivative_smooth _ (derivative_smooth f hf 1) 1)]
  change D3 (D3 (D3 f 0) 0) i z+
    D3 (D3 (D3 f 1) 1) i z+
    D3 (D3 (D3 f 2) 2) i z = _
  rw [ht 0,ht 1,ht 2]
  rfl

theorem laplacian_hessian (f : Spatial→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i j : Fin 3) :
    laplacian (fun z=>hessian f z i j)=fun z=>hessian (laplacian f) z i j := by
  change laplacian (D3 (D3 f i) j)=D3 (D3 (laplacian f) i) j
  rw [←partial_laplacian _ (derivative_smooth f hf i) j,
    ←partial_laplacian f hf i]

end KWScalarHessianConsumer
