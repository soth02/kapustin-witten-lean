import KerRealNewtonianLocalIntegrability942
import KerRealSmoothTestComposition927
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealNewtonianTestIntegrability944
abbrev Z := KerRealE1SymbolBridge924.Z
open KerRealE1SymbolBridge924 (coordDeriv)

/-- The positive coordinate sum, using the literal update-line derivative. -/
noncomputable def scalarLaplacian (phi : Z → ℝ) (q : Z) : ℝ :=
  ∑ j : Fin 3, coordDeriv (fun p => coordDeriv phi p j) q j

/-- Scalar version of the accepted927 coordinate-line calculus template. -/
theorem coordDeriv_eq_fderiv {phi : Z → ℝ} (hphi : Differentiable ℝ phi)
    (q : Z) (j : Fin 3) :
    coordDeriv phi q j = fderiv ℝ phi q (Pi.single j 1) := by
  have hl := (hphi q).hasFDerivAt.comp_hasDerivAt_of_eq (q j)
    (hasDerivAt_update q j (q j)) (by simp)
  exact hl.deriv

theorem contDiff_coordDeriv {phi : Z → ℝ}
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => coordDeriv phi q j) := by
  have he : (fun q => coordDeriv phi q j) =
      (fun q => fderiv ℝ phi q (Pi.single j 1)) :=
    funext (fun q => coordDeriv_eq_fderiv (hphi.differentiable (by simp)) q j)
  rw [he]
  exact (hphi.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem tsupport_coordDeriv_subset {phi : Z → ℝ} (hphi : Differentiable ℝ phi)
    (j : Fin 3) : tsupport (fun q => coordDeriv phi q j) ⊆ tsupport phi := by
  apply closure_minimal _ isClosed_closure
  intro q hq
  by_contra hn
  apply hq
  change coordDeriv phi q j = 0
  rw [coordDeriv_eq_fderiv hphi, fderiv_of_not_mem_tsupport ℝ hn]
  rfl

theorem continuous_scalarLaplacian {phi : Z → ℝ}
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) : Continuous (scalarLaplacian phi) := by
  exact continuous_finset_sum _ fun j _ =>
    (contDiff_coordDeriv (contDiff_coordDeriv hphi j) j).continuous

theorem scalarLaplacian_zero_off_tsupport {phi : Z → ℝ}
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) {q : Z} (hq : q ∉ tsupport phi) :
    scalarLaplacian phi q = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hsub := (tsupport_coordDeriv_subset
    ((contDiff_coordDeriv hphi j).differentiable (by simp)) j).trans
    (tsupport_coordDeriv_subset (hphi.differentiable (by simp)) j)
  by_contra hne
  exact hq (hsub (subset_tsupport _ hne))

/-- Exactly the N2I940 convergence telescope; no evaluation identity is asserted. -/
theorem newtonian_laplacian_test_integrable
    (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hc : HasCompactSupport phi) :
    Integrable (fun q : Z => KerRealPuncturedKernel933.newtonian q *
      scalarLaplacian phi q) (volume : Measure Z) := by
  have hN := KerRealNewtonianLocalIntegrability942.newtonian_integrableOn_compact
    (tsupport phi) hc
  have hprod := hN.mul_continuousOn (continuous_scalarLaplacian hphi).continuousOn hc
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport phi) ?_).mp hprod
  intro q hq
  by_contra hn
  apply hq
  change KerRealPuncturedKernel933.newtonian q * scalarLaplacian phi q = 0
  rw [scalarLaplacian_zero_off_tsupport hphi hn, mul_zero]

end KerRealNewtonianTestIntegrability944
