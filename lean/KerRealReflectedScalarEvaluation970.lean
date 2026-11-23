import KerRealCubicalEvaluation951
import KerRealNewtonianTestIntegrability944
import KerRealFixedCutoffs934
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace KerRealReflectedScalarEvaluation970

/-- First reflection derivative: the literal update-line derivative of `p ↦ f (z - p)`
is minus the derivative of `f` at the reflected point.  No regularity is needed:
`deriv_comp_const_sub` holds for every function. -/
theorem coordDeriv_reflect (f : KerRealE1SymbolBridge924.Z → ℝ)
    (z t : KerRealE1SymbolBridge924.Z) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv (fun p => f (z - p)) t j =
      -KerRealE1SymbolBridge924.coordDeriv f (z - t) j := by
  unfold KerRealE1SymbolBridge924.coordDeriv
  have he : (fun s : ℝ => f (z - Function.update t j s)) =
      (fun s : ℝ => (fun u : ℝ => f (Function.update (z - t) j u)) (z j - s)) := by
    funext s
    congr 1
    funext i
    by_cases hi : i = j
    · subst hi
      simp [Function.update]
    · simp [Function.update, hi]
  rw [he]
  exact deriv_comp_const_sub (f := fun u : ℝ => f (Function.update (z - t) j u))
    (a := z j) (x := t j)

theorem coordDeriv_neg (g : KerRealE1SymbolBridge924.Z → ℝ)
    (x : KerRealE1SymbolBridge924.Z) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv (fun q => -g q) x j =
      -KerRealE1SymbolBridge924.coordDeriv g x j := by
  unfold KerRealE1SymbolBridge924.coordDeriv
  exact deriv.neg

/-- Second reflection derivative: the two minus signs cancel, at arbitrary `phi, z, t, j`. -/
theorem coordDeriv2_reflect (phi : KerRealE1SymbolBridge924.Z → ℝ)
    (z t : KerRealE1SymbolBridge924.Z) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv
        (fun p => KerRealE1SymbolBridge924.coordDeriv (fun p' => phi (z - p')) p j) t j =
      KerRealE1SymbolBridge924.coordDeriv
        (fun q => KerRealE1SymbolBridge924.coordDeriv phi q j) (z - t) j := by
  have h1 : (fun p => KerRealE1SymbolBridge924.coordDeriv (fun p' => phi (z - p')) p j) =
      (fun p => (fun q => -KerRealE1SymbolBridge924.coordDeriv phi q j) (z - p)) := by
    funext p
    exact coordDeriv_reflect phi z p j
  rw [h1, coordDeriv_reflect (fun q => -KerRealE1SymbolBridge924.coordDeriv phi q j) z t j,
    coordDeriv_neg, neg_neg]

theorem scalarLaplacian_reflect (phi : KerRealE1SymbolBridge924.Z → ℝ)
    (z t : KerRealE1SymbolBridge924.Z) :
    KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => phi (z - p)) t =
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi (z - t) := by
  unfold KerRealNewtonianTestIntegrability944.scalarLaplacian
  exact Finset.sum_congr rfl (fun j _ => coordDeriv2_reflect phi z t j)

theorem newtonian_reflected_test
    (phi : KerRealE1SymbolBridge924.Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (hc : HasCompactSupport phi)
    (z : KerRealE1SymbolBridge924.Z) :
    Integrable (fun q : KerRealE1SymbolBridge924.Z =>
      KerRealPuncturedKernel933.newtonian (z-q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q)
      (volume : Measure KerRealE1SymbolBridge924.Z) ∧
    -(∫ q : KerRealE1SymbolBridge924.Z,
      KerRealPuncturedKernel933.newtonian (z-q) *
      KerRealNewtonianTestIntegrability944.scalarLaplacian phi q
      ∂(volume : Measure KerRealE1SymbolBridge924.Z)) = phi z := by
  have hpsi : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : KerRealE1SymbolBridge924.Z => phi (z - p)) :=
    hphi.comp (contDiff_const.sub contDiff_id)
  have hpsic : HasCompactSupport (fun p : KerRealE1SymbolBridge924.Z => phi (z - p)) :=
    hc.comp_homeomorph (Homeomorph.subLeft z)
  have hL := scalarLaplacian_reflect phi z
  have hint := KerRealNewtonianTestIntegrability944.newtonian_laplacian_test_integrable
    (fun p => phi (z - p)) hpsi hpsic
  have hval := KerRealCubicalEvaluation951.newtonian_test_evaluation
    (fun p => phi (z - p)) hpsi hpsic
  refine ⟨?_, ?_⟩
  · refine (hint.comp_sub_left z).congr (ae_of_all _ (fun q => ?_))
    simp only [hL, sub_sub_cancel]
  · have key : (∫ q : KerRealE1SymbolBridge924.Z,
        KerRealPuncturedKernel933.newtonian (z-q) *
        KerRealNewtonianTestIntegrability944.scalarLaplacian phi q
        ∂(volume : Measure KerRealE1SymbolBridge924.Z)) =
        ∫ t : KerRealE1SymbolBridge924.Z, KerRealPuncturedKernel933.newtonian t *
          KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => phi (z - p)) t
          ∂(volume : Measure KerRealE1SymbolBridge924.Z) := by
      refine Eq.trans ?_ (integral_sub_left_eq_self (fun t : KerRealE1SymbolBridge924.Z =>
        KerRealPuncturedKernel933.newtonian t *
          KerRealNewtonianTestIntegrability944.scalarLaplacian (fun p => phi (z - p)) t)
        (volume : Measure KerRealE1SymbolBridge924.Z) z)
      congr 1
      funext q
      simp only [hL, sub_sub_cancel]
    rw [key, hval]
    simp

end KerRealReflectedScalarEvaluation970
