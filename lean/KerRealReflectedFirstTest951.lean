import KerRealFirstTestEquality948
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff

namespace KerRealReflectedFirstTest951
abbrev Z := KerRealE1SymbolBridge924.Z

/-- The reflected test `t ↦ phi (z - t)` is smooth. -/
theorem reflect_contDiff (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (z : Z) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun t : Z => phi (z - t)) :=
  hphi.comp (contDiff_const.sub contDiff_id)

/-- The reflected test is compactly supported (pullback by the homeomorphism `t ↦ z - t`). -/
theorem reflect_hasCompactSupport (phi : Z → ℝ) (hc : HasCompactSupport phi) (z : Z) :
    HasCompactSupport (fun t : Z => phi (z - t)) :=
  hc.comp_homeomorph (Homeomorph.subLeft z)

/-- Chain rule for the literal update-line derivative of the reflected test. -/
theorem reflect_coordDeriv (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (z t : Z) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv (fun q : Z => phi (z - q)) t j =
      -KerRealE1SymbolBridge924.coordDeriv phi (z - t) j := by
  rw [KerRealFirstTestIntegrability945.coordDeriv_eq_fderiv _ (reflect_contDiff phi hphi z),
    KerRealFirstTestIntegrability945.coordDeriv_eq_fderiv _ hphi]
  have hf := (hphi.differentiable (by simp) (z - t)).hasFDerivAt
  have hg : HasFDerivAt (fun q : Z => z - q) (-ContinuousLinearMap.id ℝ Z) t :=
    (hasFDerivAt_id t).const_sub z
  have h : HasFDerivAt (fun q : Z => phi (z - q))
      ((fderiv ℝ phi (z - t)).comp (-ContinuousLinearMap.id ℝ Z)) t := hf.comp t hg
  rw [h.fderiv]
  simp

/-- The reflected-variable pullback of the second integrand. -/
theorem reflect_second_pointwise (phi : Z → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (z t : Z) (j : Fin 3) :
    KerRealPuncturedKernel933.newtonian t * KerRealE1SymbolBridge924.coordDeriv phi (z - t) j =
      -(KerRealPuncturedKernel933.newtonian t *
        KerRealE1SymbolBridge924.coordDeriv (fun q : Z => phi (z - q)) t j) := by
  rw [reflect_coordDeriv phi hphi z t j]
  ring

/-- N3R: the accepted first-test law transported to every center `z`. -/
theorem newtonian_first_reflected
    (j : Fin 3) (phi : Z → ℝ)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (hc : HasCompactSupport phi)
    (z : Z) :
    Integrable (fun q : Z => KerRealPuncturedKernel933.kappa (z-q) j * phi q)
      (volume : Measure Z) ∧
    Integrable (fun q : Z => KerRealPuncturedKernel933.newtonian (z-q) *
      KerRealE1SymbolBridge924.coordDeriv phi q j) (volume : Measure Z) ∧
    (∫ q : Z, KerRealPuncturedKernel933.kappa (z-q) j * phi q
      ∂(volume : Measure Z)) =
      -(∫ q : Z, KerRealPuncturedKernel933.newtonian (z-q) *
        KerRealE1SymbolBridge924.coordDeriv phi q j ∂(volume : Measure Z)) := by
  have hpsi := reflect_contDiff phi hphi z
  have hcpsi := reflect_hasCompactSupport phi hc z
  obtain ⟨hk, hd⟩ := KerRealFirstTestIntegrability945.newtonian_first_test_integrable
    j (fun t : Z => phi (z - t)) hpsi hcpsi
  have heq := KerRealFirstTestEquality948.newtonian_first_test_equality
    j (fun t : Z => phi (z - t)) hpsi hcpsi
  have hgi : Integrable (fun t : Z => KerRealPuncturedKernel933.newtonian t *
      KerRealE1SymbolBridge924.coordDeriv phi (z - t) j) (volume : Measure Z) := by
    simp only [reflect_second_pointwise phi hphi z _ j]
    exact hd.neg
  have ik := hk.comp_sub_left z
  have id' := hgi.comp_sub_left z
  simp only [sub_sub_cancel] at ik id'
  have Ik := integral_sub_left_eq_self (fun t : Z => KerRealPuncturedKernel933.kappa t j *
      phi (z - t)) (volume : Measure Z) z
  have Id := integral_sub_left_eq_self (fun t : Z => KerRealPuncturedKernel933.newtonian t *
      KerRealE1SymbolBridge924.coordDeriv phi (z - t) j) (volume : Measure Z) z
  simp only [sub_sub_cancel] at Ik Id
  refine ⟨ik, id', ?_⟩
  rw [Ik, Id]
  simp only [reflect_second_pointwise phi hphi z _ j, integral_neg, neg_neg]
  exact heq

end KerRealReflectedFirstTest951
