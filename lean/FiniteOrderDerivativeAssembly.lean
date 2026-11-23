import FirstDerivativeAssembly

noncomputable section
set_option autoImplicit false
namespace KWFiniteOrderDerivativeAssembly
open KWTargetPerturbation KWKernelDerivativeBounds KWFirstDerivativeAssembly
open scoped ContDiff

theorem linear_eq_coordinateMap (L : Point →L[ℝ] ℝ) :
    L = coordinateMap (fun i _ => L (Pi.single i 1)) 0 := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  have h := scalar_linear_norm_four
    (L-coordinateMap (fun i _ => L (Pi.single i 1)) 0) 0 le_rfl (by
      intro i
      simp only [ContinuousLinearMap.sub_apply,coordinateMap_single,sub_self,abs_zero,le_refl])
  simpa using h

theorem contDiff_coordinateMap (n : ℕ) (a : Fin 4 → Point → ℝ)
    (ha : ∀i,ContDiff ℝ n (a i)) : ContDiff ℝ n (coordinateMap a) := by
  apply ContDiff.sum
  intro i _
  exact (ha i).smul contDiff_const

/-- A single natural-order assembly, not a sequence of separately proved orders. -/
theorem contDiff_succ_of_coordinate_derivatives (n : ℕ) (f : Point → ℝ)
    (hf : Differentiable ℝ f)
    (hd : ∀i : Fin 4,ContDiff ℝ n (fun x => fderiv ℝ f x (Pi.single i 1))) :
    ContDiff ℝ (n+1) f := by
  apply contDiff_succ_iff_hasFDerivAt.mpr
  refine ⟨coordinateMap (fun i x => fderiv ℝ f x (Pi.single i 1)),
    contDiff_coordinateMap n _ hd,?_⟩
  intro x
  have heq : fderiv ℝ f x = coordinateMap (fun i x => fderiv ℝ f x (Pi.single i 1)) x := by
    exact linear_eq_coordinateMap (fderiv ℝ f x)
  rw [←heq]
  exact (hf x).hasFDerivAt

end KWFiniteOrderDerivativeAssembly
