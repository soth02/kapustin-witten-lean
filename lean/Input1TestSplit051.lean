import Input1ActualSmooth1565
set_option autoImplicit false
open scoped BigOperators ContDiff
namespace Input1TestSplit051

/-! Real/imaginary split of a disk test inside `TransposeTest1562.transposeTest`.
Frozen telescope: STATEMENT.lean of card INPUT1-P-REAL-IMAGINARY-SPLIT-OF-A-DISK-TEST-INSI-Lean
(sha256 0b4c6f3e...). Only the proof tails are new; the three frozen statements are unchanged. -/

theorem re_isTest (ψ : RegularDistribution1545.E → ℂ) (hψ : RegularDistribution1545.IsTest ψ) :
    RegularDistribution1545.IsTest (fun y => ((ψ y).re : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun y => ((ψ y).re : ℂ)) = (Complex.ofRealCLM ∘ Complex.reCLM ∘ ψ) := by
      funext y
      simp
    rw [hfun]
    exact Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hψ.1)
  · exact hψ.2.1.comp_left (g := fun z : ℂ => ((z.re : ℝ) : ℂ)) (by simp)
  · refine (closure_mono ?_).trans hψ.2.2
    intro y hy
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    simp [h0]

theorem im_isTest (ψ : RegularDistribution1545.E → ℂ) (hψ : RegularDistribution1545.IsTest ψ) :
    RegularDistribution1545.IsTest (fun y => ((ψ y).im : ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hfun : (fun y => ((ψ y).im : ℂ)) = (Complex.ofRealCLM ∘ Complex.imCLM ∘ ψ) := by
      funext y
      simp
    rw [hfun]
    exact Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hψ.1)
  · exact hψ.2.1.comp_left (g := fun z : ℂ => ((z.im : ℝ) : ℂ)) (by simp)
  · refine (closure_mono ?_).trans hψ.2.2
    intro y hy
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    simp [h0]

/-- One coordinate partial derivative of `F + I * G` at a point of differentiability. -/
theorem partial_add_I (j : Fin 2) (F G : RegularDistribution1545.E → ℂ)
    (x : RegularDistribution1545.E)
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    TransposeTest1562.partialDeriv j (fun y => F y + Complex.I * G y) x =
      TransposeTest1562.partialDeriv j F x + Complex.I * TransposeTest1562.partialDeriv j G x := by
  have h1 : HasFDerivAt (fun y => F y + Complex.I * G y)
      (fderiv ℝ F x + Complex.I • fderiv ℝ G x) x :=
    hF.hasFDerivAt.add (hG.hasFDerivAt.const_mul Complex.I)
  simp only [TransposeTest1562.partialDeriv, h1.fderiv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul]

/-- Every word derivative of `f + I * g` splits, for smooth `f` and `g`. -/
theorem derivative_add_I (w : List (Fin 2)) (f g : RegularDistribution1545.E → ℂ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    TransposeTest1562.derivative w (fun y => f y + Complex.I * g y) =
      fun y => TransposeTest1562.derivative w f y +
        Complex.I * TransposeTest1562.derivative w g y := by
  induction w with
  | nil => rfl
  | cons j js ih =>
    funext x
    have hdf : DifferentiableAt ℝ (TransposeTest1562.derivative js f) x :=
      ((TransposeTest1562.derivative_smooth js f hf).differentiable (by simp)) x
    have hdg : DifferentiableAt ℝ (TransposeTest1562.derivative js g) x :=
      ((TransposeTest1562.derivative_smooth js g hg).differentiable (by simp)) x
    have e : TransposeTest1562.derivative (j :: js) (fun y => f y + Complex.I * g y) =
        TransposeTest1562.partialDeriv j
          (TransposeTest1562.derivative js (fun y => f y + Complex.I * g y)) := rfl
    rw [e, ih]
    exact partial_add_I j _ _ x hdf hdg

theorem transpose_re_im (a : TransposeTest1562.Coefficients)
    (ha : TransposeTest1562.SmoothCoefficients a) (i j : RegularDistribution1545.I)
    (ψ : RegularDistribution1545.E → ℂ) (hψ : RegularDistribution1545.IsTest ψ)
    (x : RegularDistribution1545.E) :
    TransposeTest1562.transposeTest a i j ψ x =
      TransposeTest1562.transposeTest a i j (fun y => ((ψ y).re : ℂ)) x +
        Complex.I * TransposeTest1562.transposeTest a i j (fun y => ((ψ y).im : ℂ)) x := by
  by_cases hx : x ∈ RegularDistribution1545.B
  · simp only [TransposeTest1562.transposeTest, if_pos hx]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _
    have hf : ContDiff ℝ ∞ (fun y => a k y i j * ((ψ y).re : ℂ)) :=
      TransposeTest1562.product_smooth (fun y => a k y i j) (ha k i j) _ (re_isTest ψ hψ)
    have hg : ContDiff ℝ ∞ (fun y => a k y i j * ((ψ y).im : ℂ)) :=
      TransposeTest1562.product_smooth (fun y => a k y i j) (ha k i j) _ (im_isTest ψ hψ)
    have hpt : (fun y => a k y i j * ψ y) =
        fun y => a k y i j * ((ψ y).re : ℂ) + Complex.I * (a k y i j * ((ψ y).im : ℂ)) := by
      funext y
      linear_combination (a k y i j) * (Complex.re_add_im (ψ y)).symm
    have key : TransposeTest1562.derivative (TransposeTest1562.word k)
          (fun y => a k y i j * ψ y) x =
        TransposeTest1562.derivative (TransposeTest1562.word k)
            (fun y => a k y i j * ((ψ y).re : ℂ)) x +
          Complex.I * TransposeTest1562.derivative (TransposeTest1562.word k)
            (fun y => a k y i j * ((ψ y).im : ℂ)) x := by
      rw [hpt]
      exact congrFun (derivative_add_I (TransposeTest1562.word k) _ _ hf hg) x
    rw [key]
    ring
  · simp [TransposeTest1562.transposeTest, hx]

end Input1TestSplit051
