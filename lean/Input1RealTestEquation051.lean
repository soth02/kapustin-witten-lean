import Input1TestSplit051
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff
namespace Input1RealTestEquation051

theorem equation_of_real_tests (a : TransposeTest1562.Coefficients)
    (ha : TransposeTest1562.SmoothCoefficients a)
    (F0 : RegularDistribution1545.E → RegularDistribution1545.I → ℂ)
    (hF0 : RegularDistribution1545.CoordL1 F0) (i : RegularDistribution1545.I)
    (hreal : ∀ φ : RegularDistribution1545.E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ RegularDistribution1545.B →
      (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
        TransposeTest1562.transposeTest a i j (fun y => (φ y : ℂ)) z * F0 z j) = 0)
    (ψ : RegularDistribution1545.E → ℂ) (hψ : RegularDistribution1545.IsTest ψ) :
    (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
      TransposeTest1562.transposeTest a i j ψ z * F0 z j) = 0 := by
  have hr := Input1TestSplit051.re_isTest ψ hψ
  have hi := Input1TestSplit051.im_isTest ψ hψ
  have sr : tsupport (fun y => (ψ y).re) ⊆ RegularDistribution1545.B := by
    refine (closure_mono ?_).trans hψ.2.2
    intro y hy
    rw [Function.mem_support] at hy ⊢
    intro hz
    exact hy (by simp [hz])
  have si : tsupport (fun y => (ψ y).im) ⊆ RegularDistribution1545.B := by
    refine (closure_mono ?_).trans hψ.2.2
    intro y hy
    rw [Function.mem_support] at hy ⊢
    intro hz
    exact hy (by simp [hz])
  have er := hreal (fun y => (ψ y).re) (Complex.reCLM.contDiff.comp hψ.1)
    (hψ.2.1.comp_left (g := fun z : ℂ => z.re) (by simp)) sr
  have ei := hreal (fun y => (ψ y).im) (Complex.imCLM.contDiff.comp hψ.1)
    (hψ.2.1.comp_left (g := fun z : ℂ => z.im) (by simp)) si
  calc
    _ = (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
          TransposeTest1562.transposeTest a i j (fun y => ((ψ y).re : ℂ)) z * F0 z j) +
        Complex.I * (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
          TransposeTest1562.transposeTest a i j (fun y => ((ψ y).im : ℂ)) z * F0 z j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      have ir := (RegularDistribution1545.product_integrable F0 hF0 j
        (TransposeTest1562.transposeTest_isTest a ha i j _ hr)).integrableOn (s := RegularDistribution1545.B)
      have ii := (RegularDistribution1545.product_integrable F0 hF0 j
        (TransposeTest1562.transposeTest_isTest a ha i j _ hi)).integrableOn (s := RegularDistribution1545.B)
      simp_rw [Input1TestSplit051.transpose_re_im a ha i j ψ hψ, add_mul, mul_assoc]
      rw [integral_add ir (ii.const_mul Complex.I), integral_const_mul]
    _ = 0 := by rw [er, ei]; simp

end Input1RealTestEquation051

