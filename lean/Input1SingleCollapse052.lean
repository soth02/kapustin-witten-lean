import Input1ActualSmooth1565
set_option autoImplicit false
open scoped BigOperators
namespace Input1SingleCollapse052

theorem six_term_single (lambda : ℝ) (φ : RegularDistribution1545.E → ℝ)
    (F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V)
    (i : RegularDistribution1545.I)
    (hF : ∀ (y : RegularDistribution1545.E) (i' : RegularDistribution1545.I),
      F y i' = if i' = i then φ y else 0)
    (j : RegularDistribution1545.I) (z : RegularDistribution1545.E) :
    (∑ i' : RegularDistribution1545.I,
      (Input1ActualSmooth1565.realCoeff lambda 0 z i' j * F z i' -
        fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 1 y i' j * F y i') z
          (TransposeTest1562.basis 0) -
        fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 2 y i' j * F y i') z
          (TransposeTest1562.basis 1) +
        fderiv ℝ (fun y => fderiv ℝ
          (fun y' => Input1ActualSmooth1565.realCoeff lambda 3 y' i' j * F y' i') y
            (TransposeTest1562.basis 0)) z (TransposeTest1562.basis 0) +
        fderiv ℝ (fun y => fderiv ℝ
          (fun y' => Input1ActualSmooth1565.realCoeff lambda 4 y' i' j * F y' i') y
            (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 0) +
        fderiv ℝ (fun y => fderiv ℝ
          (fun y' => Input1ActualSmooth1565.realCoeff lambda 5 y' i' j * F y' i') y
            (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1))) =
    Input1ActualSmooth1565.realCoeff lambda 0 z i j * φ z -
      fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 1 y i j * φ y) z
        (TransposeTest1562.basis 0) -
      fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 2 y i j * φ y) z
        (TransposeTest1562.basis 1) +
      fderiv ℝ (fun y => fderiv ℝ
        (fun y' => Input1ActualSmooth1565.realCoeff lambda 3 y' i j * φ y') y
          (TransposeTest1562.basis 0)) z (TransposeTest1562.basis 0) +
      fderiv ℝ (fun y => fderiv ℝ
        (fun y' => Input1ActualSmooth1565.realCoeff lambda 4 y' i j * φ y') y
          (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 0) +
      fderiv ℝ (fun y => fderiv ℝ
        (fun y' => Input1ActualSmooth1565.realCoeff lambda 5 y' i j * φ y') y
          (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1) := by
  -- Finset.sum_eq_single: only the summand at i' = i survives.
  rw [Finset.sum_eq_single i]
  · -- at i' = i, hF turns F y i into phi y inside every word
    simp only [hF, ↓reduceIte]
  · -- at i' ≠ i, hF turns F y i' into 0, every word is a derivative of the zero function
    intro i' _ hne
    simp only [hF, if_neg hne, mul_zero, fderiv_const_apply,
      ContinuousLinearMap.zero_apply, sub_zero, add_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

end Input1SingleCollapse052
