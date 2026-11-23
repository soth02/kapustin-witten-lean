import Input1ComplexBridge056
import Input1SingleCollapse052
import Input1UpperGraphGeometry1547
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators ContDiff
namespace Input1RealTestOfVector052

section Helpers
open RegularDistribution1545 TransposeTest1562 Input1ActualSmooth1565

/-- The real scalar six-term expression at component `i`, test `φ`, index `j`, point `z`
(literally the right side of `Input1SingleCollapse052.six_term_single` and the real part
inside `Input1ComplexBridge056.transpose_ofReal`). -/
noncomputable def sixTerm (lambda : ℝ) (φ : E → ℝ) (i j : I) (z : E) : ℝ :=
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
        (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1)

/-- Accepted supplier SC1 (`six_term_single`), with its right side named `sixTerm`. -/
theorem collapse_eq (lambda : ℝ) (φ : E → ℝ) (F : E → KWKerRealSourceBindCore717.V) (i : I)
    (hF : ∀ (y : E) (i' : I), F y i' = if i' = i then φ y else 0) (j : I) (z : E) :
    (∑ i' : I,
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
    sixTerm lambda φ i j z :=
  Input1SingleCollapse052.six_term_single lambda φ F i hF j z

/-- Supplier TB1R (`transpose_ofReal`, complex-bridge-1602), with its real side named. -/
theorem bridge_eq (lambda : ℝ) (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (i j : I) (x : E)
    (hx : x ∈ B) :
    TransposeTest1562.transposeTest (Input1ActualSmooth1565.actualCoeff lambda) i j
        (fun y => (φ y : ℂ)) x = ((sixTerm lambda φ i j x : ℝ) : ℂ) :=
  Input1ComplexBridge056.transpose_ofReal lambda φ hφ i j x hx

/-- `ofReal ∘ φ` is a disk test (the argument of `RepUnique1563.real_test`, reproduced
inline because 1563 is not on this build path). -/
theorem real_test_inline {φ : E → ℝ} (hd : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    IsTest (fun x => (φ x : ℂ)) := by
  refine ⟨Complex.ofRealCLM.contDiff.comp hd,
    hc.comp_left (g := Complex.ofReal) (by rfl), ?_⟩
  apply subset_trans (closure_mono ?_) hs
  intro x hx
  change (φ x : ℂ) ≠ 0 at hx
  change φ x ≠ 0
  intro hz
  exact hx (by simp [hz])

/-- The single-component vector test `φ • e_i` and its component formula. -/
theorem single_apply_eq (φ : E → ℝ) (i : I) (y : E) (i' : I) :
    (φ y • (EuclideanSpace.single i (1 : ℝ) : KWKerRealSourceBindCore717.V)) i' =
      if i' = i then φ y else 0 := by
  rw [PiLp.smul_apply, EuclideanSpace.single_apply]
  split_ifs <;> simp

/-- Step (2): the vector Equation at `F = φ • e_i`, collapsed to the scalar six-term form. -/
theorem scalar_equation
    (f0 : KWKerRealSourceBindCore717.Sphere → KWKerRealSourceBindCore717.V) (lambda : ℝ)
    (F : E → KWKerRealSourceBindCore717.V) (i : I) (φ : E → ℝ)
    (hF : ∀ (y : E) (i' : I), F y i' = if i' = i then φ y else 0)
    (h2 : (∫ z in RegularDistribution1545.B, ∑ j : RegularDistribution1545.I,
      Input1UpperGraphGeometry1547.pullback f0 z j *
      (∑ i : RegularDistribution1545.I,
        (Input1ActualSmooth1565.realCoeff lambda 0 z i j * F z i -
          fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 1 y i j * F y i) z
            (TransposeTest1562.basis 0) -
          fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 2 y i j * F y i) z
            (TransposeTest1562.basis 1) +
          fderiv ℝ (fun y => fderiv ℝ
            (fun y' => Input1ActualSmooth1565.realCoeff lambda 3 y' i j * F y' i) y
              (TransposeTest1562.basis 0)) z (TransposeTest1562.basis 0) +
          fderiv ℝ (fun y => fderiv ℝ
            (fun y' => Input1ActualSmooth1565.realCoeff lambda 4 y' i j * F y' i) y
              (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 0) +
          fderiv ℝ (fun y => fderiv ℝ
            (fun y' => Input1ActualSmooth1565.realCoeff lambda 5 y' i j * F y' i) y
              (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1)))) = 0) :
    (∫ z in B, ∑ j : I, Input1UpperGraphGeometry1547.pullback f0 z j *
      sixTerm lambda φ i j z) = 0 := by
  refine Eq.trans ?_ h2
  congr 1
  funext z
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [collapse_eq lambda φ F i hF j z]

/-- Steps (3)-(5): the complex real-test sum equals the real inclusion of the scalar
vector-test integral. -/
theorem complex_sum_eq
    (f0 : KWKerRealSourceBindCore717.Sphere → KWKerRealSourceBindCore717.V) (lambda : ℝ)
    (hL1 : RegularDistribution1545.CoordL1
      (fun z i => ((Input1UpperGraphGeometry1547.pullback f0 z i : ℝ) : ℂ)))
    (i : I) (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ B) :
    (∑ j : I, ∫ z in B,
      TransposeTest1562.transposeTest (Input1ActualSmooth1565.actualCoeff lambda) i j
        (fun y => (φ y : ℂ)) z *
      ((Input1UpperGraphGeometry1547.pullback f0 z j : ℝ) : ℂ)) =
    (((∫ z in B, ∑ j : I, Input1UpperGraphGeometry1547.pullback f0 z j *
      sixTerm lambda φ i j z) : ℝ) : ℂ) := by
  have htest : IsTest (fun y => (φ y : ℂ)) := real_test_inline hφ hc hs
  have hint : ∀ j ∈ (Finset.univ : Finset I), Integrable (fun z =>
      TransposeTest1562.transposeTest (Input1ActualSmooth1565.actualCoeff lambda) i j
        (fun y => (φ y : ℂ)) z *
      ((Input1UpperGraphGeometry1547.pullback f0 z j : ℝ) : ℂ)) (volume.restrict B) := by
    intro j _
    have hT := TransposeTest1562.transposeTest_isTest
      (Input1ActualSmooth1565.actualCoeff lambda)
      (Input1ActualSmooth1565.actualCoeff_smooth lambda) i j _ htest
    exact (RegularDistribution1545.product_integrable
      (fun z i => ((Input1UpperGraphGeometry1547.pullback f0 z i : ℝ) : ℂ)) hL1 j hT).integrableOn
  rw [← integral_finset_sum Finset.univ hint, ← integral_complex_ofReal]
  refine setIntegral_congr_fun TransposeTest1562.B_open.measurableSet ?_
  intro z hz
  simp only [Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [bridge_eq lambda φ hφ i j z hz, Complex.ofReal_mul]
  ring

end Helpers

theorem real_tests_of_vector_equation
    (f0 : KWKerRealSourceBindCore717.Sphere → KWKerRealSourceBindCore717.V) (lambda : ℝ)
    (hL1 : RegularDistribution1545.CoordL1
      (fun z i => ((Input1UpperGraphGeometry1547.pullback f0 z i : ℝ) : ℂ)))
    (H2 : ∀ F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V,
      ContDiff ℝ ∞ F → HasCompactSupport F → tsupport F ⊆ RegularDistribution1545.B →
      (∫ z in RegularDistribution1545.B, ∑ j : RegularDistribution1545.I,
        Input1UpperGraphGeometry1547.pullback f0 z j *
        (∑ i : RegularDistribution1545.I,
          (Input1ActualSmooth1565.realCoeff lambda 0 z i j * F z i -
            fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 1 y i j * F y i) z
              (TransposeTest1562.basis 0) -
            fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 2 y i j * F y i) z
              (TransposeTest1562.basis 1) +
            fderiv ℝ (fun y => fderiv ℝ
              (fun y' => Input1ActualSmooth1565.realCoeff lambda 3 y' i j * F y' i) y
                (TransposeTest1562.basis 0)) z (TransposeTest1562.basis 0) +
            fderiv ℝ (fun y => fderiv ℝ
              (fun y' => Input1ActualSmooth1565.realCoeff lambda 4 y' i j * F y' i) y
                (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 0) +
            fderiv ℝ (fun y => fderiv ℝ
              (fun y' => Input1ActualSmooth1565.realCoeff lambda 5 y' i j * F y' i) y
                (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1)))) = 0)
    (i : RegularDistribution1545.I) (φ : RegularDistribution1545.E → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ RegularDistribution1545.B) :
    (∑ j : RegularDistribution1545.I, ∫ z in RegularDistribution1545.B,
      TransposeTest1562.transposeTest (Input1ActualSmooth1565.actualCoeff lambda) i j
        (fun y => (φ y : ℂ)) z *
      ((Input1UpperGraphGeometry1547.pullback f0 z j : ℝ) : ℂ)) = 0 := by
  have hFsm : ContDiff ℝ ∞ (fun y => φ y •
      (EuclideanSpace.single i (1 : ℝ) : KWKerRealSourceBindCore717.V)) :=
    hφ.smul contDiff_const
  have hFc : HasCompactSupport (fun y => φ y •
      (EuclideanSpace.single i (1 : ℝ) : KWKerRealSourceBindCore717.V)) :=
    hc.smul_right
  have hFs : tsupport (fun y => φ y •
      (EuclideanSpace.single i (1 : ℝ) : KWKerRealSourceBindCore717.V)) ⊆
      RegularDistribution1545.B :=
    (tsupport_smul_subset_left _ _).trans hs
  have h2 := scalar_equation f0 lambda _ i φ (single_apply_eq φ i)
    (H2 _ hFsm hFc hFs)
  rw [complex_sum_eq f0 lambda hL1 i φ hφ hc hs, h2, Complex.ofReal_zero]

end Input1RealTestOfVector052
