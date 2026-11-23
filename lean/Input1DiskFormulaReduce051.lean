import Input1PrincipalFlux1572
set_option autoImplicit false
open scoped BigOperators ContDiff
noncomputable section
open RegularDistribution1545 TransposeTest1562
open Input1ActualSmooth1565
namespace Input1DiskFormulaReduce051

theorem lambda_split (lambda : ℝ) (k : Fin 6) (z : RegularDistribution1545.E) :
    Input1ActualSmooth1565.realCoeff lambda k z =
      Input1ActualSmooth1565.realCoeff 0 k z -
        (if k = 0 then lambda ^ 2 else 0) • Input1ActualSmooth1565.idM := by
  fin_cases k <;> simp [realCoeff]



-- A diagonal coefficient can be collapsed under ANY function operator that sends zero to zero.
theorem diagonal_sum (T : (E → ℝ) → ℝ) (hT : T (fun _ => 0) = 0)
    (s : E → ℝ) (F : E → KWKerRealSourceBindCore717.V) (j : I) :
    (∑ i : I, T (fun y => (s y • idM) i j * F y i)) =
      T (fun y => s y * F y j) := by
  classical
  rw [Finset.sum_eq_single j]
  · congr 1; funext y; simp [idM]
  · intro i _ hij
    have he : (fun y => (s y • idM) i j * F y i) = (fun _ => 0) := by
      funext y; simp [idM, hij]
    rw [he, hT]
  · simp

theorem lower_diff (F : E → KWKerRealSourceBindCore717.V)
    (hF : ∀ i : I, ContDiffOn ℝ 2 (fun y => F y i) B)
    (z : E) (hz : z ∈ B) (i j : I) (b : Fin 2) :
    DifferentiableAt ℝ (fun y => (∑ l : Fin 3, v y l b * H y l i j) * F y i) z := by
  apply DifferentiableAt.mul
  · apply DifferentiableAt.sum
    intro l _
    exact (((v_smooth l b).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp)).mul
      (((H_entry_smooth l i j).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by simp))
  · exact ((hF i).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by norm_num)

theorem first_split (lambda : ℝ) (F : E → KWKerRealSourceBindCore717.V)
    (hF : ∀ i : I, ContDiffOn ℝ 2 (fun y => F y i) B)
    (z : E) (hz : z ∈ B) (i j : I) (b : Fin 2) :
    fderiv ℝ (fun y => realCoeff lambda (if b = 0 then 1 else 2) y i j * F y i) z (basis b) =
      fderiv ℝ (fun y => ((2 * y b) • idM) i j * F y i) z (basis b) -
      fderiv ℝ (fun y => (∑ l : Fin 3, v y l b * H y l i j) * F y i) z (basis b) := by
  have he : (fun y => realCoeff lambda (if b = 0 then 1 else 2) y i j * F y i) =
      (fun y => ((2 * y b) • idM) i j * F y i -
        (∑ l : Fin 3, v y l b * H y l i j) * F y i) := by
    funext y
    fin_cases b <;> simp [realCoeff, Matrix.sum_apply, sub_mul]
  rw [he, fderiv_sub _ (lower_diff F hF z hz i j b)]
  · rfl
  · have hc : DifferentiableAt ℝ (fun y : E => y b) z :=
      (EuclideanSpace.proj b : E →L[ℝ] ℝ).differentiableAt
    have hf := ((hF i).contDiffAt (B_open.mem_nhds hz)).differentiableAt (by norm_num)
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      (((differentiableAt_const (2 : ℝ)).mul hc).mul (differentiableAt_const (idM i j))).mul hf

theorem disk_formula_reduce (lambda : ℝ)
    (F : RegularDistribution1545.E → KWKerRealSourceBindCore717.V)
    (hF : ∀ i : RegularDistribution1545.I,
      ContDiffOn ℝ 2 (fun y => F y i) RegularDistribution1545.B)
    (z : RegularDistribution1545.E) (hz : z ∈ RegularDistribution1545.B)
    (j : RegularDistribution1545.I) :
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
            (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1))) =
    (fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
        (fun y' : RegularDistribution1545.E => -(1 - y' 0 ^ 2) * F y' j) y
        (TransposeTest1562.basis 0)) z (TransposeTest1562.basis 0) +
      fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
        (fun y' : RegularDistribution1545.E => 2 * y' 0 * y' 1 * F y' j) y
        (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 0) +
      fderiv ℝ (fun y : RegularDistribution1545.E => fderiv ℝ
        (fun y' : RegularDistribution1545.E => -(1 - y' 1 ^ 2) * F y' j) y
        (TransposeTest1562.basis 1)) z (TransposeTest1562.basis 1) -
      fderiv ℝ (fun y : RegularDistribution1545.E => 2 * y 0 * F y j) z
        (TransposeTest1562.basis 0) -
      fderiv ℝ (fun y : RegularDistribution1545.E => 2 * y 1 * F y j) z
        (TransposeTest1562.basis 1)) +
    ((∑ i : RegularDistribution1545.I,
        (Input1ActualSmooth1565.Z z i j +
          ∑ l : Fin 3, 2 * Input1ActualSmooth1565.graphVec z l *
            Input1ActualSmooth1565.H z l i j -
          ∑ l : Fin 3, ∑ b : Fin 2, Input1ActualSmooth1565.v z l b *
            Input1ActualSmooth1565.dH b z l i j) * F z i) +
      ∑ b : Fin 2, ∑ i : RegularDistribution1545.I,
        fderiv ℝ (fun y => (∑ l : Fin 3, Input1ActualSmooth1565.v y l b *
          Input1ActualSmooth1565.H y l i j) * F y i) z (TransposeTest1562.basis b)) -
    lambda ^ 2 * F z j := by
  classical
  have hd0 := diagonal_sum (fun f => fderiv ℝ f z (basis 0)) (by simp) (fun y => 2*y 0) F j
  have hd1 := diagonal_sum (fun f => fderiv ℝ f z (basis 1)) (by simp) (fun y => 2*y 1) F j
  have h00 := diagonal_sum
    (fun f => fderiv ℝ (fun y => fderiv ℝ f y (basis 0)) z (basis 0))
    (by simp) (fun y => -(1-y 0^2)) F j
  have h01 := diagonal_sum
    (fun f => fderiv ℝ (fun y => fderiv ℝ f y (basis 1)) z (basis 0))
    (by simp) (fun y => 2*y 0*y 1) F j
  have h11 := diagonal_sum
    (fun f => fderiv ℝ (fun y => fderiv ℝ f y (basis 1)) z (basis 1))
    (by simp) (fun y => -(1-y 1^2)) F j
  have hm := diagonal_sum (fun f => f z) rfl (fun _ => lambda^2) F j
  dsimp only at hm
  have hz0 : (∑ i : I, realCoeff lambda 0 z i j * F z i) =
      (∑ i : I, (Z z i j + ∑ l : Fin 3, 2*graphVec z l*H z l i j -
        ∑ l : Fin 3, ∑ b : Fin 2, v z l b*dH b z l i j)*F z i) - lambda^2*F z j := by
    rw [← hm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [realCoeff, Matrix.cons_val_zero, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hs0 := first_split lambda F hF z hz
  have hs1 (i : I) := hs0 i j 0
  have hs2 (i : I) := hs0 i j 1
  simp only [ite_true] at hs1
  simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false] at hs2
  simp only [hs1, hs2]
  have hc3 (y : E) : realCoeff lambda 3 y = -(1-y 0^2) • idM := rfl
  have hc4 (y : E) : realCoeff lambda 4 y = (2*y 0*y 1) • idM := rfl
  have hc5 (y : E) : realCoeff lambda 5 y = -(1-y 1^2) • idM := rfl
  simp only [hc3, hc4, hc5]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hz0, hd0, hd1, h00, h01, h11]
  simp only [Fin.sum_univ_two]
  ring


end Input1DiskFormulaReduce051
