import Input1ActualSmooth1565
set_option autoImplicit false
open scoped BigOperators ContDiff
open Filter Topology
set_option relaxedAutoImplicit false
namespace Input1ComplexBridge056

theorem fderiv_ofReal (g : RegularDistribution1545.E → ℝ) (x u : RegularDistribution1545.E)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun y => (g y : ℂ)) x u = ((fderiv ℝ g x u : ℝ) : ℂ) := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  exact congrArg (fun L => L u) h


open RegularDistribution1545 TransposeTest1562 Input1ActualSmooth1565

private theorem second_ofReal (w : E → ℝ) (hw : ContDiffOn ℝ ∞ w B)
    (x : E) (hx : x ∈ B) (b c : Fin 2) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => (w z : ℂ)) y (basis c)) x (basis b) =
      ((fderiv ℝ (fun y => fderiv ℝ w y (basis c)) x (basis b) : ℝ) : ℂ) := by
  have he : (fun y => fderiv ℝ (fun z => (w z : ℂ)) y (basis c)) =ᶠ[nhds x]
      (fun y => ((fderiv ℝ w y (basis c) : ℝ) : ℂ)) := by
    filter_upwards [B_open.mem_nhds hx] with y hy
    exact fderiv_ofReal w y (basis c)
      ((hw.contDiffAt (B_open.mem_nhds hy)).differentiableAt (by simp))
  rw [he.fderiv_eq]
  apply fderiv_ofReal
  have h2 : ContDiffAt ℝ 2 w x :=
    (contDiffOn_infty.mp hw 2).contDiffAt (B_open.mem_nhds hx)
  exact ((h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
    (differentiableAt_const _)

theorem second_ofReal_partial (w : RegularDistribution1545.E → ℝ)
    (hw : ContDiffOn ℝ ∞ w RegularDistribution1545.B)
    (x : RegularDistribution1545.E) (hx : x ∈ RegularDistribution1545.B) (b c : Fin 2) :
    fderiv ℝ (TransposeTest1562.partialDeriv c (fun z => (w z : ℂ))) x
        (TransposeTest1562.basis b) =
      ((fderiv ℝ (fun y => fderiv ℝ w y (TransposeTest1562.basis c)) x
        (TransposeTest1562.basis b) : ℝ) : ℂ) := by
  exact second_ofReal w hw x hx b c

theorem transpose_ofReal (lambda : ℝ) (φ : RegularDistribution1545.E → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (i j : RegularDistribution1545.I) (x : RegularDistribution1545.E)
    (hx : x ∈ RegularDistribution1545.B) :
    TransposeTest1562.transposeTest (Input1ActualSmooth1565.actualCoeff lambda) i j
        (fun y => (φ y : ℂ)) x =
      ((Input1ActualSmooth1565.realCoeff lambda 0 x i j * φ x -
        fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 1 y i j * φ y) x
          (TransposeTest1562.basis 0) -
        fderiv ℝ (fun y => Input1ActualSmooth1565.realCoeff lambda 2 y i j * φ y) x
          (TransposeTest1562.basis 1) +
        fderiv ℝ (fun y => fderiv ℝ
          (fun y' => Input1ActualSmooth1565.realCoeff lambda 3 y' i j * φ y') y
            (TransposeTest1562.basis 0)) x (TransposeTest1562.basis 0) +
        fderiv ℝ (fun y => fderiv ℝ
          (fun y' => Input1ActualSmooth1565.realCoeff lambda 4 y' i j * φ y') y
            (TransposeTest1562.basis 1)) x (TransposeTest1562.basis 0) +
        fderiv ℝ (fun y => fderiv ℝ
          (fun y' => Input1ActualSmooth1565.realCoeff lambda 5 y' i j * φ y') y
            (TransposeTest1562.basis 1)) x (TransposeTest1562.basis 1) : ℝ) : ℂ)  := by
  have hw (k : Fin 6) : ContDiffOn ℝ ∞ (fun y => realCoeff lambda k y i j * φ y) B :=
    ((contDiffOn_pi.1 (contDiffOn_pi.1 (realCoeff_smooth lambda k) i)) j).mul hφ.contDiffOn
  have hd (k : Fin 6) : DifferentiableAt ℝ (fun y => realCoeff lambda k y i j * φ y) x :=
    ((hw k).contDiffAt (B_open.mem_nhds hx)).differentiableAt (by simp)
  have hc (k : Fin 6) : (fun y => actualCoeff lambda k y i j * (φ y : ℂ)) =
      (fun y => ((realCoeff lambda k y i j * φ y : ℝ) : ℂ)) := by
    funext y
    exact (Complex.ofReal_mul _ _).symm
  rw [transposeTest, if_pos hx, Fin.sum_univ_six]
  simp only [hc, show word (0 : Fin 6) = [] from rfl,
    show word (1 : Fin 6) = [0] from rfl, show word (2 : Fin 6) = [1] from rfl,
    show word (3 : Fin 6) = [0, 0] from rfl, show word (4 : Fin 6) = [0, 1] from rfl,
    show word (5 : Fin 6) = [1, 1] from rfl,
    derivative, partialDeriv, List.length_cons, List.length_nil, pow_zero, pow_one,
    Nat.reduceAdd, neg_one_sq]
  rw [fderiv_ofReal _ _ _ (hd 1), fderiv_ofReal _ _ _ (hd 2)]
  rw [second_ofReal_partial _ (hw 3) x hx 0 0, second_ofReal_partial _ (hw 4) x hx 0 1,
    second_ofReal_partial _ (hw 5) x hx 1 1]
  push_cast
  ring


end Input1ComplexBridge056
