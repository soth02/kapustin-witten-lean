import KerRealNestedOperatorCompletion880
import FirstOrderSquare858
set_option autoImplicit false
noncomputable section
open KWStaticKWAlgebra
open KerRealTypeIZeroth858
namespace KerRealCovariantSquareCompletion882

/-- Clifford contraction, before any background or field realization. -/
theorem second_order_contraction (w : Fin 3 → Fin 3 → RV)
    (hw : ∀ i j, w i j = w j i) (r : Fin 8) :
    (∑ j : Fin 3, ∑ l : Fin 3, principal j (principal l (w j l))) r =
      -(∑ j : Fin 3, w j j r) := by
  have h10 := hw 1 0
  have h20 := hw 2 0
  have h21 := hw 2 1
  funext k
  fin_cases r <;>
    simp [Fin.sum_univ_succ, principal_zero, principal_one, principal_two,
      h10, h20, h21] <;> abel

theorem first_order_contraction (h p q : ℝ) (g : Vec) (w : Fin 3 → RV)
    (r : Fin 8) (hr : r = 0 ∨ r = 7) :
    (∑ j : Fin 3, principal j (pot (staticA g) (staticPhi h p q g) (w j))) r +
      pot (staticA g) (staticPhi h p q g)
        (∑ j : Fin 3, principal j (w j)) r =
      ∑ j : Fin 3, (-2 : ℝ) • bracket (staticA g j.succ) (w j r) := by
  have hpadd (u v : RV) : pot (staticA g) (staticPhi h p q g) (u+v) =
      pot (staticA g) (staticPhi h p q g) u +
        pot (staticA g) (staticPhi h p q g) v :=
    KerRealNestedOperatorCompletion880.pot_add _ _ _ _
  calc
    _ = ∑ j : Fin 3, (principal j (pot (staticA g) (staticPhi h p q g) (w j)) r +
        pot (staticA g) (staticPhi h p q g) (principal j (w j)) r) := by
      simp [Fin.sum_univ_succ, hpadd]
      abel
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hr with rfl | rfl
      · exact firstOrder_a0 h p q g (w j) j
      · exact firstOrder_b3 h p q g (w j) j

theorem zeroth_on_shell (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) (v : RV)
    (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (h01 : J 1 0 = J 0 1) (h02 : J 2 0 = J 0 2) (h12 : J 2 1 = J 1 2)
    (hS : scalarJet h p q J = 0) (r : Fin 8) (hr : r = 0 ∨ r = 7) :
    zeroth h p q g J pxr pxi pwr pwi v r + covCorrection g J v r +
      phiSquare h p q g v r = 0 := by
  rcases hr with rfl | rfl
  · simpa only [hS, zero_smul, neg_zero] using
      zeroth_a0 h p q g J pxr pxi pwr pwi v hcr1 hcr2 h01 h02 h12
  · simpa only [hS, zero_smul] using
      zeroth_b3 h p q g J pxr pxi pwr pwi v hcr1 hcr2 h01 h02 h12

theorem finite_square (h p q : ℝ) (g : Vec) (J : Fin 3 → Fin 3 → ℝ)
    (pxr pxi pwr pwi : ℝ) (v : RV) (dv : Fin 3 → RV)
    (ddv : Fin 3 → Fin 3 → RV) (hdd : ∀ j l, ddv j l = ddv l j)
    (hcr1 : pwr = -pxi) (hcr2 : pwi = pxr)
    (h01 : J 1 0 = J 0 1) (h02 : J 2 0 = J 0 2) (h12 : J 2 1 = J 1 2)
    (hS : scalarJet h p q J = 0) (r : Fin 8) (hr : r = 0 ∨ r = 7) :
    ((∑ j : Fin 3, ∑ l : Fin 3, principal j (principal l (ddv j l))) +
      (∑ j : Fin 3, principal j
        (pot (staticDA J j.succ) (staticDPhi h p q g J pxr pxi pwr pwi j.succ) v +
          pot (staticA g) (staticPhi h p q g) (dv j))) +
      pot (staticA g) (staticPhi h p q g) (∑ l : Fin 3, principal l (dv l)) +
      pot (staticA g) (staticPhi h p q g)
        (pot (staticA g) (staticPhi h p q g) v)) r =
      -(∑ j : Fin 3, (ddv j j r +
        bracket (staticDA J j.succ j.succ) (v r) +
        (2 : ℝ) • bracket (staticA g j.succ) (dv j r) +
        bracket (staticA g j.succ) (bracket (staticA g j.succ) (v r)))) -
      phiSquare h p q g v r := by
  have H2 := second_order_contraction ddv hdd r
  have H1 := first_order_contraction h p q g dv r hr
  have H0 := zeroth_on_shell h p q g J pxr pxi pwr pwi v
    hcr1 hcr2 h01 h02 h12 hS r hr
  have hpa (j : Fin 3) (u w : RV) : principal j (u+w) = principal j u + principal j w :=
    KerRealNestedOperatorCompletion880.principal_add j u w
  funext k
  have H2' := congrFun H2 k
  have H1' := congrFun H1 k
  have H0' := congrFun H0 k
  simp [zeroth, covCorrection, phiSquare, hpa,
    Fin.sum_univ_succ] at H2' H1' H0' ⊢
  linarith only [H2', H1', H0']

end KerRealCovariantSquareCompletion882
