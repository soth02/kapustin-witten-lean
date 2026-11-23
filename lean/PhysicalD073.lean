import Interface073

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWLaneA073

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- Row expansion of the actual form action at a literal slot. -/
theorem formAct_row (M : Fin 8 → Fin 8 → ℝ) (z : ValueVec) (f : Fin 2) (c : Fin 4) (k : Fin 3) :
    formAct M z (f, c, k)
      = M (formIdx (f, c)) (formIdx ((0:Fin 2),(0:Fin 4))) * z ((0:Fin 2),(0:Fin 4),k)
      + M (formIdx (f, c)) (formIdx ((0:Fin 2),(1:Fin 4))) * z ((0:Fin 2),(1:Fin 4),k)
      + M (formIdx (f, c)) (formIdx ((0:Fin 2),(2:Fin 4))) * z ((0:Fin 2),(2:Fin 4),k)
      + M (formIdx (f, c)) (formIdx ((0:Fin 2),(3:Fin 4))) * z ((0:Fin 2),(3:Fin 4),k)
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(0:Fin 4))) * z ((1:Fin 2),(0:Fin 4),k)
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(1:Fin 4))) * z ((1:Fin 2),(1:Fin 4),k)
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(2:Fin 4))) * z ((1:Fin 2),(2:Fin 4),k)
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(3:Fin 4))) * z ((1:Fin 2),(3:Fin 4),k) := by
  rw [formAct_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four]
  ring

/-- Row expansion of a form action applied to a Lie action of a lifted vector. -/
theorem formActLie_row (M : Fin 8 → Fin 8 → ℝ) (φ : Fin 3 → ℝ) (x : Fin 24 → ℝ)
    (f : Fin 2) (c : Fin 4) (k : Fin 3) :
    formAct M (lieAct φ (lift073 x)) (f, c, k)
      = M (formIdx (f, c)) (formIdx ((0:Fin 2),(0:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((0:Fin 2),(0:Fin 4),k'))) k
      + M (formIdx (f, c)) (formIdx ((0:Fin 2),(1:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((0:Fin 2),(1:Fin 4),k'))) k
      + M (formIdx (f, c)) (formIdx ((0:Fin 2),(2:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((0:Fin 2),(2:Fin 4),k'))) k
      + M (formIdx (f, c)) (formIdx ((0:Fin 2),(3:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((0:Fin 2),(3:Fin 4),k'))) k
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(0:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((1:Fin 2),(0:Fin 4),k'))) k
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(1:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((1:Fin 2),(1:Fin 4),k'))) k
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(2:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((1:Fin 2),(2:Fin 4),k'))) k
      + M (formIdx (f, c)) (formIdx ((1:Fin 2),(3:Fin 4))) * KWStaticKWAlgebra.bracket φ (fun k' => x (slotIdx070 ((1:Fin 2),(3:Fin 4),k'))) k := by
  rw [formAct_apply, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Fin.sum_univ_four, lieAct_apply, lift073_apply]
  ring

theorem addApply073 (y z : ValueVec) (t : Slot) : (y + z) t = y t + z t := rfl

theorem smulApply073 (c : ℝ) (y : ValueVec) (t : Slot) : (c • y) t = c * y t := rfl

/-- Slot application of the three-term physical right-hand side. -/
theorem rhs_apply (a b c : ValueVec) (p q : ℝ) (t : Slot) :
    (p • a + q • b + c) t = p * a t + q * b t + c t := rfl

theorem sum4_apply (f : Fin 4 → ValueVec) (t : Slot) :
    (∑ i : Fin 4, f i) t = ∑ i : Fin 4, f i t := by
  simp only [Fin.sum_univ_four]; rfl

theorem sum3_apply (f : Fin 3 → ValueVec) (t : Slot) :
    (∑ i : Fin 3, f i) t = ∑ i : Fin 3, f i t := by
  simp only [Fin.sum_univ_three]; rfl


end KWLaneA073
