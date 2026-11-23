/-
Packet 074 -- frozen row interface for the missing physical `D` coefficient map.

`DRow074 h s x j` is the `j`-th flat coordinate of the exact `DMap073` clause.
`RHS074` is the SAME vector after the two accepted structural rewrites
(`KWSingular035B.M_affine` at `n = (s,0,h)` and `KWFull042.R042_expand`), so every
Lie action is one of the three literal generators `ad(e0), ad(e1), ad(e2)` and every
form action is a literal Clifford table.  `rowLift074` / `rowLie074` are the generic
lambda-free slot expansions: no `formIdx` is ever simp-unfolded and no matrix numeral
is matched by hand.  Row 4 is the audited representative.
-/
import PhysicalD073
import SingularFiber

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWRows074

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ### 1. Slot application of the vector operations -/

theorem addA074 (y z : ValueVec) (t : Slot) : (y + z) t = y t + z t := rfl

theorem smulA074 (c : ℝ) (y : ValueVec) (t : Slot) : (c • y) t = c * y t := rfl

theorem negA074 (y : ValueVec) (t : Slot) : (-y) t = -(y t) := rfl

/-! ### 2. The two generic lambda-free row expansions -/

/-- Eight-term expansion of a form action on a lifted flat vector, at an arbitrary slot. -/
theorem rowLift074 (M : Fin 8 → Fin 8 → ℝ) (x : Fin 24 → ℝ) (t : Slot) :
    formAct M (lift073 x) t
      = M (formIdx (t.1, t.2.1)) (formIdx (0, 0)) * x (slotIdx070 (0, 0, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 1)) * x (slotIdx070 (0, 1, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 2)) * x (slotIdx070 (0, 2, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 3)) * x (slotIdx070 (0, 3, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 0)) * x (slotIdx070 (1, 0, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 1)) * x (slotIdx070 (1, 1, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 2)) * x (slotIdx070 (1, 2, t.2.2))
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 3)) * x (slotIdx070 (1, 3, t.2.2)) := by
  simp only [formAct_apply, lift073_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_four]
  ring

/-- Eight-term expansion of a form action on a Lie action of a lifted flat vector,
at an arbitrary slot.  The bracket stays symbolic, so no lambda over `slotIdx070`
survives once the slot is literal. -/
theorem rowLie074 (M : Fin 8 → Fin 8 → ℝ) (φ : Fin 3 → ℝ) (x : Fin 24 → ℝ) (t : Slot) :
    formAct M (lieAct φ (lift073 x)) t
      = M (formIdx (t.1, t.2.1)) (formIdx (0, 0))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (0, 0, k))) t.2.2
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 1))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (0, 1, k))) t.2.2
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 2))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (0, 2, k))) t.2.2
      + M (formIdx (t.1, t.2.1)) (formIdx (0, 3))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (0, 3, k))) t.2.2
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 0))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (1, 0, k))) t.2.2
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 1))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (1, 1, k))) t.2.2
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 2))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (1, 2, k))) t.2.2
      + M (formIdx (t.1, t.2.1)) (formIdx (1, 3))
        * KWStaticKWAlgebra.bracket φ (fun k => x (slotIdx070 (1, 3, k))) t.2.2 := by
  simp only [formAct_apply, lieAct_apply, lift073_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_four]
  ring

/-! ### 3. The exact row predicate and its structural restatement -/

/-- The structurally expanded right-hand side of the `DMap073` clause at `n = (s,0,h)`. -/
noncomputable def RHS074 (h s : ℝ) (x : Fin 24 → ℝ) : ValueVec :=
  s⁻¹ • formAct (K 1) (lift073 (J065 x))
    + h⁻¹ • (formAct (N 0) (lieAct ![1, 0, 0] (lift073 x))
        + s • (formAct (N 1) (lieAct ![0, 1, 0] (lift073 x))
            + formAct (N 2) (lieAct ![0, 0, 1] (lift073 x))))
    + (-(s • formAct (K 1) (lieAct ![1, 0, 0] (lift073 x)))
        + h • formAct (N 0) (lieAct ![1, 0, 0] (lift073 x)))

/-- The `j`-th flat coordinate of the EXACT `DMap073` clause.  No structural rewrite
and no hypothesis is built into this statement. -/
def DRow074 (h s : ℝ) (x : Fin 24 → ℝ) (j : Fin 24) : Prop :=
  D055 h s x j
    = (s⁻¹ • formAct (K 1) (lift073 (J065 x))
        + h⁻¹ • KWSingular035.M (n073 h s) (lift073 x)
        + KWFull042.R042 (n073 h s) (lift073 x)) (slot070 j)

/-- The accepted 035/042 structure theorems, specialized to the meridian point `(s,0,h)`. -/
theorem rhs_split074 (h s : ℝ) (x : Fin 24 → ℝ) :
    s⁻¹ • formAct (K 1) (lift073 (J065 x))
        + h⁻¹ • KWSingular035.M (n073 h s) (lift073 x)
        + KWFull042.R042 (n073 h s) (lift073 x)
      = RHS074 h s x := by
  rw [KWSingular035B.M_affine, KWFull042.R042_expand]
  simp only [RHS074, n073_zero, n073_one, n073_two, KWSingular035.Mc, KWSingular035.M0,
    KWSingular035.M1, KWFull042.L042, zero_smul]
  module

/-- Every row may be proved against the structurally expanded right-hand side. -/
theorem row_of_split074 (h s : ℝ) (x : Fin 24 → ℝ) (j : Fin 24)
    (H : D055 h s x j = RHS074 h s x (slot070 j)) : DRow074 h s x j := by
  show D055 h s x j = _
  rw [rhs_split074]
  exact H

/-! ### 4. The audited representative row -/

theorem dRow04074 (h s : ℝ) (hh : h ≠ 0) (hs : s ≠ 0) (x : Fin 24 → ℝ) :
    DRow074 h s x 4 := by
  refine row_of_split074 h s x 4 ?_
  simp only [RHS074, addA074, smulA074, negA074, rowLift074, rowLie074]
  show ((-1 : ℝ) / (s)) * x 1 + (s / (h)) * x 9 + (((1 : ℝ) + h ^ 2) / (h)) * x 17 + (s) * x 23
    = s⁻¹ * (0 * x 22 + 0 * 0 + 0 * 0 + 0 * (-x 13) + 0 * x 10 + 0 * 0 + 0 * 0 + 1 * (-x 1)) + h⁻¹ * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + (-1) * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23) + s * ((0 * (0 * x 0 - 0 * x 2) + 0 * (0 * x 3 - 0 * x 5) + 0 * (0 * x 6 - 0 * x 8) + 0 * (0 * x 9 - 0 * x 11) + 1 * (0 * x 12 - 0 * x 14) + 0 * (0 * x 15 - 0 * x 17) + 0 * (0 * x 18 - 0 * x 20) + 0 * (0 * x 21 - 0 * x 23)) + (0 * (1 * x 0 - 0 * x 2) + 0 * (1 * x 3 - 0 * x 5) + 0 * (1 * x 6 - 0 * x 8) + 1 * (1 * x 9 - 0 * x 11) + 0 * (1 * x 12 - 0 * x 14) + 0 * (1 * x 15 - 0 * x 17) + 0 * (1 * x 18 - 0 * x 20) + 0 * (1 * x 21 - 0 * x 23)))) + (-(s * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + 0 * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 1 * (0 * x 21 - 1 * x 23))) + h * (0 * (0 * x 0 - 1 * x 2) + 0 * (0 * x 3 - 1 * x 5) + 0 * (0 * x 6 - 1 * x 8) + 0 * (0 * x 9 - 1 * x 11) + 0 * (0 * x 12 - 1 * x 14) + (-1) * (0 * x 15 - 1 * x 17) + 0 * (0 * x 18 - 1 * x 20) + 0 * (0 * x 21 - 1 * x 23)))
  field_simp
  ring

end KWRows074
