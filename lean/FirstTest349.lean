import BindN349

/-!
# Job 349 first test: S-A twin (`rowsWith = orderedRows`), K-1 witness for the old binding, row anchor

* S-A (review 331 successor 1): the 110 parametric rows are the 060 `orderedRows` at the model background with the
  015 field values `aAt`/`bAt` and jets `∂_i a_l = partialA v z l i`.  One lemma per row (L-373d6e3a0f55).
* K-1 (review 324, the old 309 binding): for each spatial axis, the principal rows of `pack` and `pack ∘ normalize`
  differ, so `Hpt - knotHOut` is nonzero at principal order.
* Row anchor (078 RULES-ADDED L-5178dbce4072): `knotHOutN` unfolds to the literal form of `hpt_unfold_349`
  (`pack ∘ normalize ∘ orderedRows`), with every row's principal term in the same slot.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10N349.FirstTest

open KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWKnotModel110
open KWPrincipalSymbol KWOperatorConjugation KWA3OutputL2 KWAlignedAugmentedSource KWEnergyStepC3S10N349

/-- 015 jets in the 060 `Jets` layout: `da i l = ∂_i a_l`. -/
def jetsA (v : SliceCorrection) (z : SpatialPoint) : Jets := fun i l => partialA v z l i
/-- `db i l = ∂_i b_l`. -/
def jetsB (v : SliceCorrection) (z : SpatialPoint) : Jets := fun i l => partialB v z l i

section SA
variable (A P : Background) (v : SliceCorrection) (z : SpatialPoint)

theorem sa_row0 : rowsWith A P v z 0 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 0 := by
  funext k; simp [rowsWith, orderedRows, linearQ, linearC, linearB, hodge, cov, rowCW, rowBW, covAW, covBW, jetsA, jetsB]
theorem sa_row1 : rowsWith A P v z 1 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 1 := by
  funext k; simp [rowsWith, orderedRows, linearQ, linearC, linearB, hodge, cov, rowCW, rowBW, covAW, covBW, jetsA, jetsB]
  ring
theorem sa_row2 : rowsWith A P v z 2 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 2 := by
  funext k; simp [rowsWith, orderedRows, linearQ, linearC, linearB, hodge, cov, rowCW, rowBW, covAW, covBW, jetsA, jetsB]
theorem sa_row3 : rowsWith A P v z 3 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 3 := by
  funext k; simp [rowsWith, orderedRows, linearQ, linearC, linearB, hodge, cov, rowCW, rowBW, covAW, covBW, jetsA, jetsB]
theorem sa_row4 : rowsWith A P v z 4 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 4 := by
  funext k; simp [rowsWith, orderedRows, linearQ, linearC, linearB, hodge, cov, rowCW, rowBW, covAW, covBW, jetsA, jetsB]
  ring
theorem sa_row5 : rowsWith A P v z 5 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 5 := by
  funext k; simp [rowsWith, orderedRows, linearQ, linearC, linearB, hodge, cov, rowCW, rowBW, covAW, covBW, jetsA, jetsB]
theorem sa_row6 : rowsWith A P v z 6 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 6 := by
  funext k; simp [rowsWith, orderedRows, linearG, rowGW, cov, covBW, jetsB, Fin.sum_univ_four]
theorem sa_row7 : rowsWith A P v z 7 = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) 7 := by
  funext k; simp [rowsWith, orderedRows, gaugeS, rowSW, cov, covAW, jetsA, Fin.sum_univ_four]

end SA

/-- **S-A twin** (review 331 successor 1): the 110 rows are the 060 `orderedRows`. -/
theorem sa (A P : Background) (v : SliceCorrection) (z : SpatialPoint) :
    rowsWith A P v z = orderedRows (A z) (P z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z) := by
  funext ρ
  fin_cases ρ
  · exact sa_row0 A P v z
  · exact sa_row1 A P v z
  · exact sa_row2 A P v z
  · exact sa_row3 A P v z
  · exact sa_row4 A P v z
  · exact sa_row5 A P v z
  · exact sa_row6 A P v z
  · exact sa_row7 A P v z

/-- Old 309 binding in `orderedRows` form: `pack` WITHOUT `normalize` (the K-1 side). -/
theorem knotHOut_orderedRows (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    KWEnergyStepC3S10Bind309.knotHOut p v z = pack (orderedRows (knotA p z) (knotPhi p z) (aAt v z) (bAt v z)
      (jetsA v z) (jetsB v z)) := by
  rw [knotHOut_eq_pack, knotRows, sa]

/-- **Row anchor** for the new binding: `knotHOutN` has the literal shape of `Hpt_unfold`
(`pack (normalize (orderedRows <background> <values> <jets>)))`, so row ρ of both sides is the normalized row ρ. -/
theorem knotHOutN_orderedRows (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    knotHOutN p v z = pack (KWA3StaticTimeSplit.normalize (orderedRows (knotA p z) (knotPhi p z) (aAt v z) (bAt v z)
      (jetsA v z) (jetsB v z))) := by
  rw [knotHOutN, knotRows, sa]

/-- One jet entry `∂_ax a_0 = e_0`. -/
noncomputable def jw (ax : Fin 4) : Jets := fun i j => if i = ax ∧ j = 0 then ![1, 0, 0] else 0

/-- **K-1 witness (old binding), axis x**: principal rows of `pack ∘ normalize` (Hpt side) and `pack` (309 side)
differ at output slot (0,0). -/
theorem k1_axis1 :
    pack (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 1) 0)) (0, 0) = 0 ∧
    pack (orderedRows 0 0 0 0 (jw 1) 0) (0, 0) = -1 := by
  constructor <;> rw [pack_component] <;>
    simp [KWA3StaticTimeSplit.normalize, orderedRows, gaugeS, linearQ, linearC, linearB, hodge, cov, jw, bracket]

/-- K-1 witness, axis w: slot (2,0). -/
theorem k1_axis2 :
    pack (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 2) 0)) (2, 0) = -1 ∧
    pack (orderedRows 0 0 0 0 (jw 2) 0) (2, 0) = 0 := by
  constructor <;> rw [pack_component] <;>
    simp [KWA3StaticTimeSplit.normalize, orderedRows, gaugeS, linearQ, linearC, linearB, hodge, cov, jw, bracket]

/-- K-1 witness, axis y: slot (3,0). -/
theorem k1_axis3 :
    pack (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 3) 0)) (3, 0) = -1 ∧
    pack (orderedRows 0 0 0 0 (jw 3) 0) (3, 0) = 0 := by
  constructor <;> rw [pack_component] <;>
    simp [KWA3StaticTimeSplit.normalize, orderedRows, gaugeS, linearQ, linearC, linearB, hodge, cov, jw, bracket]

/-- Literal unfolding of the actual operator (as 334 `Hpt_unfold`, re-proved here by `rfl`). With
`knotHOutN_orderedRows` this is the **row anchor**: both sides are `pack (normalize (orderedRows ...)))`, so row ρ of
`Hpt - knotHOutN` is `normalize` of the difference of two `orderedRows` arrays and each row's principal (jet) term sits
in the same slot on both sides. -/
theorem hpt_unfold_349 (d : KWTargetApproximation.Data) (v : SliceCorrection) (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z = pack (KWA3StaticTimeSplit.normalize
      (orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
        (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z))) := rfl

end KWEnergyStepC3S10N349.FirstTest
