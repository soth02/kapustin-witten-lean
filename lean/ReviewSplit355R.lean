import Seam355

/-!
# Review 355 (reviewer addition): the jets enter `orderedRows` through a background-free additive term

`orderedRows A P a b da db = orderedRows A P a b 0 0 + orderedRows 0 0 0 0 da db`, proved at the `Vec` level
(no component expansion).  With `seam_same_jets` this ties the job-defined principal projection to the actual
`Hpt d v z - knotHOutN p v z`: both sides carry the identical principal array `orderedRows 0 0 0 0 J`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10RJet355.ReviewR

open KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWKnotModel110
open KWPrincipalSymbol KWOperatorConjugation KWA3OutputL2 KWAlignedAugmentedSource KWEnergyStepC3S10N349
open KWEnergyStepC3S10N349.FirstTest KWEnergyStepC3S10RJet355

theorem bracket_zero_left (b : Vec) : bracket 0 b = 0 := by
  funext k; fin_cases k <;> simp [bracket]

theorem bracket_zero_right (a : Vec) : bracket a 0 = 0 := by
  funext k; fin_cases k <;> simp [bracket]

theorem hodge_add (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun k l => B k l + B' k l) i j = hodge B i j + hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel

theorem linearC_split (A P a b : Fields) (da : Jets) (i j : Fin 4) :
    linearC A P a b da i j = linearC A P a b 0 i j + linearC 0 0 0 0 da i j := by
  simp only [linearC, cov, Pi.zero_apply, bracket_zero_left, bracket_zero_right]
  abel

theorem linearB_split (A P a b : Fields) (db : Jets) (i j : Fin 4) :
    linearB A P a b db i j = linearB A P a b 0 i j + linearB 0 0 0 0 db i j := by
  simp only [linearB, cov, Pi.zero_apply, bracket_zero_left, bracket_zero_right]
  abel

theorem linearQ_split (A P a b : Fields) (da db : Jets) (i j : Fin 4) :
    linearQ A P a b da db i j = linearQ A P a b 0 0 i j + linearQ 0 0 0 0 da db i j := by
  have hB : linearB A P a b db = fun k l => linearB A P a b 0 k l + linearB 0 0 0 0 db k l := by
    funext k l; exact linearB_split A P a b db k l
  rw [linearQ, linearQ, linearQ, hB, hodge_add, linearC_split A P a b da i j]
  abel

theorem linearG_split (A P a b : Fields) (db : Jets) :
    linearG A P a b db = linearG A P a b 0 + linearG 0 0 0 0 db := by
  simp only [linearG, cov, Pi.zero_apply, bracket_zero_left, bracket_zero_right]
  abel

theorem gaugeS_split (A P a b : Fields) (da : Jets) :
    gaugeS A P a b da = gaugeS A P a b 0 + gaugeS 0 0 0 0 da := by
  simp only [gaugeS, cov, Pi.zero_apply, bracket_zero_left, bracket_zero_right]
  abel

/-- **Additive jet split** of the 060 rows (every row, every background/value). -/
theorem orderedRows_split (A P a b : Fields) (da db : Jets) :
    orderedRows A P a b da db = orderedRows A P a b 0 0 + orderedRows 0 0 0 0 da db := by
  funext ρ
  fin_cases ρ
  · exact linearQ_split A P a b da db 0 1
  · exact linearQ_split A P a b da db 0 2
  · exact linearQ_split A P a b da db 0 3
  · exact linearQ_split A P a b da db 1 2
  · exact linearQ_split A P a b da db 1 3
  · exact linearQ_split A P a b da db 2 3
  · exact linearG_split A P a b db
  · exact gaugeS_split A P a b da

/-- **Actual-operator anchor** (every `d p v z`): `Hpt d v z - knotHOutN p v z` is a difference in which the
principal (jet) array `orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z)` enters both sides identically;
only the jet-free parts (background and values) differ. -/
theorem seam_principal_common (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z - knotHOutN p v z
      = pack (KWA3StaticTimeSplit.normalize
            (orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z) (v.1 z) (v.2 z) 0 0
              + orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z)))
        - pack (KWA3StaticTimeSplit.normalize
            (orderedRows (knotA p z) (knotPhi p z) (v.1 z) (v.2 z) 0 0
              + orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z))) := by
  rw [seam_same_jets, orderedRows_split ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z),
    orderedRows_split (knotA p z) (knotPhi p z)]

/-- The job-defined `principalHpt` is `normalize` of that common principal array. -/
theorem principalHpt_eq (v : SliceCorrection) (z : SpatialPoint) :
    principalHpt v z
      = KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z)) := rfl

end KWEnergyStepC3S10RJet355.ReviewR
