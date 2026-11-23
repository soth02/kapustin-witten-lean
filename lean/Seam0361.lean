import ReviewSplit355R

/-!
# Job energy-stepc3-ak083n-lean-361 (ENERGY-STEPC3-AK083N-Lean): card (a), the R-SEAM0 difference identity

With zero jets every 060 row is a sum of `bracket (background) (value)` terms (OperatorConjugation.lean:33-50),
so `orderedRows A P a b 0 0` is additive in the background pair `(A, P)`.  With the reviewer split
`orderedRows_split` and `seam_same_jets` (355, R-JET), the common principal array cancels and
`Hpt d v z - knotHOutN p v z = pack (normalize (orderedRows dA dPhi (v.1 z) (v.2 z) 0 0))`,
`dA = (staticSliceBackground d).1 z - knotA p z`, `dPhi = (staticSliceBackground d).2 z - knotPhi p z`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3AK083N361

open KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWKnotModel110
open KWPrincipalSymbol KWOperatorConjugation KWA3OutputL2 KWAlignedAugmentedSource KWEnergyStepC3S10N349
open KWEnergyStepC3S10RJet355

theorem bracket_sub_left (a a' b : Vec) : bracket (a - a') b = bracket a b - bracket a' b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem bracket_sub_right (a b b' : Vec) : bracket a (b - b') = bracket a b - bracket a b' := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem hodge_sub (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun k l => B k l - B' k l) i j = hodge B i j - hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel

theorem linearC_bg_sub (A P A' P' a b : Fields) (i j : Fin 4) :
    linearC A P a b 0 i j - linearC A' P' a b 0 i j = linearC (A - A') (P - P') a b 0 i j := by
  simp only [linearC, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]
  abel

theorem linearB_bg_sub (A P A' P' a b : Fields) (i j : Fin 4) :
    linearB A P a b 0 i j - linearB A' P' a b 0 i j = linearB (A - A') (P - P') a b 0 i j := by
  simp only [linearB, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]
  abel

theorem linearQ_bg_sub (A P A' P' a b : Fields) (i j : Fin 4) :
    linearQ A P a b 0 0 i j - linearQ A' P' a b 0 0 i j = linearQ (A - A') (P - P') a b 0 0 i j := by
  have hB : linearB (A - A') (P - P') a b 0
      = fun k l => linearB A P a b 0 k l - linearB A' P' a b 0 k l := by
    funext k l; exact (linearB_bg_sub A P A' P' a b k l).symm
  rw [linearQ, linearQ, linearQ, hB, hodge_sub, ← linearC_bg_sub A P A' P' a b i j]
  abel

theorem linearG_bg_sub (A P A' P' a b : Fields) :
    linearG A P a b 0 - linearG A' P' a b 0 = linearG (A - A') (P - P') a b 0 := by
  simp only [linearG, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]
  abel

theorem gaugeS_bg_sub (A P A' P' a b : Fields) :
    gaugeS A P a b 0 - gaugeS A' P' a b 0 = gaugeS (A - A') (P - P') a b 0 := by
  simp only [gaugeS, cov, Pi.sub_apply, Pi.zero_apply, bracket_sub_left, bracket_sub_right]
  abel

/-- **Background additivity of the jet-free rows** (every row, every value pair). -/
theorem orderedRows_bg_sub (A P A' P' a b : Fields) :
    orderedRows A P a b 0 0 - orderedRows A' P' a b 0 0 = orderedRows (A - A') (P - P') a b 0 0 := by
  funext ρ
  fin_cases ρ
  · exact linearQ_bg_sub A P A' P' a b 0 1
  · exact linearQ_bg_sub A P A' P' a b 0 2
  · exact linearQ_bg_sub A P A' P' a b 0 3
  · exact linearQ_bg_sub A P A' P' a b 1 2
  · exact linearQ_bg_sub A P A' P' a b 1 3
  · exact linearQ_bg_sub A P A' P' a b 2 3
  · exact linearG_bg_sub A P A' P' a b
  · exact gaugeS_bg_sub A P A' P' a b

/-- Background difference `dA z` (connection part). -/
def dA (d : KWTargetApproximation.Data) (p : ℝ) (z : SpatialPoint) : Fields :=
  (staticSliceBackground d).1 z - knotA p z

/-- Background difference `dPhi z` (Higgs part). -/
def dPhi (d : KWTargetApproximation.Data) (p : ℝ) (z : SpatialPoint) : Fields :=
  (staticSliceBackground d).2 z - knotPhi p z

/-- The R-SEAM0 right-hand side: the background difference acting on the values of `v` at `z`, jets zero. -/
def seamDiff (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) : OutputValue :=
  pack (KWA3StaticTimeSplit.normalize (orderedRows (dA d p z) (dPhi d p z) (v.1 z) (v.2 z) 0 0))

/-- **Card (a), R-SEAM0** (every `d p v z`; no sign condition on `z 2` is needed). -/
theorem seam0 (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    KWE3HExt146.Hpt d v z - knotHOutN p v z = seamDiff d p v z := by
  have hp : ∀ x y : Fin 8 → Fin 3 → ℝ, pack x - pack y = pack (x - y) := fun x y => rfl
  rw [ReviewR.seam_principal_common, hp, ← normalize_sub, add_sub_add_right_eq_sub, orderedRows_bg_sub]
  rfl

/-- Consumer form: `p = center d j`, `0 < z 2` (card wording). -/
theorem seam0_center (d : KWTargetApproximation.Data) (j : Fin 2) (v : SliceCorrection) (z : SpatialPoint)
    (_hz : 0 < z 2) :
    KWE3HExt146.Hpt d v z - knotHOutN (KWTargetApproximation.center d j) v z
      = seamDiff d (KWTargetApproximation.center d j) v z :=
  seam0 d _ v z

/-- Function form. -/
theorem seam0_fun (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) :
    KWE3HExt146.Hpt d v - knotHOutN p v = seamDiff d p v := by
  funext z; exact seam0 d p v z

/-- L-b02ddc1dfd72 independence lemma: `seamDiff` reads `v` only through its values at `z` (no jets). -/
theorem seamDiff_values_only (d : KWTargetApproximation.Data) (p : ℝ) (v v' : SliceCorrection) (z : SpatialPoint)
    (h1 : v.1 z = v'.1 z) (h2 : v.2 z = v'.2 z) : seamDiff d p v z = seamDiff d p v' z := by
  simp only [seamDiff, h1, h2]

end KWEnergyStepC3AK083N361
