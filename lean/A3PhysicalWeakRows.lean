import A3PhysicalWeakField
import A2ResidualDecomposition

noncomputable section
namespace KWA3PhysicalWeakRows
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWTargetApproximation
open KWStaticKWAlgebra KWStaticKWReconstruction KWOperatorConjugation
open KWAlignedAugmentedSource KWTargetSource KWA1LocalRows KWA1JetCoefficients
open KWA2QuadraticAlgebra KWA2AlignedQuadratic KWA3PhysicalWeakField KWA3CoreIBP
open KWA1Operator KWA2ResidualDecomposition KWQuadraticEnergy

/-- The physical field and its proved weak derivatives, in the same finite
index convention as the original Cartesian KW rows. -/
def weakLocalData (v : Correction) (dv : Point → Fin 4 → Slot → ℝ) (p : Point) : LocalData :=
  (correctionValue v p, (fun axis i k => dv p axis (0,i,k),fun axis i k => dv p axis (1,i,k)))

/-- Physical augmented weak rows, with actual approximation forcing and
affine gauge. This never differentiates the rough correction pointwise. -/
def physicalWeakRows (B v : Correction) (dv : Point → Fin 4 → Slot → ℝ) (p : Point) : Value :=
  rowsMap (correctionValue B p) (weakLocalData v dv p) +
    bilinear (correctionValue v p) (correctionValue v p) + augmentedSource B 0 p

/-- The literal nonlinear Cartesian component array. Background derivatives
are the existing derivatives; correction derivatives are the supplied weak
slots, whose validity is separately proved for the actual carrier. -/
def componentRows (B v : Correction) (dv : Point → Fin 4 → Slot → ℝ) (p : Point) : Value :=
  let z := weakLocalData v dv p
  let A := B.1 p + v.1 p
  let Phi := B.2 p + v.2 p
  let dA := derivatives B.1 p + z.2.1
  let dPhi := derivatives B.2 p + z.2.2
  ![kwRow A Phi dA dPhi 0 1,kwRow A Phi dA dPhi 0 2,
    kwRow A Phi dA dPhi 0 3,kwRow A Phi dA dPhi 1 2,
    kwRow A Phi dA dPhi 1 3,kwRow A Phi dA dPhi 2 3,
    codivergence A Phi dPhi,gaugeS (B.1 p) (B.2 p) (v.1 p) (v.2 p) z.2.1]

/-- All seven physical KW rows and the eighth affine gauge row match the
frozen nonlinear polynomial formulas. No weak equation is a premise. -/
theorem physicalWeakRows_components (B v : Correction)
    (dv : Point → Fin 4 → Slot → ℝ) (p : Point) :
    physicalWeakRows B v dv p = componentRows B v dv p := by
  let z := weakLocalData v dv p
  have hQ (i j : Fin 4) := kwRow_expansion (B.1 p) (B.2 p) (v.1 p) (v.2 p)
    (derivatives B.1 p) (derivatives B.2 p) z.2.1 z.2.2 1 i j
  have hG := codivergence_expansion (B.1 p) (B.2 p) (v.1 p) (v.2 p)
    (derivatives B.2 p) z.2.2 1
  simp only [one_smul,one_mul] at hQ hG
  unfold physicalWeakRows
  rw [← quadratic_eq_bilinear,augmented_zero]
  change rows (correctionValue B p) z + quadratic (correctionValue v p) +
    zeroGauge (source B) p = componentRows B v dv p
  funext r
  fin_cases r <;>
    simp only [rows,quadratic,zeroGauge,appendGauge,source,componentRows,correctionValue,
      weakLocalData,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.cons_val_fin_one]
  all_goals dsimp [z,weakLocalData,correctionValue] at hQ hG ⊢
  · rw [hQ]; abel
  · rw [hQ]; abel
  · rw [hQ]; abel
  · rw [hQ]; abel
  · rw [hQ]; abel
  · rw [hQ]; abel
  · rw [hG]; abel
  · simp

theorem physicalWeakRows_classical (B v : Correction) (p : Point)
    (hB1 : DifferentiableAt ℝ B.1 p) (hB2 : DifferentiableAt ℝ B.2 p)
    (hv1 : DifferentiableAt ℝ v.1 p) (hv2 : DifferentiableAt ℝ v.2 p) :
    physicalWeakRows B v (fun q i a => D (fun r => coefficient v r a) i q) p =
      augmentedSource B v p := by
  rw [physical_decomposition B v p hB1 hB2 hv1 hv2]
  have he : rowsMap (correctionValue B p)
      (weakLocalData v (fun q i a => D (fun r => coefficient v r a) i q) p) =
      physicalLinear B v p := by
    rfl
  unfold physicalWeakRows
  rw [he,←quadratic_eq_bilinear]
  change physicalLinear B v p + quadraticOutput v p + augmentedSource B 0 p = _
  abel

end KWA3PhysicalWeakRows
