import A3QuantitativeLocalC0

noncomputable section
namespace KWA3EndFieldSize
open KWTargetPerturbation KWTargetBoundary KWA3EuclideanCoordinates

/-- The literal target end norm is the same Euclidean norm on all24 slots. -/
theorem fieldSize_eq (v : Correction) (p : Point) :
    fieldSize v p = ‖euclideanState (correctionValue v p)‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (euclideanState (correctionValue v p)))]
  rw [PiLp.norm_sq_eq_of_L2]
  simp [fieldSize,FieldIndex,Fintype.sum_prod_type,euclideanState_apply,
    correctionValue,Real.norm_eq_abs,sq_abs,Finset.sum_add_distrib,add_comm]

end KWA3EndFieldSize
