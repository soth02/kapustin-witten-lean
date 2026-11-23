import Wit414
/-! Job 414: per-row lemmas 2 and 3 of `Pstd V = 0` (rows Q(0,3) and Q(1,2)), one module per two rows
(L-3d72813e0dca). -/
noncomputable section
namespace KWConjB414
open KWTargetPerturbation KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWAlignedAugmentedSource
  KWA1Operator KWA4NahmTau KWA4NahmPhysicalConnection

/-- Row 2 (Q(0,3)) of the unscaled physical operator vanishes at the R-W2 witness, `y ≠ 0`. -/
theorem row2 (p : Point) (hy : p 3 ≠ 0) : KWL0321.Pstd V p 2 = 0 := by
  ext kk
  simp only [KWL0321.Pstd, physicalLinear]
  simp only [der_V1, der_V2]
  simp only [V1, V2, standardReference]
  fin_cases kk <;> simp [linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, standardTriad, Matrix.vecHead, Matrix.vecTail] <;>
    (try field_simp) <;> ring

/-- Row 3 (Q(1,2)) of the unscaled physical operator vanishes at the R-W2 witness, `y ≠ 0`. -/
theorem row3 (p : Point) (hy : p 3 ≠ 0) : KWL0321.Pstd V p 3 = 0 := by
  ext kk
  simp only [KWL0321.Pstd, physicalLinear]
  simp only [der_V1, der_V2]
  simp only [V1, V2, standardReference]
  fin_cases kk <;> simp [linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, standardTriad, Matrix.vecHead, Matrix.vecTail] <;>
    (try field_simp) <;> ring

end KWConjB414
