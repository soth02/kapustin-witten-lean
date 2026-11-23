import Wit414
/-! Job 414: per-row lemmas 6 and 7 of `Pstd V = 0` (rows G (codivergence) and gauge S), one module per two rows
(L-3d72813e0dca). -/
noncomputable section
namespace KWConjB414
open KWTargetPerturbation KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWAlignedAugmentedSource
  KWA1Operator KWA4NahmTau KWA4NahmPhysicalConnection

/-- Row 6 (G (codivergence)) of the unscaled physical operator vanishes at the R-W2 witness, `y ≠ 0`. -/
theorem row6 (p : Point) (hy : p 3 ≠ 0) : KWL0321.Pstd V p 6 = 0 := by
  ext kk
  simp only [KWL0321.Pstd, physicalLinear]
  simp only [der_V1, der_V2]
  simp only [V1, V2, standardReference]
  fin_cases kk <;> simp [linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, standardTriad, Matrix.vecHead, Matrix.vecTail] <;>
    (try field_simp) <;> ring

/-- Row 7 (gauge S) of the unscaled physical operator vanishes at the R-W2 witness, `y ≠ 0`. -/
theorem row7 (p : Point) (hy : p 3 ≠ 0) : KWL0321.Pstd V p 7 = 0 := by
  ext kk
  simp only [KWL0321.Pstd, physicalLinear]
  simp only [der_V1, der_V2]
  simp only [V1, V2, standardReference]
  fin_cases kk <;> simp [linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, standardTriad, Matrix.vecHead, Matrix.vecTail] <;>
    (try field_simp) <;> ring

end KWConjB414
