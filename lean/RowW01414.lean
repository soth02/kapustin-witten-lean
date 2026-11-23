import Wit414
/-! Job 414: per-row lemmas 0 and 1 of `Pstd V = 0` (rows Q(0,1) and Q(0,2)), one module per two rows
(L-3d72813e0dca). -/
noncomputable section
namespace KWConjB414
open KWTargetPerturbation KWStaticKWAlgebra KWOperatorConjugation KWStaticKWReconstruction KWAlignedAugmentedSource
  KWA1Operator KWA4NahmTau KWA4NahmPhysicalConnection

/-- Row 0 (Q(0,1)) of the unscaled physical operator vanishes at the R-W2 witness, `y ≠ 0`. -/
theorem row0 (p : Point) (hy : p 3 ≠ 0) : KWL0321.Pstd V p 0 = 0 := by
  ext kk
  simp only [KWL0321.Pstd, physicalLinear]
  simp only [der_V1, der_V2]
  simp only [V1, V2, standardReference]
  fin_cases kk <;> simp [linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, standardTriad] <;>
    (try field_simp) <;> ring

/-- Row 1 (Q(0,2)) of the unscaled physical operator vanishes at the R-W2 witness, `y ≠ 0`. -/
theorem row1 (p : Point) (hy : p 3 ≠ 0) : KWL0321.Pstd V p 1 = 0 := by
  ext kk
  simp only [KWL0321.Pstd, physicalLinear]
  simp only [der_V1, der_V2]
  simp only [V1, V2, standardReference]
  fin_cases kk <;> simp [linearQ, linearC, linearB, linearG, gaugeS, cov, hodge, bracket, standardTriad] <;>
    (try field_simp) <;> ring

end KWConjB414
