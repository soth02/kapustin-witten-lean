import KerRealOddFourRawSystem907

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealOddSixRawRows205
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open scoped ContDiff ENNReal Topology

/-- The literal sector-4 (rotated odd-six) expansion: `sectorBasis 4 =
[b 1 0, b 2 0, rt (a 1 1) (a 2 2), rt (a 1 2) (-a 2 1), rt (b 0 1) (a 3 2),
rt (b 0 2) (-a 3 1)]` (796). -/
theorem proj4_expansion (f : Field) (z : SpatialPoint) :
    proj 4 f z = co 4 0 f z • b 1 0 + (co 4 1 f z • b 2 0 + (co 4 2 f z • rt (a 1 1) (a 2 2) +
      (co 4 3 f z • rt (a 1 2) (-a 2 1) + (co 4 4 f z • rt (b 0 1) (a 3 2) +
        co 4 5 f z • rt (b 0 2) (-a 3 1))))) := by
  simp only [proj, projValue, KerRealAllSectorsZero804.sectorBasis_4,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- `decode (proj 4 f)`: A-rows `(0, (0,sC,sF), (0,-sF,sC), (0,-sL,sK))`, Phi-rows
`((0,sK,sL), (B,0,0), (D,0,0), 0)`, with `(B,D,C,F,K,L) = co 4 0..5 f`, `s = (√2)⁻¹`. -/
theorem decode_proj4 (f : Field) :
    decode (proj 4 f) =
      ((fun z => ![0, ![0, (Real.sqrt 2)⁻¹*co 4 2 f z, (Real.sqrt 2)⁻¹*co 4 3 f z],
         ![0, -(Real.sqrt 2)⁻¹*co 4 3 f z, (Real.sqrt 2)⁻¹*co 4 2 f z],
         ![0, -(Real.sqrt 2)⁻¹*co 4 5 f z, (Real.sqrt 2)⁻¹*co 4 4 f z]]),
       (fun z => ![![0, (Real.sqrt 2)⁻¹*co 4 4 f z, (Real.sqrt 2)⁻¹*co 4 5 f z],
         ![co 4 0 f z, 0, 0], ![co 4 1 f z, 0, 0], 0])) := by
  apply Prod.ext
  · funext z i k
    change proj 4 f z (0,(i,k)) = _
    rw [proj4_expansion]
    fin_cases i <;> fin_cases k <;>
      simp [rt, a, b, KerRealAllSectorsZero804.e_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
        Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  · funext z i k
    change proj 4 f z (1,(i,k)) = _
    rw [proj4_expansion]
    fin_cases i <;> fin_cases k <;>
      simp [rt, a, b, KerRealAllSectorsZero804.e_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
        Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

theorem hpt_slot00 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (0,0) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot01 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (0,1) =
      (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 2 f) z 0 + KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 2 f z - spatialCoordDeriv (co 4 3 f) z 1 - KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 3 f z - spatialCoordDeriv (co 4 5 f) z 2 - KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 5 f z) + Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 1 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 0 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot02 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (0,2) =
      (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 2 f) z 1 + KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 2 f z + spatialCoordDeriv (co 4 3 f) z 0 + KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 3 f z + spatialCoordDeriv (co 4 4 f) z 2 + KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 4 f z) - Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 0 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 1 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot10 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (1,0) =
      -spatialCoordDeriv (co 4 1 f) z 2 + 2 * (Real.sqrt 2)⁻¹ * Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 5 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 4 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot11 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (1,1) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot12 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (1,2) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot20 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (2,0) =
      spatialCoordDeriv (co 4 0 f) z 2 - 2 * (Real.sqrt 2)⁻¹ * Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 4 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 5 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot21 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (2,1) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot22 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (2,2) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot30 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (3,0) =
      spatialCoordDeriv (co 4 1 f) z 0 - spatialCoordDeriv (co 4 0 f) z 1 + 2 * (Real.sqrt 2)⁻¹ * Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 2 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 3 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot31 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (3,1) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot32 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (3,2) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot40 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (4,0) =
      spatialCoordDeriv (co 4 0 f) z 0 + spatialCoordDeriv (co 4 1 f) z 1 - 2 * (Real.sqrt 2)⁻¹ * Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 3 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 2 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot41 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (4,1) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot42 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (4,2) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot50 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (5,0) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot51 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (5,1) =
      (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 3 f) z 2 - KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 3 f z - spatialCoordDeriv (co 4 4 f) z 0 + KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 4 f z - spatialCoordDeriv (co 4 5 f) z 1 + KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 5 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot52 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (5,2) =
      -((Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 2 f) z 2 - KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 2 f z - spatialCoordDeriv (co 4 4 f) z 1 + KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 4 f z + spatialCoordDeriv (co 4 5 f) z 0 - KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 5 f z)) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot60 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (6,0) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot61 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (6,1) =
      (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 2 f) z 2 - KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 2 f z - spatialCoordDeriv (co 4 4 f) z 1 + KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 4 f z + spatialCoordDeriv (co 4 5 f) z 0 - KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 5 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot62 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (6,2) =
      (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 3 f) z 2 - KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 3 f z - spatialCoordDeriv (co 4 4 f) z 0 + KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 4 f z - spatialCoordDeriv (co 4 5 f) z 1 + KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 5 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot70 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (7,0) =
      0 := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot71 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (7,1) =
      -((Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 2 f) z 1 + KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 2 f z + spatialCoordDeriv (co 4 3 f) z 0 + KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 3 f z + spatialCoordDeriv (co 4 4 f) z 2 + KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 4 f z) - Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 0 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 1 f z)) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot72 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 4 f)) z (7,2) =
      (Real.sqrt 2)⁻¹ * (spatialCoordDeriv (co 4 2 f) z 0 + KWStaticKWReconstruction.gradient (U d) 0 (insertTime 0 z)*co 4 2 f z - spatialCoordDeriv (co 4 3 f) z 1 - KWStaticKWReconstruction.gradient (U d) 1 (insertTime 0 z)*co 4 3 f z - spatialCoordDeriv (co 4 5 f) z 2 - KWStaticKWReconstruction.gradient (U d) 2 (insertTime 0 z)*co 4 5 f z) + Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 1 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 0 f z) := by
  rw [decode_proj4]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    KerRealOddFourCurrent902.sliceJets_0, KerRealOddFourCurrent902.sliceJets_1,
    KerRealOddFourCurrent902.sliceJets_2, KerRealOddFourCurrent902.sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem weight_inv (d : Data) (z : SpatialPoint) :
    (weight d z)⁻¹ = Real.exp (-U d (insertTime 0 z)) := by
  rw [weight, Real.exp_neg]

theorem hpt_eq_zero_iff_residuals_odd6205 (d : Data) (f : Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH) (z : SpatialPoint) (hz : z ∈ spatialH) :
    Hpt d (decode (proj 4 f)) z = 0 ↔
      (let B := co 4 0 f; let D := co 4 1 f; let C := co 4 2 f
       let F := co 4 3 f; let K := co 4 4 f; let L := co 4 5 f
       let g := fun i : Fin 3 => KWStaticKWReconstruction.gradient (U d) i (insertTime 0 z)
       let p := KWTargetApproximation.Pr d (insertTime 0 z)
       let q := KWTargetApproximation.Pi d (insertTime 0 z)
       let h := (weight d z)⁻¹
       let r := Real.sqrt 2
       (spatialCoordDeriv C z 0 + g 0*C z - spatialCoordDeriv F z 1 - g 1*F z -
          spatialCoordDeriv L z 2 - g 2*L z + r*h*(p*D z+q*B z) = 0) ∧
       (spatialCoordDeriv C z 1 + g 1*C z + spatialCoordDeriv F z 0 + g 0*F z +
          spatialCoordDeriv K z 2 + g 2*K z - r*h*(p*B z-q*D z) = 0) ∧
       (-spatialCoordDeriv D z 2 + r*h*(p*L z-q*K z) = 0) ∧
       (spatialCoordDeriv B z 2 - r*h*(p*K z+q*L z) = 0) ∧
       (spatialCoordDeriv D z 0 - spatialCoordDeriv B z 1 + r*h*(p*C z+q*F z) = 0) ∧
       (spatialCoordDeriv B z 0 + spatialCoordDeriv D z 1 - r*h*(p*F z-q*C z) = 0) ∧
       (spatialCoordDeriv F z 2 - g 2*F z - spatialCoordDeriv K z 0 + g 0*K z -
          spatialCoordDeriv L z 1 + g 1*L z = 0) ∧
       (spatialCoordDeriv C z 2 - g 2*C z - spatialCoordDeriv K z 1 + g 1*K z +
          spatialCoordDeriv L z 0 - g 0*L z = 0)) := by
  have hs : (Real.sqrt 2)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hsr : (Real.sqrt 2)⁻¹ * Real.sqrt 2 = 1 := inv_mul_cancel₀ (by positivity)
  have h2s : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (Real.sqrt 2) * hsr - (Real.sqrt 2)⁻¹ * h2
  dsimp only
  rw [weight_inv d z]
  constructor
  · intro H
    have hk : ∀ bb : Fin 8, ∀ kk : Fin 3, Hpt d (decode (proj 4 f)) z (bb,kk) = 0 := by
      intro bb kk
      have h1 := congrArg (fun v : KWA3OutputL2.OutputValue => v (bb,kk)) H
      change Hpt d (decode (proj 4 f)) z (bb,kk) = 0 at h1
      exact h1
    have r0 := hk 0 1
    have r1 := hk 0 2
    have r2 := hk 1 0
    have r3 := hk 2 0
    have r4 := hk 3 0
    have r5 := hk 4 0
    have r6 := hk 5 1
    have r7 := hk 5 2
    rw [hpt_slot01] at r0
    rw [hpt_slot02] at r1
    rw [hpt_slot10] at r2
    rw [hpt_slot20] at r3
    rw [hpt_slot30] at r4
    rw [hpt_slot40] at r5
    rw [hpt_slot51] at r6
    rw [hpt_slot52] at r7
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine (mul_eq_zero.mp ?_).resolve_left hs
      linear_combination r0 + (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 1 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 0 f z)) * hsr
    · refine (mul_eq_zero.mp ?_).resolve_left hs
      linear_combination r1 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 0 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 1 f z)) * hsr
    · linear_combination r2 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 5 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 4 f z)) * h2s
    · linear_combination r3 + (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 4 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 5 f z)) * h2s
    · linear_combination r4 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 2 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 3 f z)) * h2s
    · linear_combination r5 + (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 3 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 2 f z)) * h2s
    · refine (mul_eq_zero.mp ?_).resolve_left hs
      linear_combination r6
    · refine (mul_eq_zero.mp ?_).resolve_left hs
      linear_combination (-1 : ℝ) * r7
  · rintro ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    ext pt
    rcases pt with ⟨bb, kk⟩
    change Hpt d (decode (proj 4 f)) z (bb,kk) = 0
    fin_cases bb <;> fin_cases kk
    · exact hpt_slot00 d f z
    · exact (hpt_slot01 d f z).trans (by linear_combination (Real.sqrt 2)⁻¹ * e1 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 1 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 0 f z)) * hsr)
    · exact (hpt_slot02 d f z).trans (by linear_combination (Real.sqrt 2)⁻¹ * e2 + (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 0 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 1 f z)) * hsr)
    · exact (hpt_slot10 d f z).trans (by linear_combination e3 + (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 5 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 4 f z)) * h2s)
    · exact hpt_slot11 d f z
    · exact hpt_slot12 d f z
    · exact (hpt_slot20 d f z).trans (by linear_combination e4 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 4 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 5 f z)) * h2s)
    · exact hpt_slot21 d f z
    · exact hpt_slot22 d f z
    · exact (hpt_slot30 d f z).trans (by linear_combination e5 + (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 2 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 3 f z)) * h2s)
    · exact hpt_slot31 d f z
    · exact hpt_slot32 d f z
    · exact (hpt_slot40 d f z).trans (by linear_combination e6 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 3 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 2 f z)) * h2s)
    · exact hpt_slot41 d f z
    · exact hpt_slot42 d f z
    · exact hpt_slot50 d f z
    · exact (hpt_slot51 d f z).trans (by linear_combination (Real.sqrt 2)⁻¹ * e7)
    · exact (hpt_slot52 d f z).trans (by linear_combination (-(Real.sqrt 2)⁻¹) * e8)
    · exact hpt_slot60 d f z
    · exact (hpt_slot61 d f z).trans (by linear_combination (Real.sqrt 2)⁻¹ * e8)
    · exact (hpt_slot62 d f z).trans (by linear_combination (Real.sqrt 2)⁻¹ * e7)
    · exact hpt_slot70 d f z
    · exact (hpt_slot71 d f z).trans (by linear_combination (-(Real.sqrt 2)⁻¹) * e2 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 0 f z - KWTargetApproximation.Pi d (insertTime 0 z)*co 4 1 f z)) * hsr)
    · exact (hpt_slot72 d f z).trans (by linear_combination (Real.sqrt 2)⁻¹ * e1 - (Real.exp (-U d (insertTime 0 z)) * (KWTargetApproximation.Pr d (insertTime 0 z)*co 4 1 f z + KWTargetApproximation.Pi d (insertTime 0 z)*co 4 0 f z)) * hsr)

end KerRealOddSixRawRows205
