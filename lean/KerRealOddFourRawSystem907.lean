import KerRealOddFourCurrentConsumer902

set_option autoImplicit false
noncomputable section
namespace KerRealOddFourRawSystem907
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open KerRealOddFourCurrent902

noncomputable def residuals (d : Data) (f : Field) (z : SpatialPoint) : Fin 4 → ℝ :=
  let A := co 3 0 f
  let B := co 3 1 f
  let C := co 3 2 f
  let D := co 3 3 f
  let g := fun j : Fin 3 => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z)
  ![spatialCoordDeriv A z 0 + spatialCoordDeriv B z 1 + spatialCoordDeriv C z 2 -
      g 0 * A z - g 1 * B z - g 2 * C z,
    spatialCoordDeriv A z 1 - spatialCoordDeriv B z 0 - spatialCoordDeriv D z 2 -
      g 1 * A z + g 0 * B z + g 2 * D z,
    spatialCoordDeriv B z 2 - spatialCoordDeriv C z 1 - spatialCoordDeriv D z 0 +
      g 2 * B z - g 1 * C z - g 0 * D z,
    spatialCoordDeriv A z 2 - spatialCoordDeriv C z 0 + spatialCoordDeriv D z 1 +
      g 2 * A z - g 0 * C z + g 1 * D z]

noncomputable def outputTable (r : Fin 4 → ℝ) (b : Fin 8) (k : Fin 3) : ℝ :=
  if b = 0 ∧ k = 1 then (Real.sqrt 2)⁻¹ * r 0 else
  if b = 0 ∧ k = 2 then -(Real.sqrt 2)⁻¹ * r 1 else
  if b = 5 ∧ k = 1 then -(Real.sqrt 2)⁻¹ * r 2 else
  if b = 5 ∧ k = 2 then (Real.sqrt 2)⁻¹ * r 3 else
  if b = 6 ∧ k = 1 then (Real.sqrt 2)⁻¹ * r 3 else
  if b = 6 ∧ k = 2 then (Real.sqrt 2)⁻¹ * r 2 else
  if b = 7 ∧ k = 1 then -(Real.sqrt 2)⁻¹ * r 1 else
  if b = 7 ∧ k = 2 then -(Real.sqrt 2)⁻¹ * r 0 else 0

theorem hpt_row51 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (5,1) = -(Real.sqrt 2)⁻¹ * residuals d f z 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals]
  <;> ring

theorem hpt_slot00 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (0,0) = outputTable (residuals d f z) 0 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot01 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (0,1) = outputTable (residuals d f z) 0 1 := by
  simpa [outputTable, residuals] using hpt_row1 d f z

theorem hpt_slot02 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (0,2) = outputTable (residuals d f z) 0 2 := by
  simpa [outputTable, residuals] using hpt_row2 d f z

theorem hpt_slot10 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (1,0) = outputTable (residuals d f z) 1 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot11 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (1,1) = outputTable (residuals d f z) 1 1 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot12 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (1,2) = outputTable (residuals d f z) 1 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot20 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (2,0) = outputTable (residuals d f z) 2 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot21 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (2,1) = outputTable (residuals d f z) 2 1 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot22 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (2,2) = outputTable (residuals d f z) 2 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot30 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (3,0) = outputTable (residuals d f z) 3 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot31 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (3,1) = outputTable (residuals d f z) 3 1 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot32 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (3,2) = outputTable (residuals d f z) 3 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot40 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (4,0) = outputTable (residuals d f z) 4 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot41 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (4,1) = outputTable (residuals d f z) 4 1 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot42 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (4,2) = outputTable (residuals d f z) 4 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot50 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (5,0) = outputTable (residuals d f z) 5 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot51 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (5,1) = outputTable (residuals d f z) 5 1 := by
  simpa [outputTable] using hpt_row51 d f z

theorem hpt_slot52 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (5,2) = outputTable (residuals d f z) 5 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot60 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (6,0) = outputTable (residuals d f z) 6 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot61 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (6,1) = outputTable (residuals d f z) 6 1 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot62 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (6,2) = outputTable (residuals d f z) 6 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot70 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (7,0) = outputTable (residuals d f z) 7 0 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot71 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (7,1) = outputTable (residuals d f z) 7 1 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot72 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z (7,2) = outputTable (residuals d f z) 7 2 := by
  rw [decode_proj3]
  simp [Hpt, KWA3OutputL2.pack, transverse, KWA3StaticTimeSplit.normalize,
    KWPrincipalSymbol.orderedRows, KWOperatorConjugation.linearQ,
    KWOperatorConjugation.linearC, KWOperatorConjugation.linearB,
    KWStaticKWAlgebra.hodge, KWOperatorConjugation.cov, KWStaticKWAlgebra.bracket,
    staticSliceBackground, restrictCorrection, staticBackground,
    KWStaticKWReconstruction.connection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi,
    sliceJets_0, sliceJets_1, sliceJets_2, sliceJets_3,
    spatialCoordDeriv, deriv_const_mul_field, deriv_neg,
    Matrix.vecHead, Matrix.vecTail, residuals, outputTable,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_all_rows (d : Data) (f : Field) (z : SpatialPoint) :
    ∀ b : Fin 8, ∀ k : Fin 3,
      Hpt d (decode (proj 3 f)) z (b,k) = outputTable (residuals d f z) b k := by
  intro b k
  fin_cases b <;> fin_cases k
  · exact hpt_slot00 d f z
  · exact hpt_slot01 d f z
  · exact hpt_slot02 d f z
  · exact hpt_slot10 d f z
  · exact hpt_slot11 d f z
  · exact hpt_slot12 d f z
  · exact hpt_slot20 d f z
  · exact hpt_slot21 d f z
  · exact hpt_slot22 d f z
  · exact hpt_slot30 d f z
  · exact hpt_slot31 d f z
  · exact hpt_slot32 d f z
  · exact hpt_slot40 d f z
  · exact hpt_slot41 d f z
  · exact hpt_slot42 d f z
  · exact hpt_slot50 d f z
  · exact hpt_slot51 d f z
  · exact hpt_slot52 d f z
  · exact hpt_slot60 d f z
  · exact hpt_slot61 d f z
  · exact hpt_slot62 d f z
  · exact hpt_slot70 d f z
  · exact hpt_slot71 d f z
  · exact hpt_slot72 d f z

theorem hpt_eq_zero_iff_residuals (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 3 f)) z = 0 ↔ ∀ j : Fin 4, residuals d f z j = 0 := by
  have hs : (Real.sqrt 2)⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))
  constructor
  · intro h
    have h01 := congrArg (fun v : KWA3OutputL2.OutputValue => v (0,1)) h
    have h02 := congrArg (fun v : KWA3OutputL2.OutputValue => v (0,2)) h
    have h51 := congrArg (fun v : KWA3OutputL2.OutputValue => v (5,1)) h
    have h52 := congrArg (fun v : KWA3OutputL2.OutputValue => v (5,2)) h
    change Hpt d (decode (proj 3 f)) z (0,1) = 0 at h01
    change Hpt d (decode (proj 3 f)) z (0,2) = 0 at h02
    change Hpt d (decode (proj 3 f)) z (5,1) = 0 at h51
    change Hpt d (decode (proj 3 f)) z (5,2) = 0 at h52
    rw [hpt_all_rows] at h01 h02 h51 h52
    simp [outputTable, Fin.ext_iff, Fin.coe_ofNat_eq_mod, mul_eq_zero, hs] at h01 h02 h51 h52
    intro j
    fin_cases j
    · exact h01
    · exact h02
    · exact h51
    · exact h52
  · intro h
    ext p
    rcases p with ⟨b,k⟩
    change Hpt d (decode (proj 3 f)) z (b,k) = 0
    rw [hpt_all_rows]
    simp [outputTable, h]

end KerRealOddFourRawSystem907
