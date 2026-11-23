import KerRealOddFourRawSystem907

set_option autoImplicit false
noncomputable section
namespace KerRealEvenSixRawRows1174
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation
open KerRealOddFourCurrent902

/-- The literal sector-2 (even-six) expansion: `sectorBasis 2 =
[a 1 0, a 2 0, a 3 0, b 0 0, rt (b 1 1) (b 2 2), rt (b 1 2) (-b 2 1)]`. -/
theorem proj2_expansion (f : Field) (z : SpatialPoint) :
    proj 2 f z = co 2 0 f z • a 1 0 + (co 2 1 f z • a 2 0 + (co 2 2 f z • a 3 0 +
      (co 2 3 f z • b 0 0 + (co 2 4 f z • rt (b 1 1) (b 2 2) +
        co 2 5 f z • rt (b 1 2) (-b 2 1))))) := by
  simp only [proj, projValue, KerRealAllSectorsZero804.sectorBasis_2,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

theorem decode_proj2 (f : Field) :
    decode (proj 2 f) =
      ((fun z => ![0, ![co 2 0 f z, 0, 0], ![co 2 1 f z, 0, 0], ![co 2 2 f z, 0, 0]]),
       (fun z => ![![co 2 3 f z, 0, 0],
         ![0, (Real.sqrt 2)⁻¹*co 2 4 f z, (Real.sqrt 2)⁻¹*co 2 5 f z],
         ![0, -(Real.sqrt 2)⁻¹*co 2 5 f z, (Real.sqrt 2)⁻¹*co 2 4 f z], 0])) := by
  apply Prod.ext
  · funext z i k
    change proj 2 f z (0,(i,k)) = _
    rw [proj2_expansion]
    fin_cases i <;> fin_cases k <;>
      simp [rt, a, b, KerRealAllSectorsZero804.e_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
        Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring
  · funext z i k
    change proj 2 f z (1,(i,k)) = _
    rw [proj2_expansion]
    fin_cases i <;> fin_cases k <;>
      simp [rt, a, b, KerRealAllSectorsZero804.e_apply,
        PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, PiLp.zero_apply,
        Prod.ext_iff, Fin.ext_iff, Fin.coe_ofNat_eq_mod] <;> ring

/-- The twelve nonzero rows of the accepted EVEN6 table (EVEN6.md:61-74), in the order of
flattened rows `0, 4, 5, 7, 8, 10, 11, 13, 14, 15, 18, 21`, at the literal objects:
`A, B, Cc, D, f, k = co 2 0..5 f`, `h = exp (-U)`, `p = Pr`, `q = Pi`, `g j = ∂_j U` at
`insertTime 0 z`, derivative index `0, 1, 2 = x, w, y`.  The table's `h ∂(e^u f/√2)` is
spelled by its Leibniz expansion `(√2)⁻¹ (∂f + (∂u) f)`, and `√2` by `2 (√2)⁻¹`. -/
noncomputable def residualsEven6 (d : Data) (f : Field) (z : SpatialPoint) : Fin 12 → ℝ :=
  let A := co 2 0 f
  let B := co 2 1 f
  let Cc := co 2 2 f
  let D := co 2 3 f
  let F1 := co 2 4 f
  let K1 := co 2 5 f
  let s := (Real.sqrt 2)⁻¹
  let h := Real.exp (-U d (insertTime 0 z))
  let p := KWTargetApproximation.Pr d (insertTime 0 z)
  let q := KWTargetApproximation.Pi d (insertTime 0 z)
  let g := fun j : Fin 3 => KWStaticKWReconstruction.gradient (U d) j (insertTime 0 z)
  let r0 := spatialCoordDeriv A z 0 + spatialCoordDeriv B z 1 + spatialCoordDeriv Cc z 2 +
    2 * s * h * (p * K1 z - q * F1 z)
  let r4 := h * (p * Cc z + q * D z) + s * (spatialCoordDeriv K1 z 2 + g 2 * K1 z)
  let r5 := h * (-p * D z + q * Cc z) - s * (spatialCoordDeriv F1 z 2 + g 2 * F1 z)
  let r10 := h * (-p * A z + q * B z) - s * (spatialCoordDeriv F1 z 1 + g 1 * F1 z) -
    s * (spatialCoordDeriv K1 z 0 + g 0 * K1 z)
  let r11 := h * (-p * B z - q * A z) + s * (spatialCoordDeriv F1 z 0 + g 0 * F1 z) -
    s * (spatialCoordDeriv K1 z 1 + g 1 * K1 z)
  let r15 := -spatialCoordDeriv B z 2 + spatialCoordDeriv Cc z 1 - spatialCoordDeriv D z 0
  let r18 := spatialCoordDeriv A z 2 - spatialCoordDeriv Cc z 0 - spatialCoordDeriv D z 1
  let r21 := -spatialCoordDeriv A z 1 + spatialCoordDeriv B z 0 - spatialCoordDeriv D z 2 -
    2 * s * h * (p * F1 z + q * K1 z)
  ![r0, r4, r5, -r5, r4, r10, r11, r11, -r10, r15, r18, r21]

/-- Placement of the twelve residuals in the 8 × 3 output (flattened row `3 b + k`);
every other slot is `0`. -/
noncomputable def outputTableEven6 (r : Fin 12 → ℝ) (b : Fin 8) (k : Fin 3) : ℝ :=
  if b = 0 ∧ k = 0 then r 0 else
  if b = 1 ∧ k = 1 then r 1 else
  if b = 1 ∧ k = 2 then r 2 else
  if b = 2 ∧ k = 1 then r 3 else
  if b = 2 ∧ k = 2 then r 4 else
  if b = 3 ∧ k = 1 then r 5 else
  if b = 3 ∧ k = 2 then r 6 else
  if b = 4 ∧ k = 1 then r 7 else
  if b = 4 ∧ k = 2 then r 8 else
  if b = 5 ∧ k = 0 then r 9 else
  if b = 6 ∧ k = 0 then r 10 else
  if b = 7 ∧ k = 0 then r 11 else 0

theorem hpt_slot00 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (0,0) = outputTableEven6 (residualsEven6 d f z) 0 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot01 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (0,1) = outputTableEven6 (residualsEven6 d f z) 0 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot02 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (0,2) = outputTableEven6 (residualsEven6 d f z) 0 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot10 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (1,0) = outputTableEven6 (residualsEven6 d f z) 1 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot11 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (1,1) = outputTableEven6 (residualsEven6 d f z) 1 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot12 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (1,2) = outputTableEven6 (residualsEven6 d f z) 1 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot20 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (2,0) = outputTableEven6 (residualsEven6 d f z) 2 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot21 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (2,1) = outputTableEven6 (residualsEven6 d f z) 2 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot22 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (2,2) = outputTableEven6 (residualsEven6 d f z) 2 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot30 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (3,0) = outputTableEven6 (residualsEven6 d f z) 3 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot31 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (3,1) = outputTableEven6 (residualsEven6 d f z) 3 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot32 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (3,2) = outputTableEven6 (residualsEven6 d f z) 3 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot40 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (4,0) = outputTableEven6 (residualsEven6 d f z) 4 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot41 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (4,1) = outputTableEven6 (residualsEven6 d f z) 4 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot42 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (4,2) = outputTableEven6 (residualsEven6 d f z) 4 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot50 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (5,0) = outputTableEven6 (residualsEven6 d f z) 5 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot51 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (5,1) = outputTableEven6 (residualsEven6 d f z) 5 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot52 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (5,2) = outputTableEven6 (residualsEven6 d f z) 5 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot60 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (6,0) = outputTableEven6 (residualsEven6 d f z) 6 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot61 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (6,1) = outputTableEven6 (residualsEven6 d f z) 6 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot62 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (6,2) = outputTableEven6 (residualsEven6 d f z) 6 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot70 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (7,0) = outputTableEven6 (residualsEven6 d f z) 7 0 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot71 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (7,1) = outputTableEven6 (residualsEven6 d f z) 7 1 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_slot72 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (7,2) = outputTableEven6 (residualsEven6 d f z) 7 2 := by
  rw [decode_proj2]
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
    Matrix.vecHead, Matrix.vecTail, residualsEven6, outputTableEven6,
    KWOperatorConjugation.gaugeS, KWOperatorConjugation.linearG]
  <;> ring

theorem hpt_all_rows_even6 (d : Data) (f : Field) (z : SpatialPoint) :
    ∀ b : Fin 8, ∀ k : Fin 3,
      Hpt d (decode (proj 2 f)) z (b,k) = outputTableEven6 (residualsEven6 d f z) b k := by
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

/-- The twelve identically zero output slots of a purely sector-2 input. -/
theorem hpt_zero_rows_even6 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (0,1) = 0 ∧
    Hpt d (decode (proj 2 f)) z (0,2) = 0 ∧
    Hpt d (decode (proj 2 f)) z (1,0) = 0 ∧
    Hpt d (decode (proj 2 f)) z (2,0) = 0 ∧
    Hpt d (decode (proj 2 f)) z (3,0) = 0 ∧
    Hpt d (decode (proj 2 f)) z (4,0) = 0 ∧
    Hpt d (decode (proj 2 f)) z (5,1) = 0 ∧
    Hpt d (decode (proj 2 f)) z (5,2) = 0 ∧
    Hpt d (decode (proj 2 f)) z (6,1) = 0 ∧
    Hpt d (decode (proj 2 f)) z (6,2) = 0 ∧
    Hpt d (decode (proj 2 f)) z (7,1) = 0 ∧
    Hpt d (decode (proj 2 f)) z (7,2) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpt_slot01]; simp [outputTableEven6]
  · rw [hpt_slot02]; simp [outputTableEven6]
  · rw [hpt_slot10]; simp [outputTableEven6]
  · rw [hpt_slot20]; simp [outputTableEven6]
  · rw [hpt_slot30]; simp [outputTableEven6]
  · rw [hpt_slot40]; simp [outputTableEven6]
  · rw [hpt_slot51]; simp [outputTableEven6]
  · rw [hpt_slot52]; simp [outputTableEven6]
  · rw [hpt_slot61]; simp [outputTableEven6]
  · rw [hpt_slot62]; simp [outputTableEven6]
  · rw [hpt_slot71]; simp [outputTableEven6]
  · rw [hpt_slot72]; simp [outputTableEven6]

/-- The four signed copies: rows 7, 8, 13, 14 are minus row 5, row 4, row 11, minus row 10. -/
theorem hpt_signed_copies_even6 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z (2,1) = -Hpt d (decode (proj 2 f)) z (1,2) ∧ Hpt d (decode (proj 2 f)) z (2,2) = Hpt d (decode (proj 2 f)) z (1,1) ∧
    Hpt d (decode (proj 2 f)) z (4,1) = Hpt d (decode (proj 2 f)) z (3,2) ∧ Hpt d (decode (proj 2 f)) z (4,2) = -Hpt d (decode (proj 2 f)) z (3,1) := by
  rw [hpt_slot21, hpt_slot12, hpt_slot22, hpt_slot11, hpt_slot41, hpt_slot32,
    hpt_slot42, hpt_slot31]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [outputTableEven6, residualsEven6]

theorem hpt_eq_zero_iff_residualsEven6 (d : Data) (f : Field) (z : SpatialPoint) :
    Hpt d (decode (proj 2 f)) z = 0 ↔ ∀ r : Fin 12, residualsEven6 d f z r = 0 := by
  constructor
  · intro h
    have hslot : ∀ b : Fin 8, ∀ k : Fin 3, outputTableEven6 (residualsEven6 d f z) b k = 0 := by
      intro b k
      have h1 := congrArg (fun v : KWA3OutputL2.OutputValue => v (b,k)) h
      change Hpt d (decode (proj 2 f)) z (b,k) = 0 at h1
      rwa [hpt_all_rows_even6] at h1
    have e0 : residualsEven6 d f z 0 = 0 := by
      simpa [outputTableEven6] using hslot 0 0
    have e1 : residualsEven6 d f z 1 = 0 := by
      simpa [outputTableEven6] using hslot 1 1
    have e2 : residualsEven6 d f z 2 = 0 := by
      simpa [outputTableEven6] using hslot 1 2
    have e3 : residualsEven6 d f z 3 = 0 := by
      simpa [outputTableEven6] using hslot 2 1
    have e4 : residualsEven6 d f z 4 = 0 := by
      simpa [outputTableEven6] using hslot 2 2
    have e5 : residualsEven6 d f z 5 = 0 := by
      simpa [outputTableEven6] using hslot 3 1
    have e6 : residualsEven6 d f z 6 = 0 := by
      simpa [outputTableEven6] using hslot 3 2
    have e7 : residualsEven6 d f z 7 = 0 := by
      simpa [outputTableEven6] using hslot 4 1
    have e8 : residualsEven6 d f z 8 = 0 := by
      simpa [outputTableEven6] using hslot 4 2
    have e9 : residualsEven6 d f z 9 = 0 := by
      simpa [outputTableEven6] using hslot 5 0
    have e10 : residualsEven6 d f z 10 = 0 := by
      simpa [outputTableEven6] using hslot 6 0
    have e11 : residualsEven6 d f z 11 = 0 := by
      simpa [outputTableEven6] using hslot 7 0
    intro r
    fin_cases r
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
    · exact e5
    · exact e6
    · exact e7
    · exact e8
    · exact e9
    · exact e10
    · exact e11
  · intro h
    ext p
    rcases p with ⟨b,k⟩
    change Hpt d (decode (proj 2 f)) z (b,k) = 0
    rw [hpt_all_rows_even6]
    simp [outputTableEven6, h]

end KerRealEvenSixRawRows1174
