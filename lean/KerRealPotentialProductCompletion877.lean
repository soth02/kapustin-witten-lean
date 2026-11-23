import KerRealFirstOrderCompletion872
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWTargetApproximation KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KerRealFirstOrderDictionary870
open scoped ContDiff ENNReal
namespace KerRealPotentialLeibniz874

theorem coordinate_hasDerivAt (g : SpatialPoint → ℝ) (j : Fin 3) (z : SpatialPoint)
    (hg : DifferentiableAt ℝ g z) :
    HasDerivAt (fun s => g (Function.update z j s)) (spatialCoordDeriv g z j) (z j) := by
  apply DifferentiableAt.hasDerivAt
  have hu : DifferentiableAt ℝ (Function.update z j) (z j) :=
    (hasFDerivAt_update (𝕜 := ℝ) z (i := j) (z j)).differentiableAt
  have hg' : DifferentiableAt ℝ g (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hg
  exact hg'.comp (z j) hu


set_option maxHeartbeats 600000 in
theorem scalar_1_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 1 0) =
      (fun q => ((((((A q 0 1 * v q 1 2) - (A q 0 2 * v q 1 1)) - ((A q 1 1 * v q 0 2) - (A q 1 2 * v q 0 1))) - ((v q 4 1 * P q 1 2) - (v q 4 2 * P q 1 1))) - ((P q 0 1 * v q 5 2) - (P q 0 2 * v q 5 1))) + (((((A q 2 1 * v q 7 2) - (A q 2 2 * v q 7 1)) - ((A q 3 1 * v q 6 2) - (A q 3 2 * v q 6 1))) + ((v q 2 1 * P q 3 2) - (v q 2 2 * P q 3 1))) - ((v q 3 1 * P q 2 2) - (v q 3 2 * P q 2 1))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_1_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 1 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 1 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 1 0) z j = _
  rw [scalar_1_0]
  have hd := ((((((ha 0 1).mul (hv 1 2)).sub ((ha 0 2).mul (hv 1 1))).sub (((ha 1 1).mul (hv 0 2)).sub ((ha 1 2).mul (hv 0 1)))).sub (((hv 4 1).mul (hp 1 2)).sub ((hv 4 2).mul (hp 1 1)))).sub (((hp 0 1).mul (hv 5 2)).sub ((hp 0 2).mul (hv 5 1)))).add ((((((ha 2 1).mul (hv 7 2)).sub ((ha 2 2).mul (hv 7 1))).sub (((ha 3 1).mul (hv 6 2)).sub ((ha 3 2).mul (hv 6 1)))).add (((hv 2 1).mul (hp 3 2)).sub ((hv 2 2).mul (hp 3 1)))).sub (((hv 3 1).mul (hp 2 2)).sub ((hv 3 2).mul (hp 2 1))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 1 * v (Function.update z j s) 1 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 1 1)) - ((A (Function.update z j s) 1 1 * v (Function.update z j s) 0 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 0 1))) - ((v (Function.update z j s) 4 1 * P (Function.update z j s) 1 2) - (v (Function.update z j s) 4 2 * P (Function.update z j s) 1 1))) - ((P (Function.update z j s) 0 1 * v (Function.update z j s) 5 2) - (P (Function.update z j s) 0 2 * v (Function.update z j s) 5 1))) + (((((A (Function.update z j s) 2 1 * v (Function.update z j s) 7 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 7 1)) - ((A (Function.update z j s) 3 1 * v (Function.update z j s) 6 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 6 1))) + ((v (Function.update z j s) 2 1 * P (Function.update z j s) 3 2) - (v (Function.update z j s) 2 2 * P (Function.update z j s) 3 1))) - ((v (Function.update z j s) 3 1 * P (Function.update z j s) 2 2) - (v (Function.update z j s) 3 2 * P (Function.update z j s) 2 1))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_0_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 0 0) =
      (fun q => ((((((A q 0 1 * v q 0 2) - (A q 0 2 * v q 0 1)) + ((P q 0 1 * v q 4 2) - (P q 0 2 * v q 4 1))) + (((A q 1 1 * v q 1 2) - (A q 1 2 * v q 1 1)) + ((P q 1 1 * v q 5 2) - (P q 1 2 * v q 5 1)))) + (((A q 2 1 * v q 2 2) - (A q 2 2 * v q 2 1)) + ((P q 2 1 * v q 6 2) - (P q 2 2 * v q 6 1)))) + (((A q 3 1 * v q 3 2) - (A q 3 2 * v q 3 1)) + ((P q 3 1 * v q 7 2) - (P q 3 2 * v q 7 1))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_0_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 0 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 0 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 0 0) z j = _
  rw [scalar_0_0]
  have hd := ((((((ha 0 1).mul (hv 0 2)).sub ((ha 0 2).mul (hv 0 1))).add (((hp 0 1).mul (hv 4 2)).sub ((hp 0 2).mul (hv 4 1)))).add ((((ha 1 1).mul (hv 1 2)).sub ((ha 1 2).mul (hv 1 1))).add (((hp 1 1).mul (hv 5 2)).sub ((hp 1 2).mul (hv 5 1))))).add ((((ha 2 1).mul (hv 2 2)).sub ((ha 2 2).mul (hv 2 1))).add (((hp 2 1).mul (hv 6 2)).sub ((hp 2 2).mul (hv 6 1))))).add ((((ha 3 1).mul (hv 3 2)).sub ((ha 3 2).mul (hv 3 1))).add (((hp 3 1).mul (hv 7 2)).sub ((hp 3 2).mul (hv 7 1))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 1 * v (Function.update z j s) 0 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 0 1)) + ((P (Function.update z j s) 0 1 * v (Function.update z j s) 4 2) - (P (Function.update z j s) 0 2 * v (Function.update z j s) 4 1))) + (((A (Function.update z j s) 1 1 * v (Function.update z j s) 1 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 1 1)) + ((P (Function.update z j s) 1 1 * v (Function.update z j s) 5 2) - (P (Function.update z j s) 1 2 * v (Function.update z j s) 5 1)))) + (((A (Function.update z j s) 2 1 * v (Function.update z j s) 2 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 2 1)) + ((P (Function.update z j s) 2 1 * v (Function.update z j s) 6 2) - (P (Function.update z j s) 2 2 * v (Function.update z j s) 6 1)))) + (((A (Function.update z j s) 3 1 * v (Function.update z j s) 3 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 3 1)) + ((P (Function.update z j s) 3 1 * v (Function.update z j s) 7 2) - (P (Function.update z j s) 3 2 * v (Function.update z j s) 7 1))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_0_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 0 1) =
      (fun q => ((((((A q 0 2 * v q 0 0) - (A q 0 0 * v q 0 2)) + ((P q 0 2 * v q 4 0) - (P q 0 0 * v q 4 2))) + (((A q 1 2 * v q 1 0) - (A q 1 0 * v q 1 2)) + ((P q 1 2 * v q 5 0) - (P q 1 0 * v q 5 2)))) + (((A q 2 2 * v q 2 0) - (A q 2 0 * v q 2 2)) + ((P q 2 2 * v q 6 0) - (P q 2 0 * v q 6 2)))) + (((A q 3 2 * v q 3 0) - (A q 3 0 * v q 3 2)) + ((P q 3 2 * v q 7 0) - (P q 3 0 * v q 7 2))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_0_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 0 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 0 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 0 1) z j = _
  rw [scalar_0_1]
  have hd := ((((((ha 0 2).mul (hv 0 0)).sub ((ha 0 0).mul (hv 0 2))).add (((hp 0 2).mul (hv 4 0)).sub ((hp 0 0).mul (hv 4 2)))).add ((((ha 1 2).mul (hv 1 0)).sub ((ha 1 0).mul (hv 1 2))).add (((hp 1 2).mul (hv 5 0)).sub ((hp 1 0).mul (hv 5 2))))).add ((((ha 2 2).mul (hv 2 0)).sub ((ha 2 0).mul (hv 2 2))).add (((hp 2 2).mul (hv 6 0)).sub ((hp 2 0).mul (hv 6 2))))).add ((((ha 3 2).mul (hv 3 0)).sub ((ha 3 0).mul (hv 3 2))).add (((hp 3 2).mul (hv 7 0)).sub ((hp 3 0).mul (hv 7 2))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 2 * v (Function.update z j s) 0 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 0 2)) + ((P (Function.update z j s) 0 2 * v (Function.update z j s) 4 0) - (P (Function.update z j s) 0 0 * v (Function.update z j s) 4 2))) + (((A (Function.update z j s) 1 2 * v (Function.update z j s) 1 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 1 2)) + ((P (Function.update z j s) 1 2 * v (Function.update z j s) 5 0) - (P (Function.update z j s) 1 0 * v (Function.update z j s) 5 2)))) + (((A (Function.update z j s) 2 2 * v (Function.update z j s) 2 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 2 2)) + ((P (Function.update z j s) 2 2 * v (Function.update z j s) 6 0) - (P (Function.update z j s) 2 0 * v (Function.update z j s) 6 2)))) + (((A (Function.update z j s) 3 2 * v (Function.update z j s) 3 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 3 2)) + ((P (Function.update z j s) 3 2 * v (Function.update z j s) 7 0) - (P (Function.update z j s) 3 0 * v (Function.update z j s) 7 2))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_0_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 0 2) =
      (fun q => ((((((A q 0 0 * v q 0 1) - (A q 0 1 * v q 0 0)) + ((P q 0 0 * v q 4 1) - (P q 0 1 * v q 4 0))) + (((A q 1 0 * v q 1 1) - (A q 1 1 * v q 1 0)) + ((P q 1 0 * v q 5 1) - (P q 1 1 * v q 5 0)))) + (((A q 2 0 * v q 2 1) - (A q 2 1 * v q 2 0)) + ((P q 2 0 * v q 6 1) - (P q 2 1 * v q 6 0)))) + (((A q 3 0 * v q 3 1) - (A q 3 1 * v q 3 0)) + ((P q 3 0 * v q 7 1) - (P q 3 1 * v q 7 0))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_0_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 0 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 0 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 0 2) z j = _
  rw [scalar_0_2]
  have hd := ((((((ha 0 0).mul (hv 0 1)).sub ((ha 0 1).mul (hv 0 0))).add (((hp 0 0).mul (hv 4 1)).sub ((hp 0 1).mul (hv 4 0)))).add ((((ha 1 0).mul (hv 1 1)).sub ((ha 1 1).mul (hv 1 0))).add (((hp 1 0).mul (hv 5 1)).sub ((hp 1 1).mul (hv 5 0))))).add ((((ha 2 0).mul (hv 2 1)).sub ((ha 2 1).mul (hv 2 0))).add (((hp 2 0).mul (hv 6 1)).sub ((hp 2 1).mul (hv 6 0))))).add ((((ha 3 0).mul (hv 3 1)).sub ((ha 3 1).mul (hv 3 0))).add (((hp 3 0).mul (hv 7 1)).sub ((hp 3 1).mul (hv 7 0))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 0 * v (Function.update z j s) 0 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 0 0)) + ((P (Function.update z j s) 0 0 * v (Function.update z j s) 4 1) - (P (Function.update z j s) 0 1 * v (Function.update z j s) 4 0))) + (((A (Function.update z j s) 1 0 * v (Function.update z j s) 1 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 1 0)) + ((P (Function.update z j s) 1 0 * v (Function.update z j s) 5 1) - (P (Function.update z j s) 1 1 * v (Function.update z j s) 5 0)))) + (((A (Function.update z j s) 2 0 * v (Function.update z j s) 2 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 2 0)) + ((P (Function.update z j s) 2 0 * v (Function.update z j s) 6 1) - (P (Function.update z j s) 2 1 * v (Function.update z j s) 6 0)))) + (((A (Function.update z j s) 3 0 * v (Function.update z j s) 3 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 3 0)) + ((P (Function.update z j s) 3 0 * v (Function.update z j s) 7 1) - (P (Function.update z j s) 3 1 * v (Function.update z j s) 7 0))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_1_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 1 1) =
      (fun q => ((((((A q 0 2 * v q 1 0) - (A q 0 0 * v q 1 2)) - ((A q 1 2 * v q 0 0) - (A q 1 0 * v q 0 2))) - ((v q 4 2 * P q 1 0) - (v q 4 0 * P q 1 2))) - ((P q 0 2 * v q 5 0) - (P q 0 0 * v q 5 2))) + (((((A q 2 2 * v q 7 0) - (A q 2 0 * v q 7 2)) - ((A q 3 2 * v q 6 0) - (A q 3 0 * v q 6 2))) + ((v q 2 2 * P q 3 0) - (v q 2 0 * P q 3 2))) - ((v q 3 2 * P q 2 0) - (v q 3 0 * P q 2 2))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_1_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 1 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 1 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 1 1) z j = _
  rw [scalar_1_1]
  have hd := ((((((ha 0 2).mul (hv 1 0)).sub ((ha 0 0).mul (hv 1 2))).sub (((ha 1 2).mul (hv 0 0)).sub ((ha 1 0).mul (hv 0 2)))).sub (((hv 4 2).mul (hp 1 0)).sub ((hv 4 0).mul (hp 1 2)))).sub (((hp 0 2).mul (hv 5 0)).sub ((hp 0 0).mul (hv 5 2)))).add ((((((ha 2 2).mul (hv 7 0)).sub ((ha 2 0).mul (hv 7 2))).sub (((ha 3 2).mul (hv 6 0)).sub ((ha 3 0).mul (hv 6 2)))).add (((hv 2 2).mul (hp 3 0)).sub ((hv 2 0).mul (hp 3 2)))).sub (((hv 3 2).mul (hp 2 0)).sub ((hv 3 0).mul (hp 2 2))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 2 * v (Function.update z j s) 1 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 1 2)) - ((A (Function.update z j s) 1 2 * v (Function.update z j s) 0 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 0 2))) - ((v (Function.update z j s) 4 2 * P (Function.update z j s) 1 0) - (v (Function.update z j s) 4 0 * P (Function.update z j s) 1 2))) - ((P (Function.update z j s) 0 2 * v (Function.update z j s) 5 0) - (P (Function.update z j s) 0 0 * v (Function.update z j s) 5 2))) + (((((A (Function.update z j s) 2 2 * v (Function.update z j s) 7 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 7 2)) - ((A (Function.update z j s) 3 2 * v (Function.update z j s) 6 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 6 2))) + ((v (Function.update z j s) 2 2 * P (Function.update z j s) 3 0) - (v (Function.update z j s) 2 0 * P (Function.update z j s) 3 2))) - ((v (Function.update z j s) 3 2 * P (Function.update z j s) 2 0) - (v (Function.update z j s) 3 0 * P (Function.update z j s) 2 2))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_1_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 1 2) =
      (fun q => ((((((A q 0 0 * v q 1 1) - (A q 0 1 * v q 1 0)) - ((A q 1 0 * v q 0 1) - (A q 1 1 * v q 0 0))) - ((v q 4 0 * P q 1 1) - (v q 4 1 * P q 1 0))) - ((P q 0 0 * v q 5 1) - (P q 0 1 * v q 5 0))) + (((((A q 2 0 * v q 7 1) - (A q 2 1 * v q 7 0)) - ((A q 3 0 * v q 6 1) - (A q 3 1 * v q 6 0))) + ((v q 2 0 * P q 3 1) - (v q 2 1 * P q 3 0))) - ((v q 3 0 * P q 2 1) - (v q 3 1 * P q 2 0))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_1_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 1 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 1 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 1 2) z j = _
  rw [scalar_1_2]
  have hd := ((((((ha 0 0).mul (hv 1 1)).sub ((ha 0 1).mul (hv 1 0))).sub (((ha 1 0).mul (hv 0 1)).sub ((ha 1 1).mul (hv 0 0)))).sub (((hv 4 0).mul (hp 1 1)).sub ((hv 4 1).mul (hp 1 0)))).sub (((hp 0 0).mul (hv 5 1)).sub ((hp 0 1).mul (hv 5 0)))).add ((((((ha 2 0).mul (hv 7 1)).sub ((ha 2 1).mul (hv 7 0))).sub (((ha 3 0).mul (hv 6 1)).sub ((ha 3 1).mul (hv 6 0)))).add (((hv 2 0).mul (hp 3 1)).sub ((hv 2 1).mul (hp 3 0)))).sub (((hv 3 0).mul (hp 2 1)).sub ((hv 3 1).mul (hp 2 0))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 0 * v (Function.update z j s) 1 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 1 0)) - ((A (Function.update z j s) 1 0 * v (Function.update z j s) 0 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 0 0))) - ((v (Function.update z j s) 4 0 * P (Function.update z j s) 1 1) - (v (Function.update z j s) 4 1 * P (Function.update z j s) 1 0))) - ((P (Function.update z j s) 0 0 * v (Function.update z j s) 5 1) - (P (Function.update z j s) 0 1 * v (Function.update z j s) 5 0))) + (((((A (Function.update z j s) 2 0 * v (Function.update z j s) 7 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 7 0)) - ((A (Function.update z j s) 3 0 * v (Function.update z j s) 6 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 6 0))) + ((v (Function.update z j s) 2 0 * P (Function.update z j s) 3 1) - (v (Function.update z j s) 2 1 * P (Function.update z j s) 3 0))) - ((v (Function.update z j s) 3 0 * P (Function.update z j s) 2 1) - (v (Function.update z j s) 3 1 * P (Function.update z j s) 2 0))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_2_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 2 0) =
      (fun q => ((((((A q 0 1 * v q 2 2) - (A q 0 2 * v q 2 1)) - ((A q 2 1 * v q 0 2) - (A q 2 2 * v q 0 1))) - ((v q 4 1 * P q 2 2) - (v q 4 2 * P q 2 1))) - ((P q 0 1 * v q 6 2) - (P q 0 2 * v q 6 1))) - (((((A q 1 1 * v q 7 2) - (A q 1 2 * v q 7 1)) - ((A q 3 1 * v q 5 2) - (A q 3 2 * v q 5 1))) + ((v q 1 1 * P q 3 2) - (v q 1 2 * P q 3 1))) - ((v q 3 1 * P q 1 2) - (v q 3 2 * P q 1 1))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_2_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 2 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 2 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 2 0) z j = _
  rw [scalar_2_0]
  have hd := ((((((ha 0 1).mul (hv 2 2)).sub ((ha 0 2).mul (hv 2 1))).sub (((ha 2 1).mul (hv 0 2)).sub ((ha 2 2).mul (hv 0 1)))).sub (((hv 4 1).mul (hp 2 2)).sub ((hv 4 2).mul (hp 2 1)))).sub (((hp 0 1).mul (hv 6 2)).sub ((hp 0 2).mul (hv 6 1)))).sub ((((((ha 1 1).mul (hv 7 2)).sub ((ha 1 2).mul (hv 7 1))).sub (((ha 3 1).mul (hv 5 2)).sub ((ha 3 2).mul (hv 5 1)))).add (((hv 1 1).mul (hp 3 2)).sub ((hv 1 2).mul (hp 3 1)))).sub (((hv 3 1).mul (hp 1 2)).sub ((hv 3 2).mul (hp 1 1))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 1 * v (Function.update z j s) 2 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 2 1)) - ((A (Function.update z j s) 2 1 * v (Function.update z j s) 0 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 0 1))) - ((v (Function.update z j s) 4 1 * P (Function.update z j s) 2 2) - (v (Function.update z j s) 4 2 * P (Function.update z j s) 2 1))) - ((P (Function.update z j s) 0 1 * v (Function.update z j s) 6 2) - (P (Function.update z j s) 0 2 * v (Function.update z j s) 6 1))) - (((((A (Function.update z j s) 1 1 * v (Function.update z j s) 7 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 7 1)) - ((A (Function.update z j s) 3 1 * v (Function.update z j s) 5 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 5 1))) + ((v (Function.update z j s) 1 1 * P (Function.update z j s) 3 2) - (v (Function.update z j s) 1 2 * P (Function.update z j s) 3 1))) - ((v (Function.update z j s) 3 1 * P (Function.update z j s) 1 2) - (v (Function.update z j s) 3 2 * P (Function.update z j s) 1 1))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_2_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 2 1) =
      (fun q => ((((((A q 0 2 * v q 2 0) - (A q 0 0 * v q 2 2)) - ((A q 2 2 * v q 0 0) - (A q 2 0 * v q 0 2))) - ((v q 4 2 * P q 2 0) - (v q 4 0 * P q 2 2))) - ((P q 0 2 * v q 6 0) - (P q 0 0 * v q 6 2))) - (((((A q 1 2 * v q 7 0) - (A q 1 0 * v q 7 2)) - ((A q 3 2 * v q 5 0) - (A q 3 0 * v q 5 2))) + ((v q 1 2 * P q 3 0) - (v q 1 0 * P q 3 2))) - ((v q 3 2 * P q 1 0) - (v q 3 0 * P q 1 2))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_2_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 2 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 2 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 2 1) z j = _
  rw [scalar_2_1]
  have hd := ((((((ha 0 2).mul (hv 2 0)).sub ((ha 0 0).mul (hv 2 2))).sub (((ha 2 2).mul (hv 0 0)).sub ((ha 2 0).mul (hv 0 2)))).sub (((hv 4 2).mul (hp 2 0)).sub ((hv 4 0).mul (hp 2 2)))).sub (((hp 0 2).mul (hv 6 0)).sub ((hp 0 0).mul (hv 6 2)))).sub ((((((ha 1 2).mul (hv 7 0)).sub ((ha 1 0).mul (hv 7 2))).sub (((ha 3 2).mul (hv 5 0)).sub ((ha 3 0).mul (hv 5 2)))).add (((hv 1 2).mul (hp 3 0)).sub ((hv 1 0).mul (hp 3 2)))).sub (((hv 3 2).mul (hp 1 0)).sub ((hv 3 0).mul (hp 1 2))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 2 * v (Function.update z j s) 2 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 2 2)) - ((A (Function.update z j s) 2 2 * v (Function.update z j s) 0 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 0 2))) - ((v (Function.update z j s) 4 2 * P (Function.update z j s) 2 0) - (v (Function.update z j s) 4 0 * P (Function.update z j s) 2 2))) - ((P (Function.update z j s) 0 2 * v (Function.update z j s) 6 0) - (P (Function.update z j s) 0 0 * v (Function.update z j s) 6 2))) - (((((A (Function.update z j s) 1 2 * v (Function.update z j s) 7 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 7 2)) - ((A (Function.update z j s) 3 2 * v (Function.update z j s) 5 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 5 2))) + ((v (Function.update z j s) 1 2 * P (Function.update z j s) 3 0) - (v (Function.update z j s) 1 0 * P (Function.update z j s) 3 2))) - ((v (Function.update z j s) 3 2 * P (Function.update z j s) 1 0) - (v (Function.update z j s) 3 0 * P (Function.update z j s) 1 2))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_2_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 2 2) =
      (fun q => ((((((A q 0 0 * v q 2 1) - (A q 0 1 * v q 2 0)) - ((A q 2 0 * v q 0 1) - (A q 2 1 * v q 0 0))) - ((v q 4 0 * P q 2 1) - (v q 4 1 * P q 2 0))) - ((P q 0 0 * v q 6 1) - (P q 0 1 * v q 6 0))) - (((((A q 1 0 * v q 7 1) - (A q 1 1 * v q 7 0)) - ((A q 3 0 * v q 5 1) - (A q 3 1 * v q 5 0))) + ((v q 1 0 * P q 3 1) - (v q 1 1 * P q 3 0))) - ((v q 3 0 * P q 1 1) - (v q 3 1 * P q 1 0))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_2_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 2 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 2 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 2 2) z j = _
  rw [scalar_2_2]
  have hd := ((((((ha 0 0).mul (hv 2 1)).sub ((ha 0 1).mul (hv 2 0))).sub (((ha 2 0).mul (hv 0 1)).sub ((ha 2 1).mul (hv 0 0)))).sub (((hv 4 0).mul (hp 2 1)).sub ((hv 4 1).mul (hp 2 0)))).sub (((hp 0 0).mul (hv 6 1)).sub ((hp 0 1).mul (hv 6 0)))).sub ((((((ha 1 0).mul (hv 7 1)).sub ((ha 1 1).mul (hv 7 0))).sub (((ha 3 0).mul (hv 5 1)).sub ((ha 3 1).mul (hv 5 0)))).add (((hv 1 0).mul (hp 3 1)).sub ((hv 1 1).mul (hp 3 0)))).sub (((hv 3 0).mul (hp 1 1)).sub ((hv 3 1).mul (hp 1 0))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 0 * v (Function.update z j s) 2 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 2 0)) - ((A (Function.update z j s) 2 0 * v (Function.update z j s) 0 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 0 0))) - ((v (Function.update z j s) 4 0 * P (Function.update z j s) 2 1) - (v (Function.update z j s) 4 1 * P (Function.update z j s) 2 0))) - ((P (Function.update z j s) 0 0 * v (Function.update z j s) 6 1) - (P (Function.update z j s) 0 1 * v (Function.update z j s) 6 0))) - (((((A (Function.update z j s) 1 0 * v (Function.update z j s) 7 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 7 0)) - ((A (Function.update z j s) 3 0 * v (Function.update z j s) 5 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 5 0))) + ((v (Function.update z j s) 1 0 * P (Function.update z j s) 3 1) - (v (Function.update z j s) 1 1 * P (Function.update z j s) 3 0))) - ((v (Function.update z j s) 3 0 * P (Function.update z j s) 1 1) - (v (Function.update z j s) 3 1 * P (Function.update z j s) 1 0))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_3_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 3 0) =
      (fun q => ((((((A q 0 1 * v q 3 2) - (A q 0 2 * v q 3 1)) - ((A q 3 1 * v q 0 2) - (A q 3 2 * v q 0 1))) - ((v q 4 1 * P q 3 2) - (v q 4 2 * P q 3 1))) - ((P q 0 1 * v q 7 2) - (P q 0 2 * v q 7 1))) + (((((A q 1 1 * v q 6 2) - (A q 1 2 * v q 6 1)) - ((A q 2 1 * v q 5 2) - (A q 2 2 * v q 5 1))) + ((v q 1 1 * P q 2 2) - (v q 1 2 * P q 2 1))) - ((v q 2 1 * P q 1 2) - (v q 2 2 * P q 1 1))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_3_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 3 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 3 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 3 0) z j = _
  rw [scalar_3_0]
  have hd := ((((((ha 0 1).mul (hv 3 2)).sub ((ha 0 2).mul (hv 3 1))).sub (((ha 3 1).mul (hv 0 2)).sub ((ha 3 2).mul (hv 0 1)))).sub (((hv 4 1).mul (hp 3 2)).sub ((hv 4 2).mul (hp 3 1)))).sub (((hp 0 1).mul (hv 7 2)).sub ((hp 0 2).mul (hv 7 1)))).add ((((((ha 1 1).mul (hv 6 2)).sub ((ha 1 2).mul (hv 6 1))).sub (((ha 2 1).mul (hv 5 2)).sub ((ha 2 2).mul (hv 5 1)))).add (((hv 1 1).mul (hp 2 2)).sub ((hv 1 2).mul (hp 2 1)))).sub (((hv 2 1).mul (hp 1 2)).sub ((hv 2 2).mul (hp 1 1))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 1 * v (Function.update z j s) 3 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 3 1)) - ((A (Function.update z j s) 3 1 * v (Function.update z j s) 0 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 0 1))) - ((v (Function.update z j s) 4 1 * P (Function.update z j s) 3 2) - (v (Function.update z j s) 4 2 * P (Function.update z j s) 3 1))) - ((P (Function.update z j s) 0 1 * v (Function.update z j s) 7 2) - (P (Function.update z j s) 0 2 * v (Function.update z j s) 7 1))) + (((((A (Function.update z j s) 1 1 * v (Function.update z j s) 6 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 6 1)) - ((A (Function.update z j s) 2 1 * v (Function.update z j s) 5 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 5 1))) + ((v (Function.update z j s) 1 1 * P (Function.update z j s) 2 2) - (v (Function.update z j s) 1 2 * P (Function.update z j s) 2 1))) - ((v (Function.update z j s) 2 1 * P (Function.update z j s) 1 2) - (v (Function.update z j s) 2 2 * P (Function.update z j s) 1 1))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_3_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 3 1) =
      (fun q => ((((((A q 0 2 * v q 3 0) - (A q 0 0 * v q 3 2)) - ((A q 3 2 * v q 0 0) - (A q 3 0 * v q 0 2))) - ((v q 4 2 * P q 3 0) - (v q 4 0 * P q 3 2))) - ((P q 0 2 * v q 7 0) - (P q 0 0 * v q 7 2))) + (((((A q 1 2 * v q 6 0) - (A q 1 0 * v q 6 2)) - ((A q 2 2 * v q 5 0) - (A q 2 0 * v q 5 2))) + ((v q 1 2 * P q 2 0) - (v q 1 0 * P q 2 2))) - ((v q 2 2 * P q 1 0) - (v q 2 0 * P q 1 2))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_3_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 3 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 3 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 3 1) z j = _
  rw [scalar_3_1]
  have hd := ((((((ha 0 2).mul (hv 3 0)).sub ((ha 0 0).mul (hv 3 2))).sub (((ha 3 2).mul (hv 0 0)).sub ((ha 3 0).mul (hv 0 2)))).sub (((hv 4 2).mul (hp 3 0)).sub ((hv 4 0).mul (hp 3 2)))).sub (((hp 0 2).mul (hv 7 0)).sub ((hp 0 0).mul (hv 7 2)))).add ((((((ha 1 2).mul (hv 6 0)).sub ((ha 1 0).mul (hv 6 2))).sub (((ha 2 2).mul (hv 5 0)).sub ((ha 2 0).mul (hv 5 2)))).add (((hv 1 2).mul (hp 2 0)).sub ((hv 1 0).mul (hp 2 2)))).sub (((hv 2 2).mul (hp 1 0)).sub ((hv 2 0).mul (hp 1 2))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 2 * v (Function.update z j s) 3 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 3 2)) - ((A (Function.update z j s) 3 2 * v (Function.update z j s) 0 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 0 2))) - ((v (Function.update z j s) 4 2 * P (Function.update z j s) 3 0) - (v (Function.update z j s) 4 0 * P (Function.update z j s) 3 2))) - ((P (Function.update z j s) 0 2 * v (Function.update z j s) 7 0) - (P (Function.update z j s) 0 0 * v (Function.update z j s) 7 2))) + (((((A (Function.update z j s) 1 2 * v (Function.update z j s) 6 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 6 2)) - ((A (Function.update z j s) 2 2 * v (Function.update z j s) 5 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 5 2))) + ((v (Function.update z j s) 1 2 * P (Function.update z j s) 2 0) - (v (Function.update z j s) 1 0 * P (Function.update z j s) 2 2))) - ((v (Function.update z j s) 2 2 * P (Function.update z j s) 1 0) - (v (Function.update z j s) 2 0 * P (Function.update z j s) 1 2))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_3_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 3 2) =
      (fun q => ((((((A q 0 0 * v q 3 1) - (A q 0 1 * v q 3 0)) - ((A q 3 0 * v q 0 1) - (A q 3 1 * v q 0 0))) - ((v q 4 0 * P q 3 1) - (v q 4 1 * P q 3 0))) - ((P q 0 0 * v q 7 1) - (P q 0 1 * v q 7 0))) + (((((A q 1 0 * v q 6 1) - (A q 1 1 * v q 6 0)) - ((A q 2 0 * v q 5 1) - (A q 2 1 * v q 5 0))) + ((v q 1 0 * P q 2 1) - (v q 1 1 * P q 2 0))) - ((v q 2 0 * P q 1 1) - (v q 2 1 * P q 1 0))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_3_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 3 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 3 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 3 2) z j = _
  rw [scalar_3_2]
  have hd := ((((((ha 0 0).mul (hv 3 1)).sub ((ha 0 1).mul (hv 3 0))).sub (((ha 3 0).mul (hv 0 1)).sub ((ha 3 1).mul (hv 0 0)))).sub (((hv 4 0).mul (hp 3 1)).sub ((hv 4 1).mul (hp 3 0)))).sub (((hp 0 0).mul (hv 7 1)).sub ((hp 0 1).mul (hv 7 0)))).add ((((((ha 1 0).mul (hv 6 1)).sub ((ha 1 1).mul (hv 6 0))).sub (((ha 2 0).mul (hv 5 1)).sub ((ha 2 1).mul (hv 5 0)))).add (((hv 1 0).mul (hp 2 1)).sub ((hv 1 1).mul (hp 2 0)))).sub (((hv 2 0).mul (hp 1 1)).sub ((hv 2 1).mul (hp 1 0))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 0 * v (Function.update z j s) 3 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 3 0)) - ((A (Function.update z j s) 3 0 * v (Function.update z j s) 0 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 0 0))) - ((v (Function.update z j s) 4 0 * P (Function.update z j s) 3 1) - (v (Function.update z j s) 4 1 * P (Function.update z j s) 3 0))) - ((P (Function.update z j s) 0 0 * v (Function.update z j s) 7 1) - (P (Function.update z j s) 0 1 * v (Function.update z j s) 7 0))) + (((((A (Function.update z j s) 1 0 * v (Function.update z j s) 6 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 6 0)) - ((A (Function.update z j s) 2 0 * v (Function.update z j s) 5 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 5 0))) + ((v (Function.update z j s) 1 0 * P (Function.update z j s) 2 1) - (v (Function.update z j s) 1 1 * P (Function.update z j s) 2 0))) - ((v (Function.update z j s) 2 0 * P (Function.update z j s) 1 1) - (v (Function.update z j s) 2 1 * P (Function.update z j s) 1 0))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_4_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 4 0) =
      (fun q => ((((((A q 0 1 * v q 4 2) - (A q 0 2 * v q 4 1)) + ((v q 0 1 * P q 0 2) - (v q 0 2 * P q 0 1))) + (((A q 1 1 * v q 5 2) - (A q 1 2 * v q 5 1)) + ((v q 1 1 * P q 1 2) - (v q 1 2 * P q 1 1)))) + (((A q 2 1 * v q 6 2) - (A q 2 2 * v q 6 1)) + ((v q 2 1 * P q 2 2) - (v q 2 2 * P q 2 1)))) + (((A q 3 1 * v q 7 2) - (A q 3 2 * v q 7 1)) + ((v q 3 1 * P q 3 2) - (v q 3 2 * P q 3 1))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_4_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 4 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 4 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 4 0) z j = _
  rw [scalar_4_0]
  have hd := ((((((ha 0 1).mul (hv 4 2)).sub ((ha 0 2).mul (hv 4 1))).add (((hv 0 1).mul (hp 0 2)).sub ((hv 0 2).mul (hp 0 1)))).add ((((ha 1 1).mul (hv 5 2)).sub ((ha 1 2).mul (hv 5 1))).add (((hv 1 1).mul (hp 1 2)).sub ((hv 1 2).mul (hp 1 1))))).add ((((ha 2 1).mul (hv 6 2)).sub ((ha 2 2).mul (hv 6 1))).add (((hv 2 1).mul (hp 2 2)).sub ((hv 2 2).mul (hp 2 1))))).add ((((ha 3 1).mul (hv 7 2)).sub ((ha 3 2).mul (hv 7 1))).add (((hv 3 1).mul (hp 3 2)).sub ((hv 3 2).mul (hp 3 1))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 1 * v (Function.update z j s) 4 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 4 1)) + ((v (Function.update z j s) 0 1 * P (Function.update z j s) 0 2) - (v (Function.update z j s) 0 2 * P (Function.update z j s) 0 1))) + (((A (Function.update z j s) 1 1 * v (Function.update z j s) 5 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 5 1)) + ((v (Function.update z j s) 1 1 * P (Function.update z j s) 1 2) - (v (Function.update z j s) 1 2 * P (Function.update z j s) 1 1)))) + (((A (Function.update z j s) 2 1 * v (Function.update z j s) 6 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 6 1)) + ((v (Function.update z j s) 2 1 * P (Function.update z j s) 2 2) - (v (Function.update z j s) 2 2 * P (Function.update z j s) 2 1)))) + (((A (Function.update z j s) 3 1 * v (Function.update z j s) 7 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 7 1)) + ((v (Function.update z j s) 3 1 * P (Function.update z j s) 3 2) - (v (Function.update z j s) 3 2 * P (Function.update z j s) 3 1))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_4_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 4 1) =
      (fun q => ((((((A q 0 2 * v q 4 0) - (A q 0 0 * v q 4 2)) + ((v q 0 2 * P q 0 0) - (v q 0 0 * P q 0 2))) + (((A q 1 2 * v q 5 0) - (A q 1 0 * v q 5 2)) + ((v q 1 2 * P q 1 0) - (v q 1 0 * P q 1 2)))) + (((A q 2 2 * v q 6 0) - (A q 2 0 * v q 6 2)) + ((v q 2 2 * P q 2 0) - (v q 2 0 * P q 2 2)))) + (((A q 3 2 * v q 7 0) - (A q 3 0 * v q 7 2)) + ((v q 3 2 * P q 3 0) - (v q 3 0 * P q 3 2))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_4_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 4 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 4 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 4 1) z j = _
  rw [scalar_4_1]
  have hd := ((((((ha 0 2).mul (hv 4 0)).sub ((ha 0 0).mul (hv 4 2))).add (((hv 0 2).mul (hp 0 0)).sub ((hv 0 0).mul (hp 0 2)))).add ((((ha 1 2).mul (hv 5 0)).sub ((ha 1 0).mul (hv 5 2))).add (((hv 1 2).mul (hp 1 0)).sub ((hv 1 0).mul (hp 1 2))))).add ((((ha 2 2).mul (hv 6 0)).sub ((ha 2 0).mul (hv 6 2))).add (((hv 2 2).mul (hp 2 0)).sub ((hv 2 0).mul (hp 2 2))))).add ((((ha 3 2).mul (hv 7 0)).sub ((ha 3 0).mul (hv 7 2))).add (((hv 3 2).mul (hp 3 0)).sub ((hv 3 0).mul (hp 3 2))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 2 * v (Function.update z j s) 4 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 4 2)) + ((v (Function.update z j s) 0 2 * P (Function.update z j s) 0 0) - (v (Function.update z j s) 0 0 * P (Function.update z j s) 0 2))) + (((A (Function.update z j s) 1 2 * v (Function.update z j s) 5 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 5 2)) + ((v (Function.update z j s) 1 2 * P (Function.update z j s) 1 0) - (v (Function.update z j s) 1 0 * P (Function.update z j s) 1 2)))) + (((A (Function.update z j s) 2 2 * v (Function.update z j s) 6 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 6 2)) + ((v (Function.update z j s) 2 2 * P (Function.update z j s) 2 0) - (v (Function.update z j s) 2 0 * P (Function.update z j s) 2 2)))) + (((A (Function.update z j s) 3 2 * v (Function.update z j s) 7 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 7 2)) + ((v (Function.update z j s) 3 2 * P (Function.update z j s) 3 0) - (v (Function.update z j s) 3 0 * P (Function.update z j s) 3 2))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_4_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 4 2) =
      (fun q => ((((((A q 0 0 * v q 4 1) - (A q 0 1 * v q 4 0)) + ((v q 0 0 * P q 0 1) - (v q 0 1 * P q 0 0))) + (((A q 1 0 * v q 5 1) - (A q 1 1 * v q 5 0)) + ((v q 1 0 * P q 1 1) - (v q 1 1 * P q 1 0)))) + (((A q 2 0 * v q 6 1) - (A q 2 1 * v q 6 0)) + ((v q 2 0 * P q 2 1) - (v q 2 1 * P q 2 0)))) + (((A q 3 0 * v q 7 1) - (A q 3 1 * v q 7 0)) + ((v q 3 0 * P q 3 1) - (v q 3 1 * P q 3 0))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_4_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 4 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 4 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 4 2) z j = _
  rw [scalar_4_2]
  have hd := ((((((ha 0 0).mul (hv 4 1)).sub ((ha 0 1).mul (hv 4 0))).add (((hv 0 0).mul (hp 0 1)).sub ((hv 0 1).mul (hp 0 0)))).add ((((ha 1 0).mul (hv 5 1)).sub ((ha 1 1).mul (hv 5 0))).add (((hv 1 0).mul (hp 1 1)).sub ((hv 1 1).mul (hp 1 0))))).add ((((ha 2 0).mul (hv 6 1)).sub ((ha 2 1).mul (hv 6 0))).add (((hv 2 0).mul (hp 2 1)).sub ((hv 2 1).mul (hp 2 0))))).add ((((ha 3 0).mul (hv 7 1)).sub ((ha 3 1).mul (hv 7 0))).add (((hv 3 0).mul (hp 3 1)).sub ((hv 3 1).mul (hp 3 0))))
  change deriv (fun s => ((((((A (Function.update z j s) 0 0 * v (Function.update z j s) 4 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 4 0)) + ((v (Function.update z j s) 0 0 * P (Function.update z j s) 0 1) - (v (Function.update z j s) 0 1 * P (Function.update z j s) 0 0))) + (((A (Function.update z j s) 1 0 * v (Function.update z j s) 5 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 5 0)) + ((v (Function.update z j s) 1 0 * P (Function.update z j s) 1 1) - (v (Function.update z j s) 1 1 * P (Function.update z j s) 1 0)))) + (((A (Function.update z j s) 2 0 * v (Function.update z j s) 6 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 6 0)) + ((v (Function.update z j s) 2 0 * P (Function.update z j s) 2 1) - (v (Function.update z j s) 2 1 * P (Function.update z j s) 2 0)))) + (((A (Function.update z j s) 3 0 * v (Function.update z j s) 7 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 7 0)) + ((v (Function.update z j s) 3 0 * P (Function.update z j s) 3 1) - (v (Function.update z j s) 3 1 * P (Function.update z j s) 3 0))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_5_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 5 0) =
      (fun q => ((((((A q 2 1 * v q 3 2) - (A q 2 2 * v q 3 1)) - ((A q 3 1 * v q 2 2) - (A q 3 2 * v q 2 1))) - ((v q 6 1 * P q 3 2) - (v q 6 2 * P q 3 1))) - ((P q 2 1 * v q 7 2) - (P q 2 2 * v q 7 1))) + (((((A q 0 1 * v q 5 2) - (A q 0 2 * v q 5 1)) - ((A q 1 1 * v q 4 2) - (A q 1 2 * v q 4 1))) + ((v q 0 1 * P q 1 2) - (v q 0 2 * P q 1 1))) - ((v q 1 1 * P q 0 2) - (v q 1 2 * P q 0 1))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_5_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 5 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 5 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 5 0) z j = _
  rw [scalar_5_0]
  have hd := ((((((ha 2 1).mul (hv 3 2)).sub ((ha 2 2).mul (hv 3 1))).sub (((ha 3 1).mul (hv 2 2)).sub ((ha 3 2).mul (hv 2 1)))).sub (((hv 6 1).mul (hp 3 2)).sub ((hv 6 2).mul (hp 3 1)))).sub (((hp 2 1).mul (hv 7 2)).sub ((hp 2 2).mul (hv 7 1)))).add ((((((ha 0 1).mul (hv 5 2)).sub ((ha 0 2).mul (hv 5 1))).sub (((ha 1 1).mul (hv 4 2)).sub ((ha 1 2).mul (hv 4 1)))).add (((hv 0 1).mul (hp 1 2)).sub ((hv 0 2).mul (hp 1 1)))).sub (((hv 1 1).mul (hp 0 2)).sub ((hv 1 2).mul (hp 0 1))))
  change deriv (fun s => ((((((A (Function.update z j s) 2 1 * v (Function.update z j s) 3 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 3 1)) - ((A (Function.update z j s) 3 1 * v (Function.update z j s) 2 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 2 1))) - ((v (Function.update z j s) 6 1 * P (Function.update z j s) 3 2) - (v (Function.update z j s) 6 2 * P (Function.update z j s) 3 1))) - ((P (Function.update z j s) 2 1 * v (Function.update z j s) 7 2) - (P (Function.update z j s) 2 2 * v (Function.update z j s) 7 1))) + (((((A (Function.update z j s) 0 1 * v (Function.update z j s) 5 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 5 1)) - ((A (Function.update z j s) 1 1 * v (Function.update z j s) 4 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 4 1))) + ((v (Function.update z j s) 0 1 * P (Function.update z j s) 1 2) - (v (Function.update z j s) 0 2 * P (Function.update z j s) 1 1))) - ((v (Function.update z j s) 1 1 * P (Function.update z j s) 0 2) - (v (Function.update z j s) 1 2 * P (Function.update z j s) 0 1))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_5_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 5 1) =
      (fun q => ((((((A q 2 2 * v q 3 0) - (A q 2 0 * v q 3 2)) - ((A q 3 2 * v q 2 0) - (A q 3 0 * v q 2 2))) - ((v q 6 2 * P q 3 0) - (v q 6 0 * P q 3 2))) - ((P q 2 2 * v q 7 0) - (P q 2 0 * v q 7 2))) + (((((A q 0 2 * v q 5 0) - (A q 0 0 * v q 5 2)) - ((A q 1 2 * v q 4 0) - (A q 1 0 * v q 4 2))) + ((v q 0 2 * P q 1 0) - (v q 0 0 * P q 1 2))) - ((v q 1 2 * P q 0 0) - (v q 1 0 * P q 0 2))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_5_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 5 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 5 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 5 1) z j = _
  rw [scalar_5_1]
  have hd := ((((((ha 2 2).mul (hv 3 0)).sub ((ha 2 0).mul (hv 3 2))).sub (((ha 3 2).mul (hv 2 0)).sub ((ha 3 0).mul (hv 2 2)))).sub (((hv 6 2).mul (hp 3 0)).sub ((hv 6 0).mul (hp 3 2)))).sub (((hp 2 2).mul (hv 7 0)).sub ((hp 2 0).mul (hv 7 2)))).add ((((((ha 0 2).mul (hv 5 0)).sub ((ha 0 0).mul (hv 5 2))).sub (((ha 1 2).mul (hv 4 0)).sub ((ha 1 0).mul (hv 4 2)))).add (((hv 0 2).mul (hp 1 0)).sub ((hv 0 0).mul (hp 1 2)))).sub (((hv 1 2).mul (hp 0 0)).sub ((hv 1 0).mul (hp 0 2))))
  change deriv (fun s => ((((((A (Function.update z j s) 2 2 * v (Function.update z j s) 3 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 3 2)) - ((A (Function.update z j s) 3 2 * v (Function.update z j s) 2 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 2 2))) - ((v (Function.update z j s) 6 2 * P (Function.update z j s) 3 0) - (v (Function.update z j s) 6 0 * P (Function.update z j s) 3 2))) - ((P (Function.update z j s) 2 2 * v (Function.update z j s) 7 0) - (P (Function.update z j s) 2 0 * v (Function.update z j s) 7 2))) + (((((A (Function.update z j s) 0 2 * v (Function.update z j s) 5 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 5 2)) - ((A (Function.update z j s) 1 2 * v (Function.update z j s) 4 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 4 2))) + ((v (Function.update z j s) 0 2 * P (Function.update z j s) 1 0) - (v (Function.update z j s) 0 0 * P (Function.update z j s) 1 2))) - ((v (Function.update z j s) 1 2 * P (Function.update z j s) 0 0) - (v (Function.update z j s) 1 0 * P (Function.update z j s) 0 2))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_5_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 5 2) =
      (fun q => ((((((A q 2 0 * v q 3 1) - (A q 2 1 * v q 3 0)) - ((A q 3 0 * v q 2 1) - (A q 3 1 * v q 2 0))) - ((v q 6 0 * P q 3 1) - (v q 6 1 * P q 3 0))) - ((P q 2 0 * v q 7 1) - (P q 2 1 * v q 7 0))) + (((((A q 0 0 * v q 5 1) - (A q 0 1 * v q 5 0)) - ((A q 1 0 * v q 4 1) - (A q 1 1 * v q 4 0))) + ((v q 0 0 * P q 1 1) - (v q 0 1 * P q 1 0))) - ((v q 1 0 * P q 0 1) - (v q 1 1 * P q 0 0))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_5_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 5 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 5 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 5 2) z j = _
  rw [scalar_5_2]
  have hd := ((((((ha 2 0).mul (hv 3 1)).sub ((ha 2 1).mul (hv 3 0))).sub (((ha 3 0).mul (hv 2 1)).sub ((ha 3 1).mul (hv 2 0)))).sub (((hv 6 0).mul (hp 3 1)).sub ((hv 6 1).mul (hp 3 0)))).sub (((hp 2 0).mul (hv 7 1)).sub ((hp 2 1).mul (hv 7 0)))).add ((((((ha 0 0).mul (hv 5 1)).sub ((ha 0 1).mul (hv 5 0))).sub (((ha 1 0).mul (hv 4 1)).sub ((ha 1 1).mul (hv 4 0)))).add (((hv 0 0).mul (hp 1 1)).sub ((hv 0 1).mul (hp 1 0)))).sub (((hv 1 0).mul (hp 0 1)).sub ((hv 1 1).mul (hp 0 0))))
  change deriv (fun s => ((((((A (Function.update z j s) 2 0 * v (Function.update z j s) 3 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 3 0)) - ((A (Function.update z j s) 3 0 * v (Function.update z j s) 2 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 2 0))) - ((v (Function.update z j s) 6 0 * P (Function.update z j s) 3 1) - (v (Function.update z j s) 6 1 * P (Function.update z j s) 3 0))) - ((P (Function.update z j s) 2 0 * v (Function.update z j s) 7 1) - (P (Function.update z j s) 2 1 * v (Function.update z j s) 7 0))) + (((((A (Function.update z j s) 0 0 * v (Function.update z j s) 5 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 5 0)) - ((A (Function.update z j s) 1 0 * v (Function.update z j s) 4 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 4 0))) + ((v (Function.update z j s) 0 0 * P (Function.update z j s) 1 1) - (v (Function.update z j s) 0 1 * P (Function.update z j s) 1 0))) - ((v (Function.update z j s) 1 0 * P (Function.update z j s) 0 1) - (v (Function.update z j s) 1 1 * P (Function.update z j s) 0 0))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_6_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 6 0) =
      (fun q => (-((((((A q 1 1 * v q 3 2) - (A q 1 2 * v q 3 1)) - ((A q 3 1 * v q 1 2) - (A q 3 2 * v q 1 1))) - ((v q 5 1 * P q 3 2) - (v q 5 2 * P q 3 1))) - ((P q 1 1 * v q 7 2) - (P q 1 2 * v q 7 1))) - (((((A q 0 1 * v q 6 2) - (A q 0 2 * v q 6 1)) - ((A q 2 1 * v q 4 2) - (A q 2 2 * v q 4 1))) + ((v q 0 1 * P q 2 2) - (v q 0 2 * P q 2 1))) - ((v q 2 1 * P q 0 2) - (v q 2 2 * P q 0 1)))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_6_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 6 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 6 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 6 0) z j = _
  rw [scalar_6_0]
  have hd := (((((((ha 1 1).mul (hv 3 2)).sub ((ha 1 2).mul (hv 3 1))).sub (((ha 3 1).mul (hv 1 2)).sub ((ha 3 2).mul (hv 1 1)))).sub (((hv 5 1).mul (hp 3 2)).sub ((hv 5 2).mul (hp 3 1)))).sub (((hp 1 1).mul (hv 7 2)).sub ((hp 1 2).mul (hv 7 1)))).sub ((((((ha 0 1).mul (hv 6 2)).sub ((ha 0 2).mul (hv 6 1))).sub (((ha 2 1).mul (hv 4 2)).sub ((ha 2 2).mul (hv 4 1)))).add (((hv 0 1).mul (hp 2 2)).sub ((hv 0 2).mul (hp 2 1)))).sub (((hv 2 1).mul (hp 0 2)).sub ((hv 2 2).mul (hp 0 1))))).neg
  change deriv (fun s => (-((((((A (Function.update z j s) 1 1 * v (Function.update z j s) 3 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 3 1)) - ((A (Function.update z j s) 3 1 * v (Function.update z j s) 1 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 1 1))) - ((v (Function.update z j s) 5 1 * P (Function.update z j s) 3 2) - (v (Function.update z j s) 5 2 * P (Function.update z j s) 3 1))) - ((P (Function.update z j s) 1 1 * v (Function.update z j s) 7 2) - (P (Function.update z j s) 1 2 * v (Function.update z j s) 7 1))) - (((((A (Function.update z j s) 0 1 * v (Function.update z j s) 6 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 6 1)) - ((A (Function.update z j s) 2 1 * v (Function.update z j s) 4 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 4 1))) + ((v (Function.update z j s) 0 1 * P (Function.update z j s) 2 2) - (v (Function.update z j s) 0 2 * P (Function.update z j s) 2 1))) - ((v (Function.update z j s) 2 1 * P (Function.update z j s) 0 2) - (v (Function.update z j s) 2 2 * P (Function.update z j s) 0 1)))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_6_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 6 1) =
      (fun q => (-((((((A q 1 2 * v q 3 0) - (A q 1 0 * v q 3 2)) - ((A q 3 2 * v q 1 0) - (A q 3 0 * v q 1 2))) - ((v q 5 2 * P q 3 0) - (v q 5 0 * P q 3 2))) - ((P q 1 2 * v q 7 0) - (P q 1 0 * v q 7 2))) - (((((A q 0 2 * v q 6 0) - (A q 0 0 * v q 6 2)) - ((A q 2 2 * v q 4 0) - (A q 2 0 * v q 4 2))) + ((v q 0 2 * P q 2 0) - (v q 0 0 * P q 2 2))) - ((v q 2 2 * P q 0 0) - (v q 2 0 * P q 0 2)))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_6_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 6 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 6 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 6 1) z j = _
  rw [scalar_6_1]
  have hd := (((((((ha 1 2).mul (hv 3 0)).sub ((ha 1 0).mul (hv 3 2))).sub (((ha 3 2).mul (hv 1 0)).sub ((ha 3 0).mul (hv 1 2)))).sub (((hv 5 2).mul (hp 3 0)).sub ((hv 5 0).mul (hp 3 2)))).sub (((hp 1 2).mul (hv 7 0)).sub ((hp 1 0).mul (hv 7 2)))).sub ((((((ha 0 2).mul (hv 6 0)).sub ((ha 0 0).mul (hv 6 2))).sub (((ha 2 2).mul (hv 4 0)).sub ((ha 2 0).mul (hv 4 2)))).add (((hv 0 2).mul (hp 2 0)).sub ((hv 0 0).mul (hp 2 2)))).sub (((hv 2 2).mul (hp 0 0)).sub ((hv 2 0).mul (hp 0 2))))).neg
  change deriv (fun s => (-((((((A (Function.update z j s) 1 2 * v (Function.update z j s) 3 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 3 2)) - ((A (Function.update z j s) 3 2 * v (Function.update z j s) 1 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 1 2))) - ((v (Function.update z j s) 5 2 * P (Function.update z j s) 3 0) - (v (Function.update z j s) 5 0 * P (Function.update z j s) 3 2))) - ((P (Function.update z j s) 1 2 * v (Function.update z j s) 7 0) - (P (Function.update z j s) 1 0 * v (Function.update z j s) 7 2))) - (((((A (Function.update z j s) 0 2 * v (Function.update z j s) 6 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 6 2)) - ((A (Function.update z j s) 2 2 * v (Function.update z j s) 4 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 4 2))) + ((v (Function.update z j s) 0 2 * P (Function.update z j s) 2 0) - (v (Function.update z j s) 0 0 * P (Function.update z j s) 2 2))) - ((v (Function.update z j s) 2 2 * P (Function.update z j s) 0 0) - (v (Function.update z j s) 2 0 * P (Function.update z j s) 0 2)))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_6_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 6 2) =
      (fun q => (-((((((A q 1 0 * v q 3 1) - (A q 1 1 * v q 3 0)) - ((A q 3 0 * v q 1 1) - (A q 3 1 * v q 1 0))) - ((v q 5 0 * P q 3 1) - (v q 5 1 * P q 3 0))) - ((P q 1 0 * v q 7 1) - (P q 1 1 * v q 7 0))) - (((((A q 0 0 * v q 6 1) - (A q 0 1 * v q 6 0)) - ((A q 2 0 * v q 4 1) - (A q 2 1 * v q 4 0))) + ((v q 0 0 * P q 2 1) - (v q 0 1 * P q 2 0))) - ((v q 2 0 * P q 0 1) - (v q 2 1 * P q 0 0)))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_6_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 6 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 6 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 6 2) z j = _
  rw [scalar_6_2]
  have hd := (((((((ha 1 0).mul (hv 3 1)).sub ((ha 1 1).mul (hv 3 0))).sub (((ha 3 0).mul (hv 1 1)).sub ((ha 3 1).mul (hv 1 0)))).sub (((hv 5 0).mul (hp 3 1)).sub ((hv 5 1).mul (hp 3 0)))).sub (((hp 1 0).mul (hv 7 1)).sub ((hp 1 1).mul (hv 7 0)))).sub ((((((ha 0 0).mul (hv 6 1)).sub ((ha 0 1).mul (hv 6 0))).sub (((ha 2 0).mul (hv 4 1)).sub ((ha 2 1).mul (hv 4 0)))).add (((hv 0 0).mul (hp 2 1)).sub ((hv 0 1).mul (hp 2 0)))).sub (((hv 2 0).mul (hp 0 1)).sub ((hv 2 1).mul (hp 0 0))))).neg
  change deriv (fun s => (-((((((A (Function.update z j s) 1 0 * v (Function.update z j s) 3 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 3 0)) - ((A (Function.update z j s) 3 0 * v (Function.update z j s) 1 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 1 0))) - ((v (Function.update z j s) 5 0 * P (Function.update z j s) 3 1) - (v (Function.update z j s) 5 1 * P (Function.update z j s) 3 0))) - ((P (Function.update z j s) 1 0 * v (Function.update z j s) 7 1) - (P (Function.update z j s) 1 1 * v (Function.update z j s) 7 0))) - (((((A (Function.update z j s) 0 0 * v (Function.update z j s) 6 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 6 0)) - ((A (Function.update z j s) 2 0 * v (Function.update z j s) 4 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 4 0))) + ((v (Function.update z j s) 0 0 * P (Function.update z j s) 2 1) - (v (Function.update z j s) 0 1 * P (Function.update z j s) 2 0))) - ((v (Function.update z j s) 2 0 * P (Function.update z j s) 0 1) - (v (Function.update z j s) 2 1 * P (Function.update z j s) 0 0)))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_7_0 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 7 0) =
      (fun q => ((((((A q 1 1 * v q 2 2) - (A q 1 2 * v q 2 1)) - ((A q 2 1 * v q 1 2) - (A q 2 2 * v q 1 1))) - ((v q 5 1 * P q 2 2) - (v q 5 2 * P q 2 1))) - ((P q 1 1 * v q 6 2) - (P q 1 2 * v q 6 1))) + (((((A q 0 1 * v q 7 2) - (A q 0 2 * v q 7 1)) - ((A q 3 1 * v q 4 2) - (A q 3 2 * v q 4 1))) + ((v q 0 1 * P q 3 2) - (v q 0 2 * P q 3 1))) - ((v q 3 1 * P q 0 2) - (v q 3 2 * P q 0 1))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_7_0
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 7 0 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 7 0 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 7 0) z j = _
  rw [scalar_7_0]
  have hd := ((((((ha 1 1).mul (hv 2 2)).sub ((ha 1 2).mul (hv 2 1))).sub (((ha 2 1).mul (hv 1 2)).sub ((ha 2 2).mul (hv 1 1)))).sub (((hv 5 1).mul (hp 2 2)).sub ((hv 5 2).mul (hp 2 1)))).sub (((hp 1 1).mul (hv 6 2)).sub ((hp 1 2).mul (hv 6 1)))).add ((((((ha 0 1).mul (hv 7 2)).sub ((ha 0 2).mul (hv 7 1))).sub (((ha 3 1).mul (hv 4 2)).sub ((ha 3 2).mul (hv 4 1)))).add (((hv 0 1).mul (hp 3 2)).sub ((hv 0 2).mul (hp 3 1)))).sub (((hv 3 1).mul (hp 0 2)).sub ((hv 3 2).mul (hp 0 1))))
  change deriv (fun s => ((((((A (Function.update z j s) 1 1 * v (Function.update z j s) 2 2) - (A (Function.update z j s) 1 2 * v (Function.update z j s) 2 1)) - ((A (Function.update z j s) 2 1 * v (Function.update z j s) 1 2) - (A (Function.update z j s) 2 2 * v (Function.update z j s) 1 1))) - ((v (Function.update z j s) 5 1 * P (Function.update z j s) 2 2) - (v (Function.update z j s) 5 2 * P (Function.update z j s) 2 1))) - ((P (Function.update z j s) 1 1 * v (Function.update z j s) 6 2) - (P (Function.update z j s) 1 2 * v (Function.update z j s) 6 1))) + (((((A (Function.update z j s) 0 1 * v (Function.update z j s) 7 2) - (A (Function.update z j s) 0 2 * v (Function.update z j s) 7 1)) - ((A (Function.update z j s) 3 1 * v (Function.update z j s) 4 2) - (A (Function.update z j s) 3 2 * v (Function.update z j s) 4 1))) + ((v (Function.update z j s) 0 1 * P (Function.update z j s) 3 2) - (v (Function.update z j s) 0 2 * P (Function.update z j s) 3 1))) - ((v (Function.update z j s) 3 1 * P (Function.update z j s) 0 2) - (v (Function.update z j s) 3 2 * P (Function.update z j s) 0 1))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_7_1 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 7 1) =
      (fun q => ((((((A q 1 2 * v q 2 0) - (A q 1 0 * v q 2 2)) - ((A q 2 2 * v q 1 0) - (A q 2 0 * v q 1 2))) - ((v q 5 2 * P q 2 0) - (v q 5 0 * P q 2 2))) - ((P q 1 2 * v q 6 0) - (P q 1 0 * v q 6 2))) + (((((A q 0 2 * v q 7 0) - (A q 0 0 * v q 7 2)) - ((A q 3 2 * v q 4 0) - (A q 3 0 * v q 4 2))) + ((v q 0 2 * P q 3 0) - (v q 0 0 * P q 3 2))) - ((v q 3 2 * P q 0 0) - (v q 3 0 * P q 0 2))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_7_1
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 7 1 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 7 1 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 7 1) z j = _
  rw [scalar_7_1]
  have hd := ((((((ha 1 2).mul (hv 2 0)).sub ((ha 1 0).mul (hv 2 2))).sub (((ha 2 2).mul (hv 1 0)).sub ((ha 2 0).mul (hv 1 2)))).sub (((hv 5 2).mul (hp 2 0)).sub ((hv 5 0).mul (hp 2 2)))).sub (((hp 1 2).mul (hv 6 0)).sub ((hp 1 0).mul (hv 6 2)))).add ((((((ha 0 2).mul (hv 7 0)).sub ((ha 0 0).mul (hv 7 2))).sub (((ha 3 2).mul (hv 4 0)).sub ((ha 3 0).mul (hv 4 2)))).add (((hv 0 2).mul (hp 3 0)).sub ((hv 0 0).mul (hp 3 2)))).sub (((hv 3 2).mul (hp 0 0)).sub ((hv 3 0).mul (hp 0 2))))
  change deriv (fun s => ((((((A (Function.update z j s) 1 2 * v (Function.update z j s) 2 0) - (A (Function.update z j s) 1 0 * v (Function.update z j s) 2 2)) - ((A (Function.update z j s) 2 2 * v (Function.update z j s) 1 0) - (A (Function.update z j s) 2 0 * v (Function.update z j s) 1 2))) - ((v (Function.update z j s) 5 2 * P (Function.update z j s) 2 0) - (v (Function.update z j s) 5 0 * P (Function.update z j s) 2 2))) - ((P (Function.update z j s) 1 2 * v (Function.update z j s) 6 0) - (P (Function.update z j s) 1 0 * v (Function.update z j s) 6 2))) + (((((A (Function.update z j s) 0 2 * v (Function.update z j s) 7 0) - (A (Function.update z j s) 0 0 * v (Function.update z j s) 7 2)) - ((A (Function.update z j s) 3 2 * v (Function.update z j s) 4 0) - (A (Function.update z j s) 3 0 * v (Function.update z j s) 4 2))) + ((v (Function.update z j s) 0 2 * P (Function.update z j s) 3 0) - (v (Function.update z j s) 0 0 * P (Function.update z j s) 3 2))) - ((v (Function.update z j s) 3 2 * P (Function.update z j s) 0 0) - (v (Function.update z j s) 3 0 * P (Function.update z j s) 0 2))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring

set_option maxHeartbeats 600000 in
theorem scalar_7_2 (A P : SpatialPoint → Fields) (v : SpatialPoint → RV) :
    (fun q => pot (A q) (P q) (v q) 7 2) =
      (fun q => ((((((A q 1 0 * v q 2 1) - (A q 1 1 * v q 2 0)) - ((A q 2 0 * v q 1 1) - (A q 2 1 * v q 1 0))) - ((v q 5 0 * P q 2 1) - (v q 5 1 * P q 2 0))) - ((P q 1 0 * v q 6 1) - (P q 1 1 * v q 6 0))) + (((((A q 0 0 * v q 7 1) - (A q 0 1 * v q 7 0)) - ((A q 3 0 * v q 4 1) - (A q 3 1 * v q 4 0))) + ((v q 0 0 * P q 3 1) - (v q 0 1 * P q 3 0))) - ((v q 3 0 * P q 0 1) - (v q 3 1 * P q 0 0))))) := by
  funext q
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3] <;> ring

set_option maxHeartbeats 600000 in
theorem derivative_7_2
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z 7 2 =
      (pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z)) 7 2 := by
  have ha (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => A q i c) j z (hA i c)
  have hp (i : Fin 4) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => P q i c) j z (hP i c)
  have hv (i : Fin 8) (c : Fin 3) :=
    coordinate_hasDerivAt (fun q => v q i c) j z (hv i c)
  change spatialCoordDeriv (fun q => pot (A q) (P q) (v q) 7 2) z j = _
  rw [scalar_7_2]
  have hd := ((((((ha 1 0).mul (hv 2 1)).sub ((ha 1 1).mul (hv 2 0))).sub (((ha 2 0).mul (hv 1 1)).sub ((ha 2 1).mul (hv 1 0)))).sub (((hv 5 0).mul (hp 2 1)).sub ((hv 5 1).mul (hp 2 0)))).sub (((hp 1 0).mul (hv 6 1)).sub ((hp 1 1).mul (hv 6 0)))).add ((((((ha 0 0).mul (hv 7 1)).sub ((ha 0 1).mul (hv 7 0))).sub (((ha 3 0).mul (hv 4 1)).sub ((ha 3 1).mul (hv 4 0)))).add (((hv 0 0).mul (hp 3 1)).sub ((hv 0 1).mul (hp 3 0)))).sub (((hv 3 0).mul (hp 0 1)).sub ((hv 3 1).mul (hp 0 0))))
  change deriv (fun s => ((((((A (Function.update z j s) 1 0 * v (Function.update z j s) 2 1) - (A (Function.update z j s) 1 1 * v (Function.update z j s) 2 0)) - ((A (Function.update z j s) 2 0 * v (Function.update z j s) 1 1) - (A (Function.update z j s) 2 1 * v (Function.update z j s) 1 0))) - ((v (Function.update z j s) 5 0 * P (Function.update z j s) 2 1) - (v (Function.update z j s) 5 1 * P (Function.update z j s) 2 0))) - ((P (Function.update z j s) 1 0 * v (Function.update z j s) 6 1) - (P (Function.update z j s) 1 1 * v (Function.update z j s) 6 0))) + (((((A (Function.update z j s) 0 0 * v (Function.update z j s) 7 1) - (A (Function.update z j s) 0 1 * v (Function.update z j s) 7 0)) - ((A (Function.update z j s) 3 0 * v (Function.update z j s) 4 1) - (A (Function.update z j s) 3 1 * v (Function.update z j s) 4 0))) + ((v (Function.update z j s) 0 0 * P (Function.update z j s) 3 1) - (v (Function.update z j s) 0 1 * P (Function.update z j s) 3 0))) - ((v (Function.update z j s) 3 0 * P (Function.update z j s) 0 1) - (v (Function.update z j s) 3 1 * P (Function.update z j s) 0 0))))) (z j) = _
  rw [hd.deriv]
  simp only [Function.update_eq_self]
  simp [pot, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC,
    linearB, linearG, gaugeS, cov, hodge, bracket,
    Matrix.vecHead, Matrix.vecTail,
    KerRealFirstOrderCompletion872.index_a3, KerRealFirstOrderCompletion872.index_b3, coeffD, rowD] <;> ring
theorem potential_coordinate_leibniz
    (A P : SpatialPoint → Fields) (v : SpatialPoint → RV)
    (j : Fin 3) (z : SpatialPoint)
    (hA : ∀ i k, DifferentiableAt ℝ (fun q => A q i k) z)
    (hP : ∀ i k, DifferentiableAt ℝ (fun q => P q i k) z)
    (hv : ∀ r k, DifferentiableAt ℝ (fun q => v q r k) z) :
    rowD (fun q => pot (A q) (P q) (v q)) j z =
      pot (coeffD A j z) (coeffD P j z) (v z) +
        pot (A z) (P z) (rowD v j z) := by
  funext r k
  fin_cases r <;> fin_cases k
  · exact derivative_0_0 A P v j z hA hP hv
  · exact derivative_0_1 A P v j z hA hP hv
  · exact derivative_0_2 A P v j z hA hP hv
  · exact derivative_1_0 A P v j z hA hP hv
  · exact derivative_1_1 A P v j z hA hP hv
  · exact derivative_1_2 A P v j z hA hP hv
  · exact derivative_2_0 A P v j z hA hP hv
  · exact derivative_2_1 A P v j z hA hP hv
  · exact derivative_2_2 A P v j z hA hP hv
  · exact derivative_3_0 A P v j z hA hP hv
  · exact derivative_3_1 A P v j z hA hP hv
  · exact derivative_3_2 A P v j z hA hP hv
  · exact derivative_4_0 A P v j z hA hP hv
  · exact derivative_4_1 A P v j z hA hP hv
  · exact derivative_4_2 A P v j z hA hP hv
  · exact derivative_5_0 A P v j z hA hP hv
  · exact derivative_5_1 A P v j z hA hP hv
  · exact derivative_5_2 A P v j z hA hP hv
  · exact derivative_6_0 A P v j z hA hP hv
  · exact derivative_6_1 A P v j z hA hP hv
  · exact derivative_6_2 A P v j z hA hP hv
  · exact derivative_7_0 A P v j z hA hP hv
  · exact derivative_7_1 A P v j z hA hP hv
  · exact derivative_7_2 A P v j z hA hP hv


theorem original_potential_coordinate_leibniz
    (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (j : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    rowD (fun q => pot (connectionAt d q) (higgsAt d q) (rowsOf (f q))) j z =
      pot (coeffD (connectionAt d) j z) (coeffD (higgsAt d) j z) (rowsOf (f z)) +
        pot (connectionAt d z) (higgsAt d z)
          (rowD (fun q => rowsOf (f q)) j z) := by
  have ho : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)
  apply potential_coordinate_leibniz
  · intro i k
    exact ((KerRealA1SmoothPotential846.backgroundA_smooth d hs.1 i k).contDiffAt
      (ho.mem_nhds hz)).differentiableAt (by simp)
  · intro i k
    exact ((KerRealA1SmoothPotential846.backgroundP_smooth d hs.1 i k).contDiffAt
      (ho.mem_nhds hz)).differentiableAt (by simp)
  · intro r k
    have hff := hf.contDiffAt (ho.mem_nhds hz)
    have hc := (contDiffAt_piLp (2 : ENNReal)).mp hff
    unfold rowsOf
    split_ifs <;> exact (hc _).differentiableAt (by simp)



end KerRealPotentialLeibniz874
