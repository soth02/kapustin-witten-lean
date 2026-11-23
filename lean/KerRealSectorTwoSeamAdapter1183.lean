import KerRealEvenSixSymbolGram1179
import KerRealAbstractCliffordAlgebra1178
import KerRealAbstractCliffordDerivative1178

/-!
# Sector-2 R2b seam adapter (1183)

The accepted literal sector-2 normal form (1177, on `SpatialPoint` with `spatialCoordDeriv`) is
re-expressed on the R1 carriers (1178, on `Z` with `coordDeriv`):

* (S1) `cliffordRel_alpha2_1183` : `CliffordRel alpha2` (cast of the accepted `alpha2_gram1179`);
* (S2) `hpt_eq_principalA_1183`, `hpt_zero_iff_principalA_1183` :
  `reindex24 Hpt = principalA alpha2 (F2 f) x + V2 d x (F2 f x)`;
* (S3) `potential_opNorm_le_frobenius_1183` : `‖V2 d x‖ ≤ √(∑ bk, ∑ k, (potentialMatrix2 d (zOf x) bk k)^2)`.

Carrier identification: `SpatialPoint` and `Z` are both reducibly `Fin 3 → ℝ`, and `spatialCoordDeriv`
and `coordDeriv` have the same body, so `zOf` is the identity and `coordDeriv_zOf_1183` is `rfl`.
-/

set_option autoImplicit false
noncomputable section

namespace KerRealSectorTwoSeamAdapter1183
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWE3HExt146 KWTargetApproximation

/-- The literal alpha of Gram (R): the reindexed constant sector-2 symbol. -/
noncomputable def alpha2 : Fin 3 → (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :=
  fun k => (KerRealEvenSixSymbolGram1179.reindex24.toContinuousLinearEquiv :
      KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24)).comp
    (KerRealEvenSixNormalForm1177.symbol2 k)

/-- The canonical coordinate identification `Z → SpatialPoint` (both are `Fin 3 → ℝ`). -/
noncomputable def zOf (x : KerRealE1SymbolBridge924.Z) : SpatialPoint := x

theorem zOf_apply_1183 (x : KerRealE1SymbolBridge924.Z) (j : Fin 3) : zOf x j = x j := rfl

/-- The six sector-2 coordinates as a field on the R1 carrier `Z`. -/
noncomputable def F2 (f : Field) : KerRealE1SymbolBridge924.Z → EuclideanSpace ℝ (Fin 6) :=
  fun x => KerRealEvenSixNormalForm1177.coeff2 f (zOf x)

/-- The reindexed sector-2 potential on the R1 carrier `Z`. -/
noncomputable def V2 (d : Data) :
    KerRealE1SymbolBridge924.Z → (EuclideanSpace ℝ (Fin 6) →L[ℝ] EuclideanSpace ℝ (Fin 24)) :=
  fun x => (KerRealEvenSixSymbolGram1179.reindex24.toContinuousLinearEquiv :
      KerRealEvenSixNormalForm1177.O24 →L[ℝ] EuclideanSpace ℝ (Fin 24)).comp
    (KerRealEvenSixNormalForm1177.potential2 d (zOf x))

/-- Carrier identification: the 924 coordinate derivative on `Z` is the static-slice
coordinate derivative on `SpatialPoint` through `zOf`. -/
theorem coordDeriv_zOf_1183 (b : SpatialPoint → ℝ) (x : KerRealE1SymbolBridge924.Z) (j : Fin 3) :
    KerRealE1SymbolBridge924.coordDeriv (b ∘ zOf) x j = spatialCoordDeriv b (zOf x) j := rfl

/-- (S1) The left Clifford relation for `alpha2`, in the 1178 library spelling. -/
theorem cliffordRel_alpha2_1183 : KerRealAbstractCliffordAlgebra1178.CliffordRel alpha2 :=
  KerRealEvenSixSymbolGram1179.alpha2_gram1179

/-- The R1 derivative vector of `F2 f` is the 1177 derivative vector of `coeff2 f`. -/
theorem dvecN_F2_1183 (f : Field) (x : KerRealE1SymbolBridge924.Z) (j : Fin 3) :
    KerRealAbstractCliffordDerivative1178.dvecN (F2 f) x j =
      (WithLp.equiv 2 _).symm (fun k : Fin 6 =>
        spatialCoordDeriv (fun w => KerRealEvenSixNormalForm1177.coeff2 f w k) (zOf x) j) := rfl

/-- (S2) The literal sector-2 `Hpt`, reindexed, is `principalA alpha2 + V2` on the R1 carriers. -/
theorem hpt_eq_principalA_1183 (d : Data) (f : Field) (x : KerRealE1SymbolBridge924.Z) :
    KerRealEvenSixSymbolGram1179.reindex24
        ((WithLp.equiv 2 _).symm (KWE3HExt146.Hpt d (KWSequential713.decode
          (KWJoinObjects796.proj 2 f)) (zOf x))) =
      KerRealAbstractCliffordDerivative1178.principalA alpha2 (F2 f) x + V2 d x (F2 f x) := by
  have h : ((WithLp.equiv 2 _).symm (KWE3HExt146.Hpt d (KWSequential713.decode
        (KWJoinObjects796.proj 2 f)) (zOf x)) : KerRealEvenSixNormalForm1177.O24) =
      KerRealEvenSixNormalForm1177.principal2 (KerRealEvenSixNormalForm1177.coeff2 f) (zOf x) +
        KerRealEvenSixNormalForm1177.potential2 d (zOf x)
          (KerRealEvenSixNormalForm1177.coeff2 f (zOf x)) :=
    KerRealEvenSixNormalForm1177.hpt_eq_normalForm2 d f (zOf x)
  rw [h, map_add]
  -- both summands now agree by unfolding (`congr 1` closes them with `rfl`)
  congr 1

/-- (S2, zero set) `Hpt` vanishes iff the R1 operator does. -/
theorem hpt_zero_iff_principalA_1183 (d : Data) (f : Field) (x : KerRealE1SymbolBridge924.Z) :
    KWE3HExt146.Hpt d (decode (proj 2 f)) (zOf x) = 0 ↔
      KerRealAbstractCliffordDerivative1178.principalA alpha2 (F2 f) x + V2 d x (F2 f x) = 0 := by
  have key : ∀ v : KerRealEvenSixNormalForm1177.O24,
      KerRealEvenSixSymbolGram1179.reindex24 v = 0 ↔ v = 0 :=
    fun v => EmbeddingLike.map_eq_zero_iff
  rw [← hpt_eq_principalA_1183]
  exact (key _).symm

/-- Pointwise Frobenius bound for `toEuclideanLin` (Cauchy–Schwarz row by row). -/
theorem norm_toEuclideanLin_apply_le_1183 {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin M v‖ ≤ Real.sqrt (∑ i, ∑ k, (M i k) ^ 2) * ‖v‖ := by
  have hF : 0 ≤ ∑ i, ∑ k, (M i k) ^ 2 :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg (M i k)))
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul hF, Finset.sum_mul]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [Real.norm_eq_abs, sq_abs]
  show (∑ k, M i k * v k) ^ 2 ≤ (∑ k, M i k ^ 2) * ∑ k, v k ^ 2
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => M i k) (fun k => v k)

/-- Operator norm of an isometry composed with `toEuclideanLin M` is at most the Frobenius norm. -/
theorem opNorm_isometry_comp_le_frobenius_1183 {m n G : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : EuclideanSpace ℝ m ≃ₗᵢ[ℝ] G) (M : Matrix m n ℝ) :
    ‖(e.toContinuousLinearEquiv : EuclideanSpace ℝ m →L[ℝ] G).comp
        (Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤
      Real.sqrt (∑ i, ∑ k, (M i k) ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun v => ?_)
  have h1 : ((e.toContinuousLinearEquiv : EuclideanSpace ℝ m →L[ℝ] G).comp
      (Matrix.toEuclideanLin M).toContinuousLinearMap) v = e (Matrix.toEuclideanLin M v) := rfl
  rw [h1, LinearIsometryEquiv.norm_map]
  exact norm_toEuclideanLin_apply_le_1183 M v

/-- (S3) The reindexed sector-2 potential has operator norm at most its Frobenius norm. -/
theorem potential_opNorm_le_frobenius_1183 (d : Data) (x : KerRealE1SymbolBridge924.Z) :
    ‖V2 d x‖ ≤ Real.sqrt (∑ bk, ∑ k,
      (KerRealEvenSixNormalForm1177.potentialMatrix2 d (zOf x) bk k) ^ 2) :=
  opNorm_isometry_comp_le_frobenius_1183 KerRealEvenSixSymbolGram1179.reindex24
    (KerRealEvenSixNormalForm1177.potentialMatrix2 d (zOf x))

end KerRealSectorTwoSeamAdapter1183
