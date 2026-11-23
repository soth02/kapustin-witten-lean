import KerRealStep5RowA1LiteralSystemSmoothValue792
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

set_option autoImplicit false
noncomputable section
namespace KerRealStep5RowA1SymbolBijective805
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWSequential713 KWE3JetCarrier121 KWRegularityImports KWA3OutputL2
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWA3StaticTimeSplit KWE3JetRows168 KWE3BoundOnRows176 KWE3HExt146
open KerRealStep5RowA1SmoothRepRegularize789
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology
open scoped Matrix

/-- The eight field slots, in the literal principal-symbol input order. -/
noncomputable def eight (u : FieldValue) : Fin 8 → Vec :=
  ![fun k => u (0,0,k), fun k => u (0,1,k), fun k => u (0,2,k), fun k => u (0,3,k),
    fun k => u (1,0,k), fun k => u (1,1,k), fun k => u (1,2,k), fun k => u (1,3,k)]

theorem connection_adapter (j : Fin 3) (u : FieldValue) :
    connectionJets j.succ (eight u) =
      KerRealStep5RowA1LiteralSystemSmoothValue792.axisJet j 0 u := by
  ext axis i k
  by_cases ha : axis = j.succ
  all_goals fin_cases i <;> simp [connectionJets, eight, ha,
    KerRealStep5RowA1LiteralSystemSmoothValue792.axisJet]

theorem higgs_adapter (j : Fin 3) (u : FieldValue) :
    higgsJets j.succ (eight u) =
      KerRealStep5RowA1LiteralSystemSmoothValue792.axisJet j 1 u := by
  ext axis i k
  by_cases ha : axis = j.succ
  all_goals fin_cases i <;> simp [higgsJets, eight, ha,
    KerRealStep5RowA1LiteralSystemSmoothValue792.axisJet]

theorem colour_adapter (j : Fin 3) (u : FieldValue) (r : Fin 8) (k : Fin 3) :
    KerRealStep5RowA1LiteralSystemSmoothValue792.A j u (r,k) =
      normalize (fun r k => ∑ c : Fin 8, symbol j.succ r c * eight u c k) r k := by
  rw [KerRealStep5RowA1LiteralSystemSmoothValue792.A_apply]
  change normalize (orderedRows 0 0 0 0 _ _) r k = _
  have h : (fun r k => ∑ c : Fin 8, symbol j.succ r c * eight u c k) =
      orderedRows 0 0 0 0
        (KerRealStep5RowA1LiteralSystemSmoothValue792.axisJet j 0 u)
        (KerRealStep5RowA1LiteralSystemSmoothValue792.axisJet j 1 u) := by
    funext r k
    rw [symbol_matches_rows, connection_adapter, higgs_adapter]
  rw [h]

theorem colour_adapter_axis_zero (u : FieldValue) (r : Fin 8) (k : Fin 3) :
    KerRealStep5RowA1LiteralSystemSmoothValue792.A 0 u (r,k) =
      normalize (fun r k => ∑ c : Fin 8, symbol 1 r c * eight u c k) r k :=
  colour_adapter 0 u r k

/-- Every input coordinate occurs, including both terminal field slots. -/
theorem eight_slot (u : FieldValue) (s : Fin 2) (i : Fin 4) (k : Fin 3) :
    eight u (if s = 0 then Fin.castAdd 4 i else Fin.natAdd 4 i) k = u (s,i,k) := by
  fin_cases s <;> fin_cases i <;> rfl

theorem eight_injective : Function.Injective eight := by
  intro u v h
  ext ⟨s,i,k⟩
  rw [← eight_slot u s i k, ← eight_slot v s i k, h]

/-- Raw spatial symbol, before the fixed signed output permutation. -/
noncomputable def spatialMatrix (ξ : SpatialPoint) : Matrix (Fin 8) (Fin 8) ℝ :=
  ξ 0 • symbol 1 + ξ 1 • symbol 2 + ξ 2 • symbol 3

/-- The Gram identity uses only the six supplied Clifford relations. -/
theorem spatialMatrix_gram (ξ : SpatialPoint) :
    (spatialMatrix ξ).transpose * spatialMatrix ξ =
      (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) • (1 : Matrix (Fin 8) (Fin 8) ℝ) := by
  ext r c
  have h11 := congrFun (congrFun (transpose_clifford 1 1) r) c
  have h22 := congrFun (congrFun (transpose_clifford 2 2) r) c
  have h33 := congrFun (congrFun (transpose_clifford 3 3) r) c
  have h12 := congrFun (congrFun (transpose_clifford 1 2) r) c
  have h13 := congrFun (congrFun (transpose_clifford 1 3) r) c
  have h23 := congrFun (congrFun (transpose_clifford 2 3) r) c
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.zero_apply, ite_true, show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
    ite_false] at h11 h22 h33 h12 h13 h23
  simp only [spatialMatrix, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination (ξ 0 ^ 2 / 2) * h11 + (ξ 1 ^ 2 / 2) * h22 +
    (ξ 2 ^ 2 / 2) * h33 + (ξ 0 * ξ 1) * h12 +
    (ξ 0 * ξ 2) * h13 + (ξ 1 * ξ 2) * h23

theorem spatial_square_ne_zero (ξ : SpatialPoint) (hξ : ξ ≠ 0) :
    ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 ≠ 0 := by
  intro h
  have h0 : ξ 0 = 0 := by
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  have h1 : ξ 1 = 0 := by
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  have h2 : ξ 2 = 0 := by
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]
  apply hξ
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem spatialMatrix_kernel (ξ : SpatialPoint) (hξ : ξ ≠ 0) (v : Fin 8 → ℝ)
    (hv : spatialMatrix ξ *ᵥ v = 0) : v = 0 := by
  have h := congrArg (fun w => (spatialMatrix ξ).transpose *ᵥ w) hv
  dsimp only at h
  rw [Matrix.mulVec_mulVec, spatialMatrix_gram, Matrix.smul_mulVec_assoc,
    Matrix.one_mulVec, Matrix.mulVec_zero] at h
  ext c
  have hc := congrFun h c
  change (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) * v c = 0 at hc
  exact (mul_eq_zero.mp hc).resolve_left (spatial_square_ne_zero ξ hξ)

/-- Transport the raw spatial matrix through the literal signed normalization and packing. -/
theorem packed_symbol (ξ : SpatialPoint) (u : FieldValue) :
    (∑ j : Fin 3, ξ j • KerRealStep5RowA1LiteralSystemSmoothValue792.A j u) =
      pack (normalize (fun r k => (spatialMatrix ξ *ᵥ fun c => eight u c k) r)) := by
  let R : Fin 4 → KWAlignedAugmentedSource.Value :=
    fun axis r k => ∑ c : Fin 8, symbol axis r c * eight u c k
  have hA (j : Fin 3) : KerRealStep5RowA1LiteralSystemSmoothValue792.A j u =
      pack (normalize (R j.succ)) := by
    ext ⟨r,k⟩
    exact colour_adapter j u r k
  have hm : (fun r k => (spatialMatrix ξ *ᵥ fun c => eight u c k) r) =
      ξ 0 • R 1 + ξ 1 • R 2 + ξ 2 • R 3 := by
    funext r k
    simp only [spatialMatrix, Matrix.add_mulVec, Matrix.smul_mulVec_assoc,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [hm, KWE3HExt146.normalize_add, KWE3HExt146.normalize_add]
  simp only [KWE3HExt146.normalize_smul, KWE3HExt146.pack_add, KWE3HExt146.pack_smul]
  simp [Fin.sum_univ_succ, hA, add_assoc]

theorem normalize_zero_forces (v : KWAlignedAugmentedSource.Value)
    (h : normalize v = 0) : v = 0 := by
  have hn := normalize_pack_norm v
  have hp : pack (normalize v) = 0 := by rw [h]; rfl
  rw [hp, norm_zero] at hn
  have hv : pack v = 0 := norm_eq_zero.mp hn.symm
  funext r k
  exact congrArg (fun w : OutputValue => w (r,k)) hv

theorem literal_symbol_kernel (ξ : SpatialPoint) (hξ : ξ ≠ 0) (u : FieldValue)
    (hu : (∑ j : Fin 3, ξ j • KerRealStep5RowA1LiteralSystemSmoothValue792.A j u) = 0) :
    u = 0 := by
  have hp := (packed_symbol ξ u).symm.trans hu
  have hn : normalize (fun r k => (spatialMatrix ξ *ᵥ fun c => eight u c k) r) = 0 := by
    funext r k
    exact congrArg (fun w : OutputValue => w (r,k)) hp
  have hr := normalize_zero_forces _ hn
  have hv (k : Fin 3) : (fun c => eight u c k) = 0 := by
    apply spatialMatrix_kernel ξ hξ
    funext r
    exact congrArg (fun w : KWAlignedAugmentedSource.Value => w r k) hr
  ext ⟨s,i,k⟩
  change u (s,i,k) = 0
  rw [← eight_slot u s i k]
  exact congrFun (hv k) _

-- The hA binder of KerRealStep5RowA1SmoothRepRegularize789.smooth_value_of_system, at A := the literal 792 A.
theorem literal_symbol_bijective :
    ∀ ξ : SpatialPoint, ξ ≠ 0 → Function.Bijective
      (fun u : FieldValue => ∑ j : Fin 3, ξ j • KerRealStep5RowA1LiteralSystemSmoothValue792.A j u) := by
  intro ξ hξ
  let L : FieldValue →ₗ[ℝ] OutputValue :=
    (∑ j : Fin 3, ξ j • KerRealStep5RowA1LiteralSystemSmoothValue792.A j).toLinearMap
  have hL (u : FieldValue) : L u =
      ∑ j : Fin 3, ξ j • KerRealStep5RowA1LiteralSystemSmoothValue792.A j u := by
    simp [L]
  have hi : Function.Injective L := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun u hu => literal_symbol_kernel ξ hξ u ((hL u).symm.trans hu)))
  have hd : Module.finrank ℝ FieldValue = Module.finrank ℝ OutputValue := by
    simp [FieldValue, OutputValue, Slot, finrank_euclideanSpace]
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  have he : (fun u : FieldValue => ∑ j : Fin 3,
      ξ j • KerRealStep5RowA1LiteralSystemSmoothValue792.A j u) = (fun u => L u) := by
    funext u
    exact (hL u).symm
  rw [he]
  exact ⟨hi, hs⟩

end KerRealStep5RowA1SymbolBijective805
