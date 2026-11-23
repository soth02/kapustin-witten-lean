import KerRealFirstOrderSelectors870
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWRegularityImports KWE3HExt146 KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction KWOperatorConjugation KWPrincipalSymbol
open scoped ContDiff
namespace KerRealFirstOrderCompletion872
open KerRealFirstOrderDictionary870

theorem spatialJets_axis0 (w : Fin 3 → RV) (b : Fin 2) (i : Fin 4) (k : Fin 3) :
    spatialJets w b 0 i k = 0 := rfl

theorem spatialJets_axis1 (w : Fin 3 → RV) (b : Fin 2) (i : Fin 4) (k : Fin 3) :
    spatialJets w b 1 i k = w 0 ⟨4*b.val+i.val, by omega⟩ k := rfl

theorem spatialJets_axis2 (w : Fin 3 → RV) (b : Fin 2) (i : Fin 4) (k : Fin 3) :
    spatialJets w b 2 i k = w 1 ⟨4*b.val+i.val, by omega⟩ k := rfl

theorem spatialJets_axis3 (w : Fin 3 → RV) (b : Fin 2) (i : Fin 4) (k : Fin 3) :
    spatialJets w b 3 i k = w 2 ⟨4*b.val+i.val, by omega⟩ k := rfl

theorem index_a3 : (⟨(3 : Fin 4).val, by omega⟩ : Fin 8) = 3 := rfl

theorem index_b3 : (⟨4 + (3 : Fin 4).val, by omega⟩ : Fin 8) = 7 := rfl

theorem zero_bracket (v : Vec) : bracket 0 v = 0 := by
  funext k
  fin_cases k <;> simp [bracket]

theorem bracket_zero (v : Vec) : bracket v 0 = 0 := by
  funext k
  fin_cases k <;> simp [bracket]

theorem derivative_row7_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 7 k =
      w 0 2 k - w 1 1 k - w 2 4 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row7_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 7 k =
      w 0 2 k - w 1 1 k - w 2 4 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row7 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 7 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 7 k := by
  rw [derivative_row7_scalar, principal_sum_row7_scalar]

theorem derivative_row0_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 0 k =
      w 0 1 k + w 1 2 k + w 2 3 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row0_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 0 k =
      w 0 1 k + w 1 2 k + w 2 3 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row0 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 0 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 0 k := by
  rw [derivative_row0_scalar, principal_sum_row0_scalar]

theorem derivative_row1_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 1 k =
      -w 0 0 k + w 1 7 k - w 2 6 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row1_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 1 k =
      -w 0 0 k + w 1 7 k - w 2 6 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row1 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 1 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 1 k := by
  rw [derivative_row1_scalar, principal_sum_row1_scalar]

theorem derivative_row2_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 2 k =
      -w 1 0 k - w 0 7 k + w 2 5 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row2_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 2 k =
      -w 1 0 k - w 0 7 k + w 2 5 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row2 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 2 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 2 k := by
  rw [derivative_row2_scalar, principal_sum_row2_scalar]

theorem derivative_row3_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 3 k =
      -w 2 0 k + w 0 6 k - w 1 5 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row3_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 3 k =
      -w 2 0 k + w 0 6 k - w 1 5 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row3 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 3 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 3 k := by
  rw [derivative_row3_scalar, principal_sum_row3_scalar]

theorem derivative_row4_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 4 k =
      w 0 5 k + w 1 6 k + w 2 7 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row4_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 4 k =
      w 0 5 k + w 1 6 k + w 2 7 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row4 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 4 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 4 k := by
  rw [derivative_row4_scalar, principal_sum_row4_scalar]

theorem derivative_row5_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 5 k =
      w 1 3 k - w 2 2 k - w 0 4 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row5_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 5 k =
      w 1 3 k - w 2 2 k - w 0 4 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row5 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 5 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 5 k := by
  rw [derivative_row5_scalar, principal_sum_row5_scalar]

theorem derivative_row6_scalar (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 6 k =
      -w 0 3 k + w 2 1 k - w 1 4 k := by
  simp [KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem principal_sum_row6_scalar (w : Fin 3 → RV) (k : Fin 3) :
    ((∑ j : Fin 3, principal j (w j)) : RV) 6 k =
      -w 0 3 k + w 2 1 k - w 1 4 k := by
  simp [principal, Fin.sum_univ_succ, KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, zero_bracket, bracket_zero,
    spatialJets_axis0, spatialJets_axis1, spatialJets_axis2, spatialJets_axis3,
    Matrix.vecHead, Matrix.vecTail, index_a3, index_b3] <;> norm_num <;> ring

theorem derivative_row6 (w : Fin 3 → RV) (k : Fin 3) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) 6 k =
      ((∑ j : Fin 3, principal j (w j)) : RV) 6 k := by
  rw [derivative_row6_scalar, principal_sum_row6_scalar]

theorem derivative_dictionary (w : Fin 3 → RV) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (spatialJets w 0) (spatialJets w 1)) =
      (∑ j : Fin 3, principal j (w j)) := by
  funext r k
  fin_cases r
  · exact derivative_row0 w k
  · exact derivative_row1 w k
  · exact derivative_row2 w k
  · exact derivative_row3 w k
  · exact derivative_row4 w k
  · exact derivative_row5 w k
  · exact derivative_row6 w k
  · exact derivative_row7 w k

theorem normalize_add (u v : RV) :
    KWA3StaticTimeSplit.normalize (u + v) =
      KWA3StaticTimeSplit.normalize u + KWA3StaticTimeSplit.normalize v := by
  funext r k
  fin_cases r <;> simp [KWA3StaticTimeSplit.normalize] <;> ring

theorem finite_dictionary (A P : Fields) (v : RV) (w : Fin 3 → RV) :
    KWA3StaticTimeSplit.normalize (orderedRows A P
      (fun i => v ⟨i.val, by omega⟩) (fun i => v ⟨4+i.val, by omega⟩)
      (spatialJets w 0) (spatialJets w 1)) =
      (∑ j : Fin 3, principal j (w j)) + pot A P v := by
  rw [rows_derivative_split, normalize_add, derivative_dictionary]
  exact add_comm _ _

theorem actual_first_order_dictionary
    (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (f : KWJoinObjects796.Field)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    rowsOf (literalH d f z) =
      (∑ j : Fin 3, principal j (rowD (fun q => rowsOf (f q)) j z)) +
        pot (connectionAt d z) (higgsAt d z) (rowsOf (f z)) := by
  rw [literal_rows]
  have hv := decoded_values f z
  have ha := congrArg Prod.fst hv
  have hb := congrArg Prod.snd hv
  dsimp only at ha hb
  rw [ha, hb]
  have hja := decoded_jets f z 0
  have hjb := decoded_jets f z 1
  simp only [ite_true, ite_false, one_ne_zero] at hja hjb
  rw [hja, hjb]
  exact finite_dictionary _ _ _ _

end KerRealFirstOrderCompletion872
