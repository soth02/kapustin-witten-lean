import Consumer345
import Consumer330
import Integrability312

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace ContDiff
namespace KWCorePairing349
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx608 KWHx612
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWA3StaticSlices KWPairPrincipal314 KWA3TransverseSymmetry

private theorem bracket_zero_left (v : Vec) : bracket 0 v = 0 := by
  ext k
  fin_cases k <;> simp [bracket]

private theorem bracket_zero_right (v : Vec) : bracket v 0 = 0 := by
  ext k
  fin_cases k <;> simp [bracket]

private theorem connectionJets_fieldValue (axis : Fin 4) (a b : Fields) :
    connectionJets axis (fieldValue a b) = fun i j => if i = axis then a j else 0 := by
  funext i j
  change (if i = axis then connectionValue (fieldValue a b) j else 0) = _
  rw [connection_fieldValue]

private theorem higgsJets_fieldValue (axis : Fin 4) (a b : Fields) :
    higgsJets axis (fieldValue a b) = fun i j => if i = axis then b j else 0 := by
  funext i j
  change (if i = axis then higgsValue (fieldValue a b) j else 0) = _
  rw [higgs_fieldValue]


/-- Reduce the literal successor before any row expansion. -/
theorem sliceJets_succ (a : SliceField) (x : SpatialPoint)
    (j : Fin 3) (i : Fin 4) (k : Fin 3) :
    sliceJets a x j.succ i k = spatialCoordDeriv (fun q => a q i k) x j := by
  change (Fin.cases (motive := fun _ : Fin 4 => Fin 4 → Fin 3 → ℝ) (fun _ _ => (0 : ℝ))
    (fun l i k => spatialCoordDeriv (fun q => a q i k) x l) j.succ) i k = _
  simp only [Fin.cases_succ]

theorem sliceJets_zero (a : SliceField) (x : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets a x 0 i k = 0 := rfl

theorem sliceJets_one (a : SliceField) (x : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets a x 1 i k = spatialCoordDeriv (fun q => a q i k) x 0 :=
  sliceJets_succ a x 0 i k

theorem sliceJets_two (a : SliceField) (x : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets a x 2 i k = spatialCoordDeriv (fun q => a q i k) x 1 :=
  sliceJets_succ a x 1 i k

theorem sliceJets_three (a : SliceField) (x : SpatialPoint) (i : Fin 4) (k : Fin 3) :
    sliceJets a x 3 i k = spatialCoordDeriv (fun q => a q i k) x 2 :=
  sliceJets_succ a x 2 i k

private theorem jets_split_row0 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 0 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 0 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem jets_split_row1 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 1 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 1 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem jets_split_row2 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 2 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 2 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem jets_split_row3 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 3 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 3 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem jets_split_row4 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 4 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 4 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem jets_split_row5 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 5 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 5 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem jets_split_row6 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 6 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 6 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

private theorem jets_split_row7 (a b : SliceField) (x : SpatialPoint) (k : Fin 3) :
    (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x))) 7 k =
    (∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j))))) 7 k := by
    simp [KWA3StaticTimeSplit.normalize, orderedRows, sliceJets_zero, sliceJets_one, sliceJets_two, sliceJets_three,
      connectionJets_fieldValue, higgsJets_fieldValue, linearQ, linearC, linearB,
      linearG, gaugeS, cov, hodge, bracket_zero_left, bracket_zero_right,
      Fin.sum_univ_succ, Matrix.vecHead, Matrix.vecTail] <;> ring

theorem jets_split (a b : SliceField) (x : SpatialPoint) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x)) =
    ∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))
      (higgsJets j.succ (fieldValue
        (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
        (fun i k => spatialCoordDeriv (fun q => b q i k) x j)))) := by
  ext r k
  fin_cases r
  · exact jets_split_row0 a b x k
  · exact jets_split_row1 a b x k
  · exact jets_split_row2 a b x k
  · exact jets_split_row3 a b x k
  · exact jets_split_row4 a b x k
  · exact jets_split_row5 a b x k
  · exact jets_split_row6 a b x k
  · exact jets_split_row7 a b x k

theorem fieldValue_slots (z : Fin 8 → Vec) :
    fieldValue (connectionValue z) (higgsValue z) = z := by
  funext r k
  fin_cases r <;> rfl

theorem complexify_add (a b c e : Fin 8 → Vec) :
    complexify (a + b) (c + e) = complexify a c + complexify b e := by
  apply PiLp.ext
  intro rk
  simp [complexify, mul_add]
  ring

theorem complexify_sum (a b : Fin 3 → Fin 8 → Vec) :
    complexify (∑ j, a j) (∑ j, b j) = ∑ j, complexify (a j) (b j) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [complexify_add, complexify_add]

theorem real_lift_restrict (v : X3 → CValue) :
    restrictCorrection (liftReal603 v) 0 =
      (fun x => connectionValue (reSlots (v x)), fun x => higgsValue (reSlots (v x))) := rfl

theorem imag_lift_restrict (v : X3 → CValue) :
    restrictCorrection (liftImag603 v) 0 =
      (fun x => connectionValue (imSlots (v x)), fun x => higgsValue (imSlots (v x))) := rfl

theorem real_derivative_slots (j : Fin 3) (v : X3 → CValue) (x : X3) :
    fieldValue
      (fun i k => spatialCoordDeriv (fun q => connectionValue (reSlots (v q)) i k) x j)
      (fun i k => spatialCoordDeriv (fun q => higgsValue (reSlots (v q)) i k) x j) =
      reSlots (KWPrincipalIBP345.delta j v x) := by
  rw [KWPrincipalIBP345.delta, reSlots_complexify]
  funext r k
  fin_cases r <;> rfl

theorem imag_derivative_slots (j : Fin 3) (v : X3 → CValue) (x : X3) :
    fieldValue
      (fun i k => spatialCoordDeriv (fun q => connectionValue (imSlots (v q)) i k) x j)
      (fun i k => spatialCoordDeriv (fun q => higgsValue (imSlots (v q)) i k) x j) =
      imSlots (KWPrincipalIBP345.delta j v x) := by
  rw [KWPrincipalIBP345.delta, imSlots_complexify]
  funext r k
  fin_cases r <;> rfl

theorem action_decomposition (d : KWTargetApproximation.Data)
    (v : X3 → CValue) (x : X3) :
    action603 d v x = KWPairPotential330.potential d x (v x) +
      ∑ j : Fin 3, principal j (KWPrincipalIBP345.delta j v x) := by
  have ht : eT.symm (0,x) = insertTime 0 x := by
    ext i
    fin_cases i <;> rfl
  have ha : action603 d v x = complexify
      (KWA3StaticTimeSplit.transverseAt d (liftReal603 v) (eT.symm (0,x)))
      (KWA3StaticTimeSplit.transverseAt d (liftImag603 v) (eT.symm (0,x))) := rfl
  rw [ha, ht]
  rw [transverseAt_restrict, transverseAt_restrict,
    real_lift_restrict, imag_lift_restrict,
    actual_transverse_potential_split, actual_transverse_potential_split]
  simp only [fieldValue_slots]
  rw [complexify_add, jets_split, jets_split, complexify_sum]
  simp only [real_derivative_slots, imag_derivative_slots]
  rfl

end KWCorePairing349
