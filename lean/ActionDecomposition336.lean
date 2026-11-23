import Consumer330

/-! Literal derivative-array and action decomposition of `KWHx608.action603`.
Pure finite algebra: no integration, regularity, pairing or adjointness.
`KWA3StaticTimeSplit.normalize` is always written fully qualified. -/
set_option autoImplicit false
noncomputable section
namespace KWPair336
open KWSzaHtail258 KWSeamm280 KWHx608
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol
open KWA3StaticSlices KWPairPrincipal314

/-- Coordinate derivatives of the literal real and imaginary representatives
(body of Decomposition333:14-18). -/
noncomputable def delta (j : Fin 3) (v : X3 → CValue) (x : X3) : CValue :=
  complexify
    (fun r k => spatialCoordDeriv (fun q => (v q (r,k)).re) x j)
    (fun r k => spatialCoordDeriv (fun q => (v q (r,k)).im) x j)

private theorem bracket_zero_left (v : Vec) : bracket 0 v = 0 := by
  ext k; fin_cases k <;> simp [bracket]
private theorem bracket_zero_right (v : Vec) : bracket v 0 = 0 := by
  ext k; fin_cases k <;> simp [bracket]

private theorem hodge_add (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (B + B') i j = hodge B i j + hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel

private theorem linearC0 (da : Jets) (i j : Fin 4) :
    linearC 0 0 0 0 da i j = da i j - da j i := by
  simp [linearC, cov, bracket_zero_left, bracket_zero_right]

private theorem linearB0 (db : Jets) :
    linearB 0 0 0 0 db = fun i j => db i j - db j i := by
  funext i j
  simp [linearB, cov, bracket_zero_left, bracket_zero_right]

private theorem linearQ0_add (da db da' db' : Jets) (i j : Fin 4) :
    linearQ 0 0 0 0 (da + da') (db + db') i j =
      linearQ 0 0 0 0 da db i j + linearQ 0 0 0 0 da' db' i j := by
  have hB : (fun i j => (db + db') i j - (db + db') j i) =
      (fun i j => db i j - db j i) + (fun i j => db' i j - db' j i) := by
    funext i j
    simp only [Pi.add_apply]
    abel
  simp only [linearQ, linearC0, linearB0]
  rw [hB, hodge_add]
  simp only [Pi.add_apply]
  abel

private theorem linearG0_add (db db' : Jets) :
    linearG 0 0 0 0 (db + db') = linearG 0 0 0 0 db + linearG 0 0 0 0 db' := by
  simp only [linearG, cov, Pi.zero_apply, Pi.add_apply, bracket_zero_left]
  abel

private theorem gaugeS0_add (da da' : Jets) :
    gaugeS 0 0 0 0 (da + da') = gaugeS 0 0 0 0 da + gaugeS 0 0 0 0 da' := by
  simp only [gaugeS, cov, Pi.zero_apply, Pi.add_apply, bracket_zero_left]
  abel

/-- The derivative-only rows are additive in the derivative arrays. -/
theorem rows0_add (da db da' db' : Jets) :
    orderedRows 0 0 0 0 (da + da') (db + db') =
      orderedRows 0 0 0 0 da db + orderedRows 0 0 0 0 da' db' := by
  have hQ := linearQ0_add da db da' db'
  ext r : 1
  fin_cases r
  exacts [hQ 0 1, hQ 0 2, hQ 0 3, hQ 1 2, hQ 1 3, hQ 2 3,
    linearG0_add db db', gaugeS0_add da da']

theorem fieldValue_castAdd (A B : Fields) (i : Fin 4) :
    KWA3TransverseSymmetry.fieldValue A B (Fin.castAdd 4 i) = A i :=
  congrFun (KWA3TransverseSymmetry.connection_fieldValue A B) i

theorem fieldValue_natAdd (A B : Fields) (i : Fin 4) :
    KWA3TransverseSymmetry.fieldValue A B (Fin.natAdd 4 i) = B i :=
  congrFun (KWA3TransverseSymmetry.higgs_fieldValue A B) i

/-- Derivative values along axis `j` of a slice pair, as one eight-slot value. -/
noncomputable abbrev jetValue (a b : SliceField) (x : SpatialPoint) (j : Fin 3) : Fin 8 → Vec :=
  KWA3TransverseSymmetry.fieldValue
    (fun i k => spatialCoordDeriv (fun q => a q i k) x j)
    (fun i k => spatialCoordDeriv (fun q => b q i k) x j)

private theorem zero_ne_succ' (j : Fin 3) : ((0 : Fin 4) = j.succ) ↔ False :=
  ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩

theorem sliceJets_conn (a b : SliceField) (x : SpatialPoint) :
    sliceJets a x = ∑ j : Fin 3, connectionJets j.succ (jetValue a b x j) := by
  ext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [sliceJets, connectionJets, Finset.sum_apply, zero_ne_succ']
  · simp [sliceJets, connectionJets, Finset.sum_apply, ite_apply, Fin.succ_inj,
      fieldValue_castAdd]

theorem sliceJets_higgs (a b : SliceField) (x : SpatialPoint) :
    sliceJets b x = ∑ j : Fin 3, higgsJets j.succ (jetValue a b x j) := by
  ext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [sliceJets, higgsJets, Finset.sum_apply, zero_ne_succ']
  · simp [sliceJets, higgsJets, Finset.sum_apply, ite_apply, Fin.succ_inj]
    fin_cases i <;> rfl

/-- Derivative-array identity: the derivative-only normalized rows of an
arbitrary slice pair are the sum of the three j.succ principal rows. -/
theorem jets_split (a b : SliceField) (x : SpatialPoint) :
    KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (sliceJets a x) (sliceJets b x)) =
    ∑ j : Fin 3, KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
      (connectionJets j.succ (jetValue a b x j)) (higgsJets j.succ (jetValue a b x j))) := by
  rw [sliceJets_conn a b x, sliceJets_higgs a b x]
  simp only [Fin.sum_univ_three]
  rw [rows0_add, rows0_add, KWA3TransverseSymmetry.normalize_add,
    KWA3TransverseSymmetry.normalize_add]

/-- Literal real/imaginary slice fields of a raw complex field. -/
noncomputable abbrev reA (v : X3 → CValue) : SliceField := fun q i k => (v q (Fin.castAdd 4 i, k)).re
noncomputable abbrev reB (v : X3 → CValue) : SliceField := fun q i k => (v q (Fin.natAdd 4 i, k)).re
noncomputable abbrev imA (v : X3 → CValue) : SliceField := fun q i k => (v q (Fin.castAdd 4 i, k)).im
noncomputable abbrev imB (v : X3 → CValue) : SliceField := fun q i k => (v q (Fin.natAdd 4 i, k)).im

theorem restrict_liftReal (v : X3 → CValue) :
    restrictCorrection (liftReal603 v) 0 = (reA v, reB v) := rfl
theorem restrict_liftImag (v : X3 → CValue) :
    restrictCorrection (liftImag603 v) 0 = (imA v, imB v) := rfl

theorem eT_symm_zero (x : X3) : eT.symm (0, x) = insertTime 0 x := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [eT, insertTime, MeasurableEquiv.piFinSuccAbove_symm_apply]
  · simp [eT, insertTime, MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem action_eq (d : KWTargetApproximation.Data) (v : X3 → CValue) (x : X3) :
    action603 d v x = complexify (transverse d (reA v, reB v) x)
      (transverse d (imA v, imB v) x) := by
  have hR : KWA3StaticTimeSplit.transverseAt d (liftReal603 v) (eT.symm (0, x)) =
      transverse d (reA v, reB v) x := by
    rw [eT_symm_zero, transverseAt_restrict, restrict_liftReal]
  have hI : KWA3StaticTimeSplit.transverseAt d (liftImag603 v) (eT.symm (0, x)) =
      transverse d (imA v, imB v) x := by
    rw [eT_symm_zero, transverseAt_restrict, restrict_liftImag]
  unfold action603
  rw [hR, hI]
  rfl

theorem complexify_add (a a' b b' : Fin 8 → Vec) :
    complexify (a + a') (b + b') = complexify a b + complexify a' b' := by
  apply PiLp.ext
  intro rk
  simp only [complexify, PiLp.add_apply, Pi.add_apply, Complex.ofReal_add]
  ring

theorem complexify_sum (A B : Fin 3 → Fin 8 → Vec) :
    complexify (∑ j, A j) (∑ j, B j) = ∑ j, complexify (A j) (B j) := by
  simp only [Fin.sum_univ_three]
  rw [complexify_add, complexify_add]

theorem potential_eq (d : KWTargetApproximation.Data) (v : X3 → CValue) (x : X3) :
    complexify
      (KWA3TransverseSymmetry.potential d x
        (KWA3TransverseSymmetry.fieldValue (reA v x) (reB v x)))
      (KWA3TransverseSymmetry.potential d x
        (KWA3TransverseSymmetry.fieldValue (imA v x) (imB v x))) =
      KWPairConsumer330.potential d x (v x) := by
  simp only [KWA3TransverseSymmetry.potential, KWA3TransverseSymmetry.connection_fieldValue,
    KWA3TransverseSymmetry.higgs_fieldValue]
  rfl

theorem jetValue_re (j : Fin 3) (v : X3 → CValue) (x : X3) :
    jetValue (reA v) (reB v) x j =
      fun r k => spatialCoordDeriv (fun q => (v q (r,k)).re) x j := by
  ext r k
  fin_cases r <;> rfl

theorem jetValue_im (j : Fin 3) (v : X3 → CValue) (x : X3) :
    jetValue (imA v) (imB v) x j =
      fun r k => spatialCoordDeriv (fun q => (v q (r,k)).im) x j := by
  ext r k
  fin_cases r <;> rfl

theorem principal_delta (j : Fin 3) (v : X3 → CValue) (x : X3) :
    principal j (delta j v x) = complexify
      (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
        (connectionJets j.succ (jetValue (reA v) (reB v) x j))
        (higgsJets j.succ (jetValue (reA v) (reB v) x j))))
      (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0
        (connectionJets j.succ (jetValue (imA v) (imB v) x j))
        (higgsJets j.succ (jetValue (imA v) (imB v) x j)))) := by
  rw [jetValue_re, jetValue_im]
  unfold principal delta
  rw [reSlots_complexify, imSlots_complexify]

/-- Action application: the literal action is the actual potential plus the
three accepted principal maps applied to the coordinate-derivative values.
Raw fields; no smoothness, support or integrability premise. -/
theorem action_decomposition (d : KWTargetApproximation.Data)
    (v : X3 → CValue) (x : X3) :
    action603 d v x = KWPairConsumer330.potential d x (v x) +
      ∑ j : Fin 3, principal j (delta j v x) := by
  rw [action_eq, KWA3TransverseSymmetry.actual_transverse_potential_split,
    KWA3TransverseSymmetry.actual_transverse_potential_split, jets_split, jets_split]
  dsimp only
  rw [complexify_add, potential_eq, complexify_sum]
  simp only [principal_delta]

end KWPair336
