import E3JetCarrier121

/-! # Contract C2 H-EXT (review 109 SCOPE §3): the actual-data 3D output H on the 121 carrier E3

`Hpt d v` is the actual three-dimensional transverse expression `KWA3StaticSlices.transverse`
(normalized ordered rows with the actual static background; principal part the KPS symbol rows),
packed into the 24 output coordinates.  It is NOT the charge-one `origOutput`.
The only residual hypothesis is the named bound `BoundOn (Hpt d) C` on the core SliceCore (C3);
`C` stays symbolic.  The extension is `ContinuousLinearMap.extend` (N06) along the dense,
uniform-inducing inclusion of the jet image into `KWE3JetCarrier121.E3` (imported, never redefined). -/

set_option synthInstance.maxHeartbeats 400000

noncomputable section
namespace KWE3HExt146

open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra KWOperatorConjugation
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open KWA3StaticTimeSplit KWA3OutputL2 KWPrincipalSymbol KWRegularityImports
open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-- 24-component output L2 on the actual half-space measure. -/
abbrev OutL2 := Lp OutputValue 2 spatialMeasure

/-- **Actual-data H** on a slice field: the pinned transverse expression, packed. -/
noncomputable def Hpt (d : Data) (v : SliceCorrection) (z : SpatialPoint) : OutputValue :=
  pack (transverse d v z)

set_option maxHeartbeats 0 in
/-- First-test row: the axis-1 principal coefficient (row 0, column 0) of the KPS symbol
used by `orderedRows` (via `symbol_matches_rows`) is the integer entry `-1` of `symbolInt 1`. -/
theorem kps_row_axis1 : symbol 1 0 0 = -1 := by
  simp [symbol, symbolInt, Matrix.map_apply]

/-! ## Linearity of the actual operator on SliceCore -/

theorem bracket_add_left (a a' b : Vec) : bracket (a + a') b = bracket a b + bracket a' b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem bracket_add_right (a b b' : Vec) : bracket a (b + b') = bracket a b + bracket a b' := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem bracket_smul_left (c : ℝ) (a b : Vec) : bracket (c • a) b = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring
theorem bracket_smul_right (c : ℝ) (a b : Vec) : bracket a (c • b) = c • bracket a b := by
  funext k; fin_cases k <;> simp [bracket] <;> ring

theorem hodge_add (B B' : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (B + B') i j = hodge B i j + hodge B' i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> abel
theorem hodge_smul (c : ℝ) (B : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (c • B) i j = c • hodge B i j := by
  fin_cases i <;> fin_cases j <;> simp [hodge]

theorem linearB_add (A P a b a' b' : Fields) (db db' : Jets) :
    linearB A P (a + a') (b + b') (db + db') = linearB A P a b db + linearB A P a' b' db' := by
  funext i j
  simp only [linearB, cov, Pi.add_apply, bracket_add_left, bracket_add_right]; abel
theorem linearB_smul (A P a b : Fields) (db : Jets) (c : ℝ) :
    linearB A P (c • a) (c • b) (c • db) = c • linearB A P a b db := by
  funext i j
  simp only [linearB, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right, smul_add, smul_sub]

theorem linearQ_add (A P a b a' b' : Fields) (da db da' db' : Jets) (i j : Fin 4) :
    linearQ A P (a + a') (b + b') (da + da') (db + db') i j =
      linearQ A P a b da db i j + linearQ A P a' b' da' db' i j := by
  simp only [linearQ, linearC, cov, Pi.add_apply, bracket_add_left, bracket_add_right,
    linearB_add, hodge_add]; abel
theorem linearQ_smul (A P a b : Fields) (da db : Jets) (c : ℝ) (i j : Fin 4) :
    linearQ A P (c • a) (c • b) (c • da) (c • db) i j = c • linearQ A P a b da db i j := by
  simp only [linearQ, linearC, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right,
    linearB_smul, hodge_smul, smul_add, smul_sub]

theorem linearG_add (A P a b a' b' : Fields) (db db' : Jets) :
    linearG A P (a + a') (b + b') (db + db') = linearG A P a b db + linearG A P a' b' db' := by
  simp only [linearG, cov, Pi.add_apply, bracket_add_left, bracket_add_right]; abel
theorem linearG_smul (A P a b : Fields) (db : Jets) (c : ℝ) :
    linearG A P (c • a) (c • b) (c • db) = c • linearG A P a b db := by
  simp only [linearG, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right, smul_add, smul_neg]

theorem gaugeS_add (A P a b a' b' : Fields) (da da' : Jets) :
    gaugeS A P (a + a') (b + b') (da + da') = gaugeS A P a b da + gaugeS A P a' b' da' := by
  simp only [gaugeS, cov, Pi.add_apply, bracket_add_left, bracket_add_right]; abel
theorem gaugeS_smul (A P a b : Fields) (da : Jets) (c : ℝ) :
    gaugeS A P (c • a) (c • b) (c • da) = c • gaugeS A P a b da := by
  simp only [gaugeS, cov, Pi.smul_apply, bracket_smul_left, bracket_smul_right, smul_add]

theorem orderedRows_add (A P a b a' b' : Fields) (da db da' db' : Jets) :
    orderedRows A P (a + a') (b + b') (da + da') (db + db') =
      orderedRows A P a b da db + orderedRows A P a' b' da' db' := by
  simp only [orderedRows, linearQ_add, linearG_add, gaugeS_add, Matrix.cons_add_cons,
    Matrix.empty_add_empty]

theorem orderedRows_smul (A P a b : Fields) (da db : Jets) (c : ℝ) :
    orderedRows A P (c • a) (c • b) (c • da) (c • db) = c • orderedRows A P a b da db := by
  simp only [orderedRows, linearQ_smul, linearG_smul, gaugeS_smul, Matrix.smul_cons,
    Matrix.smul_empty]

theorem normalize_add (x y : KWAlignedAugmentedSource.Value) : KWA3StaticTimeSplit.normalize (x + y) = KWA3StaticTimeSplit.normalize x + KWA3StaticTimeSplit.normalize y := by
  funext r k; fin_cases r <;> simp [KWA3StaticTimeSplit.normalize] <;> ring

theorem normalize_smul (c : ℝ) (x : KWAlignedAugmentedSource.Value) : KWA3StaticTimeSplit.normalize (c • x) = c • KWA3StaticTimeSplit.normalize x := by
  funext r k; fin_cases r <;> simp [KWA3StaticTimeSplit.normalize]

theorem pack_add (x y : KWAlignedAugmentedSource.Value) : pack (x + y) = pack x + pack y := by
  rw [← packMap_apply, ← packMap_apply, ← packMap_apply, map_add]

theorem pack_smul (c : ℝ) (x : KWAlignedAugmentedSource.Value) : pack (c • x) = c • pack x := by
  rw [← packMap_apply, ← packMap_apply, map_smul]

theorem comp_smooth {v : SliceCorrection} (hv : SliceCore v) (s : Fin 2) (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => sliceCoefficient v q (s, i, k)) :=
  (sliceCoefficient_core v hv (s, i, k)).1

theorem fst_smooth {v : SliceCorrection} (hv : SliceCore v) (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => v.1 q i k) := by
  have h := comp_smooth hv 0 i k
  simpa [sliceCoefficient] using h

theorem snd_smooth {v : SliceCorrection} (hv : SliceCore v) (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => v.2 q i k) := by
  have h := comp_smooth hv 1 i k
  simpa [sliceCoefficient] using h

theorem sliceJets_add (A B : SliceField)
    (hA : ∀ i k, ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => A q i k))
    (hB : ∀ i k, ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => B q i k)) (z : SpatialPoint) :
    sliceJets (A + B) z = sliceJets A z + sliceJets B z := by
  funext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [sliceJets]
  · simp only [sliceJets, Fin.cases_succ, Pi.add_apply]
    exact spatialCoordDeriv_add _ _ (hA i k) (hB i k) z j

theorem sliceJets_smul (c : ℝ) (A : SliceField) (z : SpatialPoint) :
    sliceJets (c • A) z = c • sliceJets A z := by
  funext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [sliceJets]
  · simp only [sliceJets, Fin.cases_succ, Pi.smul_apply, smul_eq_mul]
    exact spatialCoordDeriv_smul c _ z j

theorem Hpt_add (d : Data) {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) :
    Hpt d (v + w) = Hpt d v + Hpt d w := by
  funext z
  have h1 := sliceJets_add v.1 w.1 (fst_smooth hv) (fst_smooth hw) z
  have h2 := sliceJets_add v.2 w.2 (snd_smooth hv) (snd_smooth hw) z
  simp only [Hpt, transverse, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  rw [h1, h2, orderedRows_add, normalize_add, pack_add]

theorem Hpt_smul (d : Data) (c : ℝ) (v : SliceCorrection) :
    Hpt d (c • v) = c • Hpt d v := by
  funext z
  have h1 := sliceJets_smul c v.1 z
  have h2 := sliceJets_smul c v.2 z
  simp only [Hpt, transverse, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd]
  rw [h1, h2, orderedRows_smul, normalize_smul, pack_smul]

/-! ## The named bound hypothesis and the generic extension -/

/-- **Named residual** (contract C2; C_011 symbolic, 086 review residual): the bound
`‖T v‖_2 ≤ C ‖v‖_E3` on the core, including that `T v` is square integrable. -/
def BoundOn (T : SliceCorrection → SpatialPoint → OutputValue) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ v (hv : SliceCore v), ∃ hm : MemLp (T v) 2 spatialMeasure,
    ‖hm.toLp (T v)‖ ≤ C * ‖coreElement v hv‖

section Generic

variable {T : SliceCorrection → SpatialPoint → OutputValue}
  (hadd : ∀ v w, SliceCore v → SliceCore w → T (v + w) = T v + T w)
  (hsmul : ∀ (c : ℝ) v, SliceCore v → T (c • v) = c • T v)
  {C : ℝ} (hB : BoundOn T C)

/-- `T v` as an L2 element (the MemLp proof comes from the bound). -/
noncomputable def lift (v : SliceCorrection) (hv : SliceCore v) : OutL2 :=
  (hB.2 v hv).choose.toLp (T v)

include hB in
theorem lift_ae (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => lift hB v hv z) =ᵐ[spatialMeasure] T v :=
  MemLp.coeFn_toLp _

include hB in
theorem lift_norm (v : SliceCorrection) (hv : SliceCore v) :
    ‖lift hB v hv‖ ≤ C * ‖coreElement v hv‖ :=
  (hB.2 v hv).choose_spec

include hadd hB in
theorem lift_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) :
    lift hB (v + w) (sliceCore_add hv hw) = lift hB v hv + lift hB w hw := by
  apply Lp.ext
  filter_upwards [lift_ae hB (v + w) (sliceCore_add hv hw), lift_ae hB v hv, lift_ae hB w hw,
    Lp.coeFn_add (lift hB v hv) (lift hB w hw)] with z h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, hadd v w hv hw, Pi.add_apply]

include hsmul hB in
theorem lift_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v) :
    lift hB (c • v) (sliceCore_smul c hv) = c • lift hB v hv := by
  apply Lp.ext
  filter_upwards [lift_ae hB (c • v) (sliceCore_smul c hv), lift_ae hB v hv,
    Lp.coeFn_smul c (lift hB v hv)] with z h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, hsmul c v hv, Pi.smul_apply]

include hadd hsmul hB in
/-- Lipschitz on the core; in particular `lift` depends only on the jet. -/
theorem lift_sub_le {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) :
    ‖lift hB v hv - lift hB w hw‖ ≤ C * ‖coreElement v hv - coreElement w hw‖ := by
  have hw' := sliceCore_smul (-1) hw
  have hu := sliceCore_add hv hw'
  have e1 : lift hB (v + (-1 : ℝ) • w) hu = lift hB v hv - lift hB w hw := by
    rw [lift_add hadd hB hv hw', lift_smul hsmul hB (-1) hw, neg_one_smul, sub_eq_add_neg]
  have e2 : coreElement (v + (-1 : ℝ) • w) hu = coreElement v hv - coreElement w hw := by
    rw [coreElement_add hv hw', coreElement_smul (-1) hw, neg_one_smul, sub_eq_add_neg]
  rw [← e1, ← e2]
  exact lift_norm hB _ hu

include hadd hsmul hB in
theorem lift_congr {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (h : coreElement v hv = coreElement w hw) : lift hB v hv = lift hB w hw := by
  have := lift_sub_le hadd hsmul hB hv hw
  rw [h, sub_self, norm_zero, mul_zero] at this
  exact sub_eq_zero.mp (norm_le_zero_iff.mp this)

/-- The jet image, as a subspace of E3. -/
def S : Submodule ℝ E3 := jetImage.comap E3.subtype

theorem mem_S {X : E3} (h : X ∈ S) :
    ∃ v : SliceCorrection, ∃ hv : SliceCore v, coreElement v hv = X := by
  obtain ⟨v, hv, h'⟩ := h
  exact ⟨v, hv, Subtype.ext h'⟩

theorem coreElement_mem_S (v : SliceCorrection) (hv : SliceCore v) : coreElement v hv ∈ S :=
  ⟨v, hv, rfl⟩

/-- H on the jet image (well defined by `lift_congr`). -/
noncomputable def g (X : S) : OutL2 :=
  lift hB (Classical.choose (mem_S X.2)) (Classical.choose (Classical.choose_spec (mem_S X.2)))

include hadd hsmul in
theorem g_eq (X : S) (v : SliceCorrection) (hv : SliceCore v) (h : coreElement v hv = X) :
    g hB X = lift hB v hv :=
  lift_congr hadd hsmul hB _ _
    ((Classical.choose_spec (Classical.choose_spec (mem_S X.2))).trans h.symm)

set_option maxHeartbeats 1000000 in
/-- H on the jet image as a linear map. -/
noncomputable def gL : S →ₗ[ℝ] OutL2 where
  toFun := g hB
  map_add' X Y := by
    obtain ⟨v, hv, hX⟩ := mem_S X.2
    obtain ⟨w, hw, hY⟩ := mem_S Y.2
    rw [g_eq hadd hsmul hB X v hv hX, g_eq hadd hsmul hB Y w hw hY,
      g_eq hadd hsmul hB (X + Y) (v + w) (sliceCore_add hv hw)
        (by rw [coreElement_add, hX, hY]; exact (Submodule.coe_add X Y).symm),
      lift_add hadd hB hv hw]
  map_smul' c X := by
    obtain ⟨v, hv, hX⟩ := mem_S X.2
    rw [g_eq hadd hsmul hB X v hv hX,
      g_eq hadd hsmul hB (c • X) (c • v) (sliceCore_smul c hv)
        (by rw [coreElement_smul, hX]; exact (Submodule.coe_smul c X).symm),
      lift_smul hsmul hB c hv, RingHom.id_apply]

/-- H on the jet image as a continuous linear map with bound `C`. -/
noncomputable def gC : S →L[ℝ] OutL2 :=
  (gL hadd hsmul hB).mkContinuous C (fun X => by
    obtain ⟨v, hv, hX⟩ := mem_S X.2
    show ‖g hB X‖ ≤ C * ‖(X : E3)‖
    rw [g_eq hadd hsmul hB X v hv hX, ← hX]
    exact lift_norm hB v hv)

theorem S_dense : DenseRange (S.subtypeL : S →L[ℝ] E3) := by
  have hsub : range (fun v : {v : SliceCorrection // SliceCore v} => coreElement v.1 v.2) ⊆
      range (S.subtypeL : S →L[ℝ] E3) := by
    rintro _ ⟨v, rfl⟩
    exact ⟨⟨coreElement v.1 v.2, coreElement_mem_S v.1 v.2⟩, rfl⟩
  exact Dense.mono hsub coreElement_denseRange

theorem S_unif : IsUniformInducing (S.subtypeL : S →L[ℝ] E3) :=
  isUniformEmbedding_subtype_val.isUniformInducing

/-- **The extension** `H_E3 : E3 →L L2`. -/
noncomputable def HE3 : E3 →L[ℝ] OutL2 :=
  (gC hadd hsmul hB).extend S.subtypeL S_dense S_unif

include hadd hsmul hB in
theorem extend_of_bound :
    ∃ H : E3 →L[ℝ] OutL2,
      (∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] T v) ∧
      (∀ X : E3, ‖H X‖ ≤ C * ‖X‖) := by
  refine ⟨HE3 hadd hsmul hB, fun v hv => ?_, fun X => ?_⟩
  · have e : HE3 hadd hsmul hB (coreElement v hv) = lift hB v hv := by
      have := ContinuousLinearMap.extend_eq (gC hadd hsmul hB) S.subtypeL S_dense S_unif
        ⟨coreElement v hv, coreElement_mem_S v hv⟩
      rw [HE3, show coreElement v hv = S.subtypeL ⟨coreElement v hv, coreElement_mem_S v hv⟩
        from rfl, this]
      exact g_eq hadd hsmul hB _ v hv rfl
    rw [e]; exact lift_ae hB v hv
  · refine S_dense.induction_on X
      (isClosed_le (HE3 hadd hsmul hB).continuous.norm (continuous_const.mul continuous_norm))
      (fun Y => ?_)
    rw [HE3, ContinuousLinearMap.extend_eq]
    show ‖g hB Y‖ ≤ C * ‖(Y : E3)‖
    obtain ⟨v, hv, hY⟩ := mem_S Y.2
    rw [g_eq hadd hsmul hB Y v hv hY, ← hY]
    exact lift_norm hB v hv

end Generic

/-! ## The contract theorem for the actual-data H -/

/-- **C2 H-EXT.** From the named bound only, the actual-data H extends to a continuous linear
`E3 →L L2` agreeing a.e. with `Hpt d v` on every SliceCore field, with operator bound `C`. -/
theorem H_ext (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) :
    ∃ H : E3 →L[ℝ] OutL2,
      (∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v) ∧
      (∀ X : E3, ‖H X‖ ≤ C * ‖X‖) :=
  extend_of_bound (fun v w hv hw => Hpt_add d hv hw) (fun c v _ => Hpt_smul d c v) hB

end KWE3HExt146

#print axioms KWE3HExt146.H_ext
#print axioms KWE3HExt146.extend_of_bound
#print axioms KWE3HExt146.Hpt_add
#print axioms KWE3HExt146.kps_row_axis1
