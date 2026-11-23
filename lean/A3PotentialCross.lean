import A3TransverseSymmetry
import A3CoreIBP
import A3SliceMeasure
import A3StaticCore

noncomputable section
namespace KWA3PotentialCross
open KWA3StaticSlices KWA3TransverseSymmetry KWA3StaticTimeSplit
open KWA3CoreIBP KWA3OutputL2 KWA2CoreSobolev
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWStaticKWAlgebra KWAlignedAugmentedSource KWStaticKWReconstruction
open KWPrincipalSymbol KWOperatorConjugation
open MeasureTheory Set Filter
open scoped ContDiff Topology InnerProductSpace

private def normalizeLinear : Value →ₗ[ℝ] Value where
  toFun := KWA3StaticTimeSplit.normalize
  map_add' v w := KWA3TransverseSymmetry.normalize_add v w
  map_smul' c v := by
    ext r k
    fin_cases r <;> simp [KWA3StaticTimeSplit.normalize]

private def zeroJetLinear : Value →ₗ[ℝ] KWA1LocalRows.LocalData where
  toFun v := ((connectionValue v, higgsValue v), (0, 0))
  map_add' v w := by ext <;> simp [connectionValue,higgsValue]
  map_smul' c v := by ext <;> simp [connectionValue,higgsValue]

def potentialMap (d : Data) (z : SpatialPoint) : Value →L[ℝ] Value :=
  normalizeLinear.toContinuousLinearMap.comp
    ((KWA1LocalRows.rowsMap ((staticSliceBackground d).1 z, (staticSliceBackground d).2 z)).comp
      zeroJetLinear.toContinuousLinearMap)

theorem potentialMap_apply (d : Data) (z : SpatialPoint) (v : Value) :
    potentialMap d z v = potential d z v := rfl

def coreValue (u : Correction) (p : Point) : Value := fieldValue (u.1 p) (u.2 p)

theorem coreValue_smooth (u : Correction) (hu : Core u) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (coreValue u) := by
  apply contDiff_pi.mpr
  intro r
  fin_cases r <;> simp only [coreValue,fieldValue,Matrix.vecHead,Matrix.vecTail] <;>
    first | exact (contDiff_pi.mp hu.1.fst) _ | exact (contDiff_pi.mp hu.1.snd) _

private def pairLinear : Value →ₗ[ℝ] (Fields × Fields) where
  toFun v := (connectionValue v, higgsValue v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem potential_at (d : Data) (p : Point) (v : Value) :
    potential d (spatialPart p) v = normalizeLinear.toContinuousLinearMap
      (KWA1BackgroundInteraction.boundedInteraction
        (correctionValue (staticBackground d) p) (pairLinear v)) := by
  have h := staticBackground_time_independent d 0 (p 0) (spatialPart p)
  rw [insertTime_spatialPart] at h
  change normalizeLinear.toContinuousLinearMap
    (KWA1BackgroundInteraction.boundedInteraction
      (correctionValue (staticBackground d) (insertTime 0 (spatialPart p))) (pairLinear v)) = _
  rw [h]

private theorem potential_continuousAt (d : Data) (hs : ScalarSmooth d)
    (v : Point → Value) (hv : Continuous v) (p : Point) (hp : p ∈ halfSpace) :
    ContinuousAt (fun q => potential d (spatialPart q) (v q)) p := by
  simp_rw [potential_at]
  apply normalizeLinear.toContinuousLinearMap.continuous.continuousAt.comp
  exact (continuous_fst.clm_apply continuous_snd).continuousAt.comp
    ((KWA1BackgroundInteraction.boundedInteraction.continuous.continuousAt.comp
      (KWTargetJointApproximation.static_smooth_at d hs p hp).continuousAt).prodMk
        (pairLinear.toContinuousLinearMap.continuous.continuousAt.comp hv.continuousAt))

private theorem potential_support (d : Data) (v : Point → Value) :
    tsupport (fun p => potential d (spatialPart p) (v p)) ⊆ tsupport v := by
  apply closure_minimal
  intro p hp
  by_contra hn
  have hz := image_eq_zero_of_nmem_tsupport hn
  exact hp (by change potential d (spatialPart p) (v p) = 0
               rw [←potentialMap_apply, hz, map_zero])
  exact isClosed_tsupport _

private theorem potential_continuous (d : Data) (hs : ScalarSmooth d)
    (v : Point → Value) (hv : Continuous v) (hH : tsupport v ⊆ halfSpace) :
    Continuous (fun p => potential d (spatialPart p) (v p)) := by
  apply continuous_of_tsupport
  intro p hp
  exact potential_continuousAt d hs v hv p (hH (potential_support d v hp))

private theorem coreValue_support (u : Correction) :
    tsupport (coreValue u) ⊆ tsupport (correctionValue u) := by
  apply closure_mono
  intro p hp hz
  have ha := congrArg Prod.fst hz
  have hb := congrArg Prod.snd hz
  exact hp (by simp only [coreValue,fieldValue,correctionValue,Prod.fst_zero,Prod.snd_zero] at ha hb ⊢
               rw [ha,hb]; ext r k; fin_cases r <;> rfl)

private def coreTime (u : Correction) (p : Point) : Value :=
  fderiv ℝ (coreValue u) p (coordinateVector 0)

private theorem coreTime_smooth (u : Correction) (hu : Core u) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (coreTime u) :=
  (contDiff_infty_iff_fderiv.mp (coreValue_smooth u hu)).2.clm_apply contDiff_const

private theorem coreTime_support (u : Correction) :
    tsupport (coreTime u) ⊆ tsupport (coreValue u) := by
  apply closure_minimal
  intro p hp
  by_contra hn
  exact hp (by simp [coreTime,fderiv_of_not_mem_tsupport ℝ hn])
  exact isClosed_tsupport _

/-- The potential remains fixed along precisely the time direction used above. -/
theorem spatialPart_time_line (p : Point) (t : ℝ) :
    spatialPart (p + t • coordinateVector 0) = spatialPart p := by
  ext j
  simp [spatialPart,coordinateVector,Pi.single_apply,Fin.succ_ne_zero]


private theorem packed_potential_line (d : Data) (u : Correction) (hu : Core u) (p : Point) :
    HasLineDerivAt ℝ (fun q => pack (potential d (spatialPart q) (coreValue u q)))
      (pack (potential d (spatialPart p) (coreTime u p))) p (coordinateVector 0) := by
  have hv := ((coreValue_smooth u hu).differentiable (by simp) p).hasFDerivAt.hasLineDerivAt (coordinateVector 0)
  have h := (packMap.comp (potentialMap d (spatialPart p))).hasFDerivAt.comp_hasDerivAt 0 hv
  change HasDerivAt _ _ 0
  convert h using 1
  funext t
  have he := spatialPart_time_line p t
  dsimp only [Function.comp_apply]
  rw [he]
  rfl

private theorem coreValue_compact (u : Correction) (hu : Core u) : HasCompactSupport (coreValue u) :=
  hu.2.1.of_isClosed_subset (isClosed_tsupport _) (coreValue_support u)

private theorem coreTime_compact (u : Correction) (hu : Core u) : HasCompactSupport (coreTime u) :=
  (coreValue_compact u hu).of_isClosed_subset (isClosed_tsupport _) (coreTime_support u)

private theorem inner_integrable (f g : Point → OutputValue) (hf : Continuous f)
    (hg : Continuous g) (hc : HasCompactSupport f) :
    Integrable (fun p => ⟪f p, g p⟫_ℝ) :=
  (hf.inner hg).integrable_of_hasCompactSupport
    (hc.mono (by intro p hp hz; exact hp (by simp [hz])))

private theorem cross_global (d : Data) (hs : ScalarSmooth d) (u : Correction) (hu : Core u) :
    Integrable (fun p => ⟪pack (coreTime u p), pack (potential d (spatialPart p) (coreValue u p))⟫_ℝ) ∧
    (∫ p, ⟪pack (coreTime u p), pack (potential d (spatialPart p) (coreValue u p))⟫_ℝ) = 0 := by
  let f := fun p => pack (coreValue u p)
  let ft := fun p => pack (coreTime u p)
  let g := fun p => pack (potential d (spatialPart p) (coreValue u p))
  let gt := fun p => pack (potential d (spatialPart p) (coreTime u p))
  have hcv := (coreValue_smooth u hu).continuous
  have hct := (coreTime_smooth u hu).continuous
  have hf : Continuous f := packMap.continuous.comp hcv
  have hft : Continuous ft := packMap.continuous.comp hct
  have hg : Continuous g := packMap.continuous.comp
    (potential_continuous d hs _ hcv ((coreValue_support u).trans hu.2.2))
  have hgt : Continuous gt := packMap.continuous.comp
    (potential_continuous d hs _ hct (((coreTime_support u).trans (coreValue_support u)).trans hu.2.2))
  have hfc : HasCompactSupport f := (coreValue_compact u hu).mono
    (by intro p hp hz; exact hp (by change packMap (coreValue u p)=0; rw [hz,map_zero]))
  have hftc : HasCompactSupport ft := (coreTime_compact u hu).mono
    (by intro p hp hz; exact hp (by change packMap (coreTime u p)=0; rw [hz,map_zero]))
  have h1 := inner_integrable ft g hft hg hftc
  have h2 := inner_integrable f gt hf hgt hfc
  have h3 := inner_integrable f g hf hg hfc
  have hdf : ∀ p, HasLineDerivAt ℝ f (ft p) p (coordinateVector 0) := by
    intro p
    exact (packMap.hasFDerivAt.comp p ((coreValue_smooth u hu).differentiable (by simp) p).hasFDerivAt).hasLineDerivAt _
  have hdg : ∀ p, HasLineDerivAt ℝ g (gt p) p (coordinateVector 0) := packed_potential_line d u hu
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := innerSL ℝ) h1 h2 h3 hdf hdg
  have he : (fun p => ⟪f p, gt p⟫_ℝ) = (fun p => ⟪ft p, g p⟫_ℝ) := by
    funext p
    exact (actual_potential_symmetric d (spatialPart p) (coreValue u p) (coreTime u p)).symm.trans
      (real_inner_comm _ _)
  change (∫ p, ⟪f p, gt p⟫_ℝ) = -(∫ p, ⟪ft p, g p⟫_ℝ) at hibp
  rw [he] at hibp
  exact ⟨h1, by linarith⟩

private theorem coreTime_eq (u : Correction) (hu : Core u) (p : Point) :
    coreTime u p = timeDerivative u p := by
  have hl : HasDerivAt (fun t : ℝ => Function.update p 0 t) (coordinateVector 0) (p 0) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j=0
    · subst j; simpa [coordinateVector] using hasDerivAt_id (p 0)
    · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
        hasDerivAt_const (p 0) (p j)
  have h := ((coreValue_smooth u hu).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (p 0) hl (by simp)
  have hh (r : Fin 8) (k : Fin 3) :
      KWStaticKWDerivatives.coordDeriv (fun q => coreValue u q r k) p 0 = coreTime u p r k :=
    ((hasDerivAt_pi.mp ((hasDerivAt_pi.mp h) r)) k).deriv
  ext r k
  rw [←hh]
  fin_cases r <;> rfl

def crossIntegrand (d : Data) (u : Correction) (p : Point) : ℝ :=
  pairing (timeDerivative u p) (potential d (spatialPart p) (fieldValue (u.1 p) (u.2 p)))

theorem potential_cross_integrable (d : Data) (hs : ScalarSmooth d) (u : Correction) (hu : Core u) :
    Integrable (crossIntegrand d u) halfSpaceMeasure := by
  have h := (cross_global d hs u hu).1.restrict (s := halfSpace)
  change Integrable (fun p => pairing (timeDerivative u p)
    (potential d (spatialPart p) (fieldValue (u.1 p) (u.2 p)))) (volume.restrict halfSpace)
  simpa only [coreTime_eq u hu,coreValue,packed_inner] using h

theorem potential_cross_zero (d : Data) (hs : ScalarSmooth d) (u : Correction) (hu : Core u) :
    (∫ p, crossIntegrand d u p ∂halfSpaceMeasure) = 0 := by
  have he : crossIntegrand d u = fun p =>
      ⟪pack (coreTime u p),pack (potential d (spatialPart p) (coreValue u p))⟫_ℝ := by
    funext p
    simp only [crossIntegrand,coreTime_eq u hu,coreValue,packed_inner]
  rw [he]
  unfold halfSpaceMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact (cross_global d hs u hu).2
  intro p hp
  have hn : p ∉ tsupport (coreValue u) := fun h => hp (hu.2.2 (coreValue_support u h))
  simp [coreTime,fderiv_of_not_mem_tsupport ℝ hn,pack]

end KWA3PotentialCross
