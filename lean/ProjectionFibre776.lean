import AnalyticShapes713

set_option autoImplicit false
noncomputable section
namespace KerRealProjectionFibre776
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWE3JetCarrier121 KWRegularityImports MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

theorem coefficient_decode (f : SpatialPoint → FieldValue) (z : SpatialPoint) (i : Slot) :
    sliceCoefficient (decode f) z i = f z i := by
  obtain ⟨a, b⟩ := i
  fin_cases a <;> rfl

theorem value_decode (f : SpatialPoint → FieldValue) : value (decode f) = f := by
  funext z
  apply PiLp.ext
  intro i
  exact coefficient_decode f z i

theorem decode_value (v : SliceCorrection) : decode (value v) = v := by
  apply Prod.ext <;> funext z i k <;> rfl

theorem value_smooth (v : SliceCorrection) (hv : SliceCore v) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (value v) := by
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm.contDiff.comp
    (contDiff_pi.mpr (fun i => (sliceCoefficient_core v hv i).1))

theorem decode_smooth (f : SpatialPoint → FieldValue)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (decode f)) := by
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    exact (PiLp.proj 2 (fun _ : Slot => ℝ) (0, (i, k))).contDiff.comp hf
  · apply contDiff_pi.mpr
    intro i
    apply contDiff_pi.mpr
    intro k
    exact (PiLp.proj 2 (fun _ : Slot => ℝ) (1, (i, k))).contDiff.comp hf

theorem value_eq_zero (v : SliceCorrection) (z : SpatialPoint)
    (h : sliceValue v z = 0) : value v z = 0 := by
  apply PiLp.ext
  intro i
  have ha := congrArg (fun w : KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields =>
    w.1 i.2.1 i.2.2) h
  have hb := congrArg (fun w : KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields =>
    w.2 i.2.1 i.2.2) h
  change sliceCoefficient v z i = 0
  unfold sliceCoefficient
  split <;> simpa [sliceValue] using (by assumption : _)

theorem core_map (P : FieldValue →L[ℝ] FieldValue)
    (v : SliceCorrection) (hv : SliceCore v) :
    SliceCore (decode (fun z => P (value v z))) := by
  have hs : tsupport (sliceValue (decode (fun z => P (value v z)))) ⊆
      tsupport (sliceValue v) := by
    apply closure_mono
    intro z hz hzero
    apply hz
    have hp : P (value v z) = 0 := by rw [value_eq_zero v z hzero, map_zero]
    apply Prod.ext <;> funext i k <;>
      exact congrArg (fun x : FieldValue => x (_, (i, k))) hp
  exact ⟨decode_smooth _ (P.contDiff.comp (value_smooth v hv)),
    hv.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hv.2.2⟩

/-- Apply the same fibre map to each of the Hardy and three derivative blocks. -/
noncomputable def blockMap (P : FieldValue →L[ℝ] FieldValue) :
    SliceJetValue →L[ℝ] SliceJetValue :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (WithLp.equiv 2 _).symm
        (fun ci => P ((WithLp.equiv 2 _).symm (fun i => x (ci.1, i))) ci.2)
      map_add' := by
        intro x y
        apply PiLp.ext
        intro ci
        exact congrArg (fun w : FieldValue => w ci.2)
          (P.map_add ((WithLp.equiv 2 _).symm (fun i => x (ci.1, i)))
            ((WithLp.equiv 2 _).symm (fun i => y (ci.1, i))))
      map_smul' := by
        intro c x
        apply PiLp.ext
        intro ci
        exact congrArg (fun w : FieldValue => w ci.2)
          (P.map_smul c ((WithLp.equiv 2 _).symm (fun i => x (ci.1, i)))) }

theorem blockMap_apply (P : FieldValue →L[ℝ] FieldValue)
    (x : SliceJetValue) (c : Fin 4) (i : Slot) :
    blockMap P x (c, i) = P ((WithLp.equiv 2 _).symm (fun j => x (c, j))) i := rfl

theorem blockMap_id : blockMap (ContinuousLinearMap.id ℝ FieldValue) =
    ContinuousLinearMap.id ℝ SliceJetValue := by
  ext x ci
  rfl

theorem coordinate_derivative (f : SpatialPoint → FieldValue)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (z : SpatialPoint) (a : Fin 3) (i : Slot) :
    spatialCoordDeriv (fun q => f q i) z a =
      (fderiv ℝ f z (spatialCoordinateVector a)) i := by
  let e : FieldValue →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Slot => ℝ) i
  have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => f q i) :=
    e.contDiff.comp hf
  rw [congrFun (spatial_coord_eq_fderiv _ hc a) z]
  have hd := (e.hasFDerivAt.comp z (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  exact congrArg (fun L : SpatialPoint →L[ℝ] ℝ => L (spatialCoordinateVector a)) hd

theorem derivative_map (P : FieldValue →L[ℝ] FieldValue)
    (f : SpatialPoint → FieldValue) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (z : SpatialPoint) (a : Fin 3) :
    (WithLp.equiv 2 _).symm (fun i => spatialCoordDeriv (fun q => P (f q) i) z a) =
      P ((WithLp.equiv 2 _).symm (fun i => spatialCoordDeriv (fun q => f q i) z a)) := by
  have hd := (P.hasFDerivAt.comp z (hf.differentiable (by simp) z).hasFDerivAt).fderiv
  have he : (WithLp.equiv 2 _).symm (fun i => spatialCoordDeriv (fun q => f q i) z a) =
      fderiv ℝ f z (spatialCoordinateVector a) := by
    apply PiLp.ext
    intro i
    exact coordinate_derivative f hf z a i
  rw [he]
  apply PiLp.ext
  intro i
  rw [show ((WithLp.equiv 2 _).symm
      (fun i => spatialCoordDeriv (fun q => P (f q) i) z a)) i =
      spatialCoordDeriv (fun q => P (f q) i) z a from rfl]
  exact (coordinate_derivative (fun q => P (f q)) (P.contDiff.comp hf) z a i).trans
    (congrArg (fun L : SpatialPoint →L[ℝ] FieldValue => L (spatialCoordinateVector a) i) hd)

theorem jet_map (P : FieldValue →L[ℝ] FieldValue)
    (v : SliceCorrection) (hv : SliceCore v) (z : SpatialPoint) :
    sliceEnergyJet (decode (fun q => P (value v q))) z = blockMap P (sliceEnergyJet v z) := by
  apply PiLp.ext
  rintro ⟨c, i⟩
  refine Fin.cases ?_ (fun a => ?_) c
  · rw [sliceEnergyJet_hardy, coefficient_decode, blockMap_apply]
    have h : (WithLp.equiv 2 _).symm (fun j => sliceEnergyJet v z (0, j)) =
        (z 2)⁻¹ • value v z := by
      apply PiLp.ext
      intro j
      simp only [WithLp.equiv_symm_pi_apply, sliceEnergyJet_hardy,
        PiLp.smul_apply, smul_eq_mul]
      change sliceCoefficient v z j / z 2 = (z 2)⁻¹ * sliceCoefficient v z j
      rw [div_eq_mul_inv, mul_comm]
    rw [h, map_smul]
    change P (value v z) i / z 2 = (z 2)⁻¹ * P (value v z) i
    rw [div_eq_mul_inv, mul_comm]
  · rw [sliceEnergyJet_derivative, blockMap_apply]
    simp_rw [sliceEnergyJet_derivative]
    have he : (fun q => sliceCoefficient (decode (fun q => P (value v q))) q i) =
        (fun q => P (value v q) i) := funext (fun q => coefficient_decode _ q i)
    rw [he]
    exact congrArg (fun x : FieldValue => x i) (derivative_map P (value v) (value_smooth v hv) z a)

end KerRealProjectionFibre776
