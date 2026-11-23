import A3SliceEnergy
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The literal three-dimensional slice jet

96 Euclidean coefficients: for each of the 24 field slots, one Hardy slot
`coefficient / z 2` and the three **actual** spatial coordinate derivatives.
The norm formula is the literal `spatialDensity` of 062 -- the transverse
gradient-plus-Hardy energy -- not a redefinition of it. -/

noncomputable section
namespace KWCSliceJets

open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWStaticKWAlgebra MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

abbrev SliceJetValue := EuclideanSpace ℝ (Fin 4 × Slot)
abbrev SliceJetL2 := Lp SliceJetValue 2 spatialMeasure

/-- The 24 slice field coefficients, in the frozen slot order of 043. -/
def sliceCoefficient (v : SliceCorrection) (z : SpatialPoint) (i : Slot) : ℝ :=
  if i.1 = 0 then v.1 z i.2.1 i.2.2 else v.2 z i.2.1 i.2.2

/-- Slot 0 is the Hardy coefficient with the **height** coordinate `z 2`;
slots 1--3 are the actual spatial coordinate derivatives. -/
def sliceEnergyJet (v : SliceCorrection) (z : SpatialPoint) : SliceJetValue :=
  (WithLp.equiv 2 _).symm (fun i : Fin 4 × Slot =>
    if h : i.1.val = 0 then sliceCoefficient v z i.2 / z 2
    else spatialCoordDeriv (fun q => sliceCoefficient v q i.2) z ⟨i.1.val - 1, by omega⟩)

theorem sliceEnergyJet_hardy (v : SliceCorrection) (z : SpatialPoint) (i : Slot) :
    sliceEnergyJet v z (0, i) = sliceCoefficient v z i / z 2 := rfl

theorem sliceEnergyJet_derivative (v : SliceCorrection) (z : SpatialPoint) (i : Slot)
    (axis : Fin 3) :
    sliceEnergyJet v z (axis.succ, i) =
      spatialCoordDeriv (fun q => sliceCoefficient v q i) z axis := by
  simp [sliceEnergyJet]

set_option maxHeartbeats 2000000 in
/-- **The literal gradient-plus-Hardy norm formula.**  The 96 Euclidean
coefficients have exactly the 062 transverse `spatialDensity`. -/
theorem sliceEnergyJet_norm_sq (v : SliceCorrection) (z : SpatialPoint) :
    ‖sliceEnergyJet v z‖ ^ 2 = spatialDensity v z := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Real.norm_eq_abs, sq_abs]
  simp [sliceEnergyJet, spatialDensity, fieldSpatialDensity, sliceCoefficient,
    Fintype.sum_prod_type, Finset.sum_product, Fin.sum_univ_succ, Finset.sum_add_distrib]
  ring


/-! ## L2 membership of the slice jet on the actual compact slice core -/

def spatialCoordinateVector (axis : Fin 3) : SpatialPoint := Pi.single axis 1

theorem spatial_coord_eq_fderiv (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (axis : Fin 3) :
    (fun z => spatialCoordDeriv f z axis) =
      fun z => fderiv ℝ f z (spatialCoordinateVector axis) := by
  funext z
  have hl : HasDerivAt (fun t : ℝ => Function.update z axis t)
      (spatialCoordinateVector axis) (z axis) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hj : j = axis
    · subst j; simpa [spatialCoordinateVector] using hasDerivAt_id (z axis)
    · simpa [spatialCoordinateVector, Function.update_of_ne hj,
        Pi.single_eq_of_ne hj] using hasDerivAt_const (z axis) (z j)
  exact ((hf.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq
    (z axis) hl (by simp)).deriv

theorem sliceCoefficient_core (v : SliceCorrection) (hv : SliceCore v) (i : Slot) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => sliceCoefficient v z i) ∧
    HasCompactSupport (fun z => sliceCoefficient v z i) ∧
    tsupport (fun z => sliceCoefficient v z i) ⊆ spatialH := by
  have ht : tsupport (fun z => sliceCoefficient v z i) ⊆ tsupport (sliceValue v) := by
    apply closure_mono
    intro z hz hzero
    have ha := congrArg (fun w : Fields × Fields => w.1 i.2.1 i.2.2) hzero
    have hb := congrArg (fun w : Fields × Fields => w.2 i.2.1 i.2.2) hzero
    apply hz
    simp only [sliceCoefficient]
    split <;> simpa [sliceValue] using (by assumption : _)
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht, ht.trans hv.2.2⟩
  by_cases hi : i.1 = 0
  · simpa [sliceCoefficient, hi] using
      (contDiff_pi.mp ((contDiff_pi.mp hv.1.fst) i.2.1)) i.2.2
  · simpa [sliceCoefficient, hi] using
      (contDiff_pi.mp ((contDiff_pi.mp hv.1.snd) i.2.1)) i.2.2

theorem slice_scalar_slots (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hc : HasCompactSupport f)
    (hH : tsupport f ⊆ spatialH) :
    (Continuous (fun z => f z / z 2) ∧ HasCompactSupport (fun z => f z / z 2)) ∧
    ∀ axis : Fin 3, Continuous (fun z => spatialCoordDeriv f z axis) ∧
      HasCompactSupport (fun z => spatialCoordDeriv f z axis) := by
  constructor
  · constructor
    · apply continuous_iff_continuousAt.mpr
      intro z
      by_cases hz : z ∈ tsupport f
      · exact hf.continuous.continuousAt.div (continuous_apply 2).continuousAt
          (ne_of_gt (hH hz))
      · have he : f =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.mp hz
        apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [he] with q hq
        simp [hq]
    · exact hc.mono (by intro z hz hzero; exact hz (by simp [hzero]))
  · intro axis
    rw [spatial_coord_eq_fderiv f hf axis]
    exact ⟨(hf.continuous_fderiv (by simp)).clm_apply continuous_const,
      hc.fderiv_apply ℝ (spatialCoordinateVector axis)⟩

theorem sliceEnergyJet_continuous (v : SliceCorrection) (hv : SliceCore v) :
    Continuous (sliceEnergyJet v) := by
  apply (PiLp.continuous_equiv_symm 2 _).comp
  apply continuous_pi
  intro i
  obtain ⟨hf, hc, hH⟩ := sliceCoefficient_core v hv i.2
  have hs := slice_scalar_slots _ hf hc hH
  by_cases hi : i.1.val = 0
  · simpa [sliceEnergyJet, hi] using hs.1.1
  · simpa [sliceEnergyJet, hi] using (hs.2 ⟨i.1.val - 1, by omega⟩).1

theorem sliceEnergyJet_compact (v : SliceCorrection) (hv : SliceCore v) :
    HasCompactSupport (sliceEnergyJet v) := by
  apply HasCompactSupport.intro' hv.2.1 (isClosed_tsupport _)
  intro z hz
  have he : sliceValue v =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.mp hz
  ext i
  obtain ⟨hf, hc, hH⟩ := sliceCoefficient_core v hv i.2
  have hzf : (fun q => sliceCoefficient v q i.2) =ᶠ[𝓝 z] 0 := by
    filter_upwards [he] with q hq
    have ha := congrArg (fun w : Fields × Fields => w.1 i.2.2.1 i.2.2.2) hq
    have hb := congrArg (fun w : Fields × Fields => w.2 i.2.2.1 i.2.2.2) hq
    simp only [sliceCoefficient]
    split <;> simpa [sliceValue] using (by assumption : _)
  have hz0 := hzf.self_of_nhds
  change sliceCoefficient v z i.2 = 0 at hz0
  change (if h : i.1.val = 0 then sliceCoefficient v z i.2 / z 2
    else spatialCoordDeriv (fun q => sliceCoefficient v q i.2) z
      ⟨i.1.val - 1, by omega⟩) = 0
  by_cases hi : i.1.val = 0
  · rw [dif_pos hi, hz0]; simp
  · have hd := fderiv_of_not_mem_tsupport ℝ
      (not_mem_tsupport_iff_eventuallyEq.mpr hzf)
    rw [dif_neg hi]
    rw [congrFun (spatial_coord_eq_fderiv _ hf ⟨i.1.val - 1, by omega⟩) z, hd]
    rfl

/-- The 96 slice Hardy/gradient slots are in `L2` of the actual restricted
three-dimensional measure, with no integrability premise. -/
theorem sliceEnergyJet_memLp (v : SliceCorrection) (hv : SliceCore v) :
    MemLp (sliceEnergyJet v) 2 spatialMeasure := by
  have h : MemLp (sliceEnergyJet v) 2 volume :=
    (sliceEnergyJet_continuous v hv).memLp_of_hasCompactSupport
      (sliceEnergyJet_compact v hv)
  exact h.mono_measure Measure.restrict_le_self

/-- An actual L2 representative of the slice jet. -/
def sliceRepresentative (v : SliceCorrection) (hv : SliceCore v) : SliceJetL2 :=
  (sliceEnergyJet_memLp v hv).toLp (sliceEnergyJet v)

theorem sliceRepresentative_represents (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => sliceRepresentative v hv z) =ᵐ[spatialMeasure] sliceEnergyJet v :=
  (sliceEnergyJet_memLp v hv).coeFn_toLp

/-- **The carrier norm is the literal transverse energy integral of 062.** -/
theorem sliceRepresentative_norm_sq (v : SliceCorrection) (hv : SliceCore v) :
    ‖sliceRepresentative v hv‖ ^ 2 = ∫ z, spatialDensity v z ∂spatialMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sliceRepresentative_represents v hv] with z hz
  rw [hz, real_inner_self_eq_norm_sq, sliceEnergyJet_norm_sq]

end KWCSliceJets

#print axioms KWCSliceJets.sliceEnergyJet_norm_sq
#print axioms KWCSliceJets.sliceEnergyJet_memLp
#print axioms KWCSliceJets.sliceRepresentative_norm_sq
