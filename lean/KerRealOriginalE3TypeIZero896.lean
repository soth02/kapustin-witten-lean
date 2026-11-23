import CutoffRemoval896
import KerRealDyadicTrace776
import ZeroVerticalScalar779
set_option autoImplicit false
noncomputable section
namespace KerRealOriginalE3TypeIZero896
open KWJoinObjects796 KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open KerRealTraceEnergy776 KerRealDyadicTrace776 KerRealTypeICompactGreenCompletion893
open scoped ContDiff ENNReal Topology RealInnerProductSpace

/-- A scalar height-constant cannot have finite inverse-height/derivative energy.
The dyadic bound is applied only on positive heights. -/
theorem constant_hardy_zero (u e : ℝ → ℝ)
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) u (Ioi 0))
    (he : IntegrableOn e (Ioi 0))
    (hdom : ∀ t, 0 < t → (u t / t)^2 + (deriv u t)^2 ≤ e t)
    (hc : ∀ t, 0 < t → u t = u 1) : u 1 = 0 := by
  have hlim : Tendsto (fun t : ℝ => 6*t*(∫ s in Ioi 0, e s))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have h : Continuous (fun t : ℝ => 6*t*(∫ s in Ioi 0, e s)) := by fun_prop
    simpa using h.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Ioi 0) ≤ nhds 0)
  have hsq : (u 1)^2 ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa only [hc t ht] using scalar_trace_bound hu he hdom ht)
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

theorem co_value_slot (v : SliceCorrection) (k : Fin 6) :
    ∃ i : KWRegularityImports.Slot,
      co 0 k.val (value v) = fun z => sliceCoefficient v z i := by
  rw [congrFun (co_table (value v)) k]
  fin_cases k
  · exact ⟨(0,(0,0)), rfl⟩
  · exact ⟨(0,(0,1)), rfl⟩
  · exact ⟨(0,(0,2)), rfl⟩
  · exact ⟨(1,(3,0)), rfl⟩
  · exact ⟨(1,(3,1)), rfl⟩
  · exact ⟨(1,(3,2)), rfl⟩

theorem co_vertical_zero (f : Field) (z : SpatialPoint)
    (h : verticalDensityI f z = 0) (k : Fin 6) :
    spatialCoordDeriv (co 0 k.val f) z 2 = 0 := by
  have hh : (spatialCoordDeriv (co 0 k.val f) z 2)^2 ≤ verticalDensityI f z :=
    Finset.single_le_sum (f := fun k : Fin 6 =>
      (spatialCoordDeriv (co 0 k.val f) z 2)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
  rw [h] at hh
  exact sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))

theorem proj_zero_of_co_zero (f : Field) (z : SpatialPoint)
    (h : ∀ k : Fin 6, co 0 k.val f z = 0) : proj 0 f z = 0 := by
  have h0 : @inner ℝ FieldValue _ (f z) (a 0 0) = 0 := h 0
  have h1 : @inner ℝ FieldValue _ (f z) (a 0 1) = 0 := h 1
  have h2 : @inner ℝ FieldValue _ (f z) (a 0 2) = 0 := h 2
  have h3 : @inner ℝ FieldValue _ (f z) (b 3 0) = 0 := h 3
  have h4 : @inner ℝ FieldValue _ (f z) (b 3 1) = 0 := h 4
  have h5 : @inner ℝ FieldValue _ (f z) (b 3 2) = 0 := h 5
  simp only [proj, projValue, sectorBasis, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, h0, h1, h2, h3, h4, h5, zero_smul, add_zero]

/-- The Hardy exclusion on one actual finite-energy representative, after cutoff
removal. Fubini first supplies a single full-measure set of finite-energy rays. -/
theorem typeI_zero_of_vertical (v : SliceCorrection)
    (hv : ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH)
    (he : Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure)
    (hV : verticalDensityI (value v) =ᵐ[spatialMeasure] 0) :
    ∀ z ∈ spatialH, proj 0 (value v) z = 0 := by
  have hVp : ∀ z ∈ spatialH, verticalDensityI (value v) z = 0 :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hV
      KerRealNestedOperatorCompletion880.spatialH_open
      (vertical_smooth _ (value_smooth v hv)).continuousOn continuousOn_const
  have hfib := (fibre_energy v he).1
  have hco : ∀ (k : Fin 6) (z : SpatialPoint), z ∈ spatialH →
      co 0 k.val (value v) z = 0 := by
    intro k
    obtain ⟨i, hi⟩ := co_value_slot v k
    have hcs : ContDiffOn ℝ (∞ : WithTop ℕ∞) (co 0 k.val (value v)) spatialH := by
      rw [hi]
      exact coefficient_smooth v hv i
    have hdz : ∀ z ∈ spatialH,
        spatialCoordDeriv (co 0 k.val (value v)) z 2 = 0 :=
      fun z hz => co_vertical_zero _ z (hVp z hz) k
    have hconst (q : Fin 2 → ℝ) (y : ℝ) (hy : 0 < y) :
        co 0 k.val (value v) ![q 0,q 1,y] =
          co 0 k.val (value v) ![q 0,q 1,1] :=
      ZeroVerticalScalar779.vertical_const _ hcs hdz q y hy
    let g : (Fin 2 → ℝ) → ℝ := fun q => co 0 k.val (value v) ![q 0,q 1,1]
    have hg : Continuous g := by
      have hchart : Continuous (fun q : Fin 2 → ℝ =>
          (![q 0,q 1,(1 : ℝ)] : SpatialPoint)) := by
        apply continuous_pi
        intro j
        fin_cases j
        · exact continuous_apply 0
        · exact continuous_apply 1
        · exact continuous_const
      exact hcs.continuousOn.comp_continuous hchart
        (fun q => by change (0 : ℝ) < 1; norm_num)
    have hga : g =ᵐ[volume] 0 := by
      filter_upwards [hfib] with q hq
      change co 0 k.val (value v) ![q 0,q 1,1] = 0
      rw [hi]
      apply constant_hardy_zero
        (fun y => sliceCoefficient v ![q 0,q 1,y] i)
        (fun y => KWA3SliceEnergy.spatialDensity v ![q 0,q 1,y])
        (fibre_smooth v hv i q) hq
      · intro t ht
        rw [fibre_deriv]
        exact slot_energy_le v ![q 0,q 1,t] i 2
      · intro t ht
        simpa only [hi] using hconst q t ht
    have hg0 : g = 0 := MeasureTheory.Measure.eq_of_ae_eq hga hg continuous_const
    intro z hz
    have hzvec : (![z 0,z 1,z 2] : SpatialPoint) = z := by
      ext j
      fin_cases j <;> rfl
    have hh := hconst ![z 0,z 1] (z 2) hz
    have hh0 := congrFun hg0 ![z 0,z 1]
    simp only [g, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at hh0
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hzvec, hh0] using hh
  intro z hz
  exact proj_zero_of_co_zero _ z (fun k => hco k z hz)

theorem typeI_zero796
    (hrep : SmoothRepresentative) (hcut : CutoffEnergy)
    (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3)
    (hker : KWCoreLowerBoundTyped161.Hact d C hB X = 0) :
    proj 0 (realize X) =ᵐ[spatialMeasure] 0 := by
  obtain ⟨v,hv,hae,hjet,he,hnorm,hnull⟩ := hrep d hd hs C hB X hker
  have hV := vertical_zero_of_representative d hd hs X v hv hae he hnull
  have hp := typeI_zero_of_vertical v hv he hV
  filter_upwards [hae, ae_restrict_mem
    KerRealNestedOperatorCompletion880.spatialH_open.measurableSet] with z hz hH
  change projValue 0 (realize X z) = 0
  rw [← hz]
  exact hp z hH

end KerRealOriginalE3TypeIZero896
