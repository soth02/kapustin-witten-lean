import E3HExt146
import E3WeakForm122

/-! Job e3-infra-c4-weak-rows-lean-157 (E3-INFRA-C4-WEAK-ROWS-Lean).

Contract L0-DIST rows on the accepted C2 operator: for `X` in the accepted carrier
`KWE3JetCarrier121.E3`, the actual-data extension `HA d hB X` (the named `KWE3HExt146.HE3`
for `T = Hpt d`) is zero in `OutL2` iff each of its eight output rows (`Fin 8`, three real
slots each) vanishes weakly: its integral against every test field of `KWE3WeakForm122.IsTestOn
spatialH` (the class of real components of `SliceCore` fields, `test_is_sliceCore_component`)
is zero.  On the core, the row pairing is the pairing of the pointwise row expression
`Hpt d v = pack (transverse d v)`, and its derivative terms move to the test by `c4_weak_form`.

Value type REAL (24 real components).  The named residual is only the C2 bound `BoundOn (Hpt d) C`
(review 146, E3HExt146.lean:162), carried as a hypothesis. -/

set_option autoImplicit false
noncomputable section
namespace KWE3WeakRows157
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra KWOperatorConjugation
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open KWA3StaticTimeSplit KWA3OutputL2 KWPrincipalSymbol KWRegularityImports
open KWE3HExt146 KWE3WeakForm122 MeasureTheory Set
open scoped ContDiff

/-- The accepted C2 operator on E3 for data `d`: the named extension `HE3` of review 146. -/
noncomputable def HA (d : Data) {C : ℝ} (hB : BoundOn (Hpt d) C) : E3 →L[ℝ] OutL2 :=
  HE3 (fun v w hv hw => Hpt_add d hv hw) (fun c v _ => Hpt_smul d c v) hB

/-- Real component `(r, k)` (row `r`, slot `k`) of an output field. -/
noncomputable def rowComp (F : OutL2) (r : Fin 8) (k : Fin 3) (z : SpatialPoint) : ℝ :=
  (F z) (r, k)

/-- Row `r` of `F` vanishes weakly on `spatialH`: every slot integrates to zero against every
test field on `spatialH`. -/
def RowWeakZero (F : OutL2) (r : Fin 8) : Prop :=
  ∀ k : Fin 3, ∀ φ : SpatialPoint → ℝ, IsTestOn spatialH φ →
    ∫ z, rowComp F r k z * φ z ∂spatialMeasure = 0

theorem isOpen_spatialH' : IsOpen spatialH := by
  unfold spatialH
  exact isOpen_lt continuous_const (continuous_apply _)

theorem rowComp_memLp (F : OutL2) (r : Fin 8) (k : Fin 3) :
    MemLp (rowComp F r k) 2 spatialMeasure :=
  (EuclideanSpace.proj (r, k) : OutputValue →L[ℝ] ℝ).comp_memLp F

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- On the core, the named extension is the lift of `Hpt d v` (review 146 `extend_eq` step). -/
theorem HA_core (d : Data) {C : ℝ} (hB : BoundOn (Hpt d) C)
    (v : SliceCorrection) (hv : SliceCore v) :
    (fun z => HA d hB (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v := by
  have e : HA d hB (coreElement v hv) = lift hB v hv := by
    have := ContinuousLinearMap.extend_eq
      (gC (fun v w hv hw => Hpt_add d hv hw) (fun c v _ => Hpt_smul d c v) hB)
      S.subtypeL S_dense S_unif ⟨coreElement v hv, coreElement_mem_S v hv⟩
    rw [HA, HE3, show coreElement v hv = S.subtypeL ⟨coreElement v hv, coreElement_mem_S v hv⟩
      from rfl, this]
    exact g_eq (fun v w hv hw => Hpt_add d hv hw) (fun c v _ => Hpt_smul d c v) hB _ v hv rfl
  rw [e]; exact lift_ae hB v hv

/-- **First test** (row identity on the core, one field, one test).  For a `SliceCore` field,
the weak pairing of row `r` of the extended operator equals the pairing of the pointwise row
expression `Hpt d v`, and every derivative term `∂ᵢ v_c` of that expression moves onto the test
(`c4_weak_form` (a)). -/
theorem core_row_identity (d : Data) {C : ℝ} (hB : BoundOn (Hpt d) C)
    (v : SliceCorrection) (hv : SliceCore v) (r : Fin 8) (k : Fin 3)
    (φ : SpatialPoint → ℝ) (hφ : IsTestOn spatialH φ) :
    (∫ z, rowComp (HA d hB (coreElement v hv)) r k z * φ z ∂spatialMeasure =
      ∫ z, (Hpt d v z) (r, k) * φ z ∂spatialMeasure) ∧
    ∀ (c : Fin 2 × Fin 4 × Fin 3) (i : Fin 3),
      (∫ z, spatialCoordDeriv (sliceComponent v c) z i * φ z) =
        -(∫ z, sliceComponent v c z * spatialCoordDeriv φ z i) := by
  refine ⟨?_, fun c i => ?_⟩
  · apply integral_congr_ae
    filter_upwards [HA_core d hB v hv] with z hz
    simp only [rowComp, hz]
  · have h := ((c4_weak_form).1 v hv c).2.2 φ hφ i
    linarith

/-- Generic L0-DIST row lemma on `OutL2`: an output field is zero iff its eight rows vanish
weakly against the `spatialH` tests (fundamental lemma on the open half-space). -/
theorem eq_zero_iff_rows (F : OutL2) : F = 0 ↔ ∀ r : Fin 8, RowWeakZero F r := by
  constructor
  · rintro rfl r k φ _
    have h0 : (fun z => rowComp (0 : OutL2) r k z * φ z) =ᵐ[spatialMeasure] fun _ => 0 := by
      filter_upwards [Lp.coeFn_zero OutputValue 2 spatialMeasure] with z hz
      show (((0 : OutL2) : SpatialPoint → OutputValue) z) (r, k) * φ z = 0
      rw [hz]; simp
    rw [integral_congr_ae h0, integral_zero]
  · intro h
    have hcomp : ∀ rk : Fin 8 × Fin 3, ∀ᵐ z ∂spatialMeasure, rowComp F rk.1 rk.2 z = 0 := by
      intro rk
      have hm : MemLp (rowComp F rk.1 rk.2) 2 (volume.restrict spatialH) := rowComp_memLp F rk.1 rk.2
      have hloc : LocallyIntegrableOn (rowComp F rk.1 rk.2) spatialH spatialMeasure :=
        (hm.locallyIntegrable (by norm_num)).locallyIntegrableOn spatialH
      have hz := isOpen_spatialH'.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
        (fun g hg hgc hgs => by
          have := h rk.1 rk.2 g ⟨hg, hgc, hgs⟩
          simpa only [smul_eq_mul, mul_comm] using this)
      have hmem : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH := by
        unfold spatialMeasure
        exact ae_restrict_mem isOpen_spatialH'.measurableSet
      filter_upwards [hz, hmem] with z h1 h2
      exact h1 h2
    have hall := ae_all_iff.mpr hcomp
    apply Lp.ext
    filter_upwards [hall, Lp.coeFn_zero OutputValue 2 spatialMeasure] with z hz h0
    rw [h0]
    apply PiLp.ext
    intro rk
    simpa [rowComp] using hz rk

/-- **L0-DIST rows on the accepted C2 operator.**  For data `d` with the named C2 bound, and every
`X ∈ E3`: `H_E3 X = 0` iff each of the eight rows of `H_E3 X` vanishes weakly against the
`spatialH` tests. -/
theorem weak_rows_iff (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3) :
    HA d hB X = 0 ↔ ∀ r : Fin 8, RowWeakZero (HA d hB X) r :=
  eq_zero_iff_rows (HA d hB X)

/-- Core form of the rows: for a `SliceCore` field, `H_E3 v = 0` iff the eight pointwise row
expressions `Hpt d v` vanish weakly (pairings against every `spatialH` test are zero). -/
theorem weak_rows_iff_core (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C)
    (v : SliceCorrection) (hv : SliceCore v) :
    HA d hB (coreElement v hv) = 0 ↔
      ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
        ∫ z, (Hpt d v z) (r, k) * φ z ∂spatialMeasure = 0 := by
  rw [weak_rows_iff d C hB]
  constructor
  · intro h r k φ hφ
    rw [← (core_row_identity d hB v hv r k φ hφ).1]; exact h r k φ hφ
  · intro h r k φ hφ
    rw [(core_row_identity d hB v hv r k φ hφ).1]; exact h r k φ hφ

end KWE3WeakRows157

#print axioms KWE3WeakRows157.weak_rows_iff
#print axioms KWE3WeakRows157.weak_rows_iff_core
#print axioms KWE3WeakRows157.core_row_identity
#print axioms KWE3WeakRows157.eq_zero_iff_rows
