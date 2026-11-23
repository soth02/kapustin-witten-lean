import E3BoundOnRows176
import Mathlib.MeasureTheory.Function.L2Space

/-! Job e3-infra-c4-weakgrad-lean-186 (E3-INFRA-C4-WEAK-ROWS-Lean, changed-mechanism repair of 176).

New object: the jet-to-weak-gradient identification.  For `X ∈ E3` and a real slot `c`, the
derivative slots `1..3` of the E3 jet of `X` are a weak gradient on `spatialH` (C4 `WeakGrad`,
review 132) of the component `c` of `realize X` (review 121).  Route: both sides of the
weak-gradient identity are L²-continuous linear functionals of the jet (pairing against the
fixed L² functions `y ∂ᵢφ` and `φ`); on the dense core they agree by `c4_weak_form (a)`;
hence they agree on the closure `E3`.  Then 176's `E3_rows_iff` is restated with `Krow`
applied to ANY weak gradient of the realized field (unique a.e. by `c4_weak_form (b)`). -/

set_option autoImplicit false
noncomputable section
namespace KWE3WeakGrad186
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra KWOperatorConjugation
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWE3JetCarrier121
open KWA3StaticTimeSplit KWA3OutputL2 KWPrincipalSymbol KWRegularityImports
open KWE3HExt146 KWE3WeakForm122 KWE3WeakRows157 KWE3JetRows168 KWE3BoundOnRows176
open MeasureTheory Set Filter
open scoped Topology ContDiff

theorem spatialH_isOpen : IsOpen spatialH := by
  unfold spatialH; exact isOpen_lt continuous_const (continuous_apply 2)

theorem spatialMeasure_eq : spatialMeasure = volume.restrict spatialH := rfl

/-- Coordinate `a` of an L² jet, as a real L² function. -/
noncomputable def coordLp (a : Fin 4 × Slot) : SliceJetL2 →L[ℝ] Lp ℝ 2 spatialMeasure :=
  (EuclideanSpace.proj a : SliceJetValue →L[ℝ] ℝ).compLpL 2 spatialMeasure

theorem coordLp_ae (a : Fin 4 × Slot) (Y : SliceJetL2) :
    (coordLp a Y : SpatialPoint → ℝ) =ᵐ[spatialMeasure] fun z => Y z a :=
  (EuclideanSpace.proj a : SliceJetValue →L[ℝ] ℝ).coeFn_compLpL Y

theorem coord_memLp (a : Fin 4 × Slot) (Y : SliceJetL2) :
    MemLp (fun z => Y z a) 2 spatialMeasure :=
  (Lp.memLp (coordLp a Y)).ae_eq (coordLp_ae a Y)

/-- **L²-continuity of the pairing** `Y ↦ ∫ Y(z)_a ψ(z)` for a fixed `ψ ∈ L²`. -/
theorem pairing_continuous (a : Fin 4 × Slot) (ψ : SpatialPoint → ℝ)
    (hψ : MemLp ψ 2 spatialMeasure) :
    Continuous fun Y : SliceJetL2 => ∫ z, Y z a * ψ z ∂spatialMeasure := by
  have h : (fun Y : SliceJetL2 => ∫ z, Y z a * ψ z ∂spatialMeasure) =
      fun Y => @inner ℝ _ _ (hψ.toLp ψ) (coordLp a Y) := by
    funext Y
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [coordLp_ae a Y, hψ.coeFn_toLp] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]
  rw [h]; exact continuous_const.inner (coordLp a).continuous

/-- A test field and its coordinate derivatives vanish off `spatialH`. -/
theorem test_zero_off (φ : SpatialPoint → ℝ) (hφ : IsTestOn spatialH φ) (z : SpatialPoint)
    (hz : z ∉ spatialH) : φ z = 0 :=
  image_eq_zero_of_nmem_tsupport (fun h => hz (hφ.2.2 h))

theorem dtest_zero_off (φ : SpatialPoint → ℝ) (hφ : IsTestOn spatialH φ) (i : Fin 3)
    (z : SpatialPoint) (hz : z ∉ spatialH) : spatialCoordDeriv φ z i = 0 := by
  have e := congrFun (spatialCoordDeriv_eq_fderiv φ hφ.1 i) z
  simp only at e
  rw [e]
  have : fderiv ℝ φ z = 0 := by
    by_contra hne
    exact hz (hφ.2.2 (support_fderiv_subset ℝ hne))
  rw [this]; rfl

theorem dtest_hasCompactSupport (φ : SpatialPoint → ℝ) (hφ : IsTestOn spatialH φ) (i : Fin 3) :
    HasCompactSupport (fun z => spatialCoordDeriv φ z i) := by
  rw [spatialCoordDeriv_eq_fderiv φ hφ.1 i]
  exact hφ.2.1.fderiv_apply ℝ (Pi.single i (1 : ℝ))

/-- The two fixed L² weights: `y ∂ᵢφ` and `φ`. -/
theorem weight1_memLp (φ : SpatialPoint → ℝ) (hφ : IsTestOn spatialH φ) (i : Fin 3) :
    MemLp (fun z => z 2 * spatialCoordDeriv φ z i) 2 spatialMeasure := by
  have hc : Continuous (fun z : SpatialPoint => z 2 * spatialCoordDeriv φ z i) :=
    (continuous_apply 2).mul (spatialCoordDeriv_smooth φ hφ.1 i).continuous
  exact (hc.memLp_of_hasCompactSupport (dtest_hasCompactSupport φ hφ i).mul_left).restrict _

theorem weight2_memLp (φ : SpatialPoint → ℝ) (hφ : IsTestOn spatialH φ) :
    MemLp φ 2 spatialMeasure :=
  (hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict _

/-- Volume integrals against test fields on `spatialH` are `spatialMeasure` integrals. -/
theorem integral_eq_sm (F : SpatialPoint → ℝ) (hF : ∀ z, z ∉ spatialH → F z = 0) :
    (∫ z, F z) = ∫ z, F z ∂spatialMeasure := by
  rw [spatialMeasure_eq]; exact (setIntegral_eq_integral_of_forall_compl_eq_zero hF).symm

/-- **First test (core case).** For `SliceCore v`, the Hardy slot paired with `y ∂ⱼφ` is minus
the derivative slot `j+1` paired with `φ` (from `c4_weak_form (a)` on the core). -/
theorem core_pair (v : SliceCorrection) (hv : SliceCore v) (c : Slot) (φ : SpatialPoint → ℝ)
    (hφ : IsTestOn spatialH φ) (j : Fin 3) :
    (∫ z, ((coreElement v hv : E3) : SliceJetL2) z (0, c) * (z 2 * spatialCoordDeriv φ z j)
        ∂spatialMeasure) =
      -(∫ z, ((coreElement v hv : E3) : SliceJetL2) z (j.succ, c) * φ z ∂spatialMeasure) := by
  have hH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH :=
    ae_restrict_mem (measurableSet_lt measurable_const (measurable_pi_apply 2))
  have hw := (c4_weak_form.1 v hv c).2.2 φ hφ j
  have hcomp : sliceComponent v c = fun z => sliceCoefficient v z c := by
    funext z; rfl
  rw [hcomp] at hw
  have e1 : (∫ z, ((coreElement v hv : E3) : SliceJetL2) z (0, c) *
      (z 2 * spatialCoordDeriv φ z j) ∂spatialMeasure) =
      ∫ z, sliceCoefficient v z c * spatialCoordDeriv φ z j ∂spatialMeasure := by
    apply integral_congr_ae
    filter_upwards [coreElement_represents v hv, hH] with z h1 hz
    rw [h1, sliceEnergyJet_hardy]
    have hy : z 2 ≠ 0 := ne_of_gt hz
    field_simp
    ring
  have e2 : (∫ z, ((coreElement v hv : E3) : SliceJetL2) z (j.succ, c) * φ z ∂spatialMeasure) =
      ∫ z, spatialCoordDeriv (fun q => sliceCoefficient v q c) z j * φ z ∂spatialMeasure := by
    apply integral_congr_ae
    filter_upwards [coreElement_represents v hv] with z h1
    rw [h1, sliceEnergyJet_derivative]
  rw [e1, e2, ← integral_eq_sm, ← integral_eq_sm]
  · exact hw
  · intro z hz; rw [test_zero_off φ hφ z hz, mul_zero]
  · intro z hz; rw [dtest_zero_off φ hφ j z hz, mul_zero]

/-- **Closure step.** The same pairing identity for every `X ∈ E3`. -/
theorem E3_pair (X : E3) (c : Slot) (φ : SpatialPoint → ℝ) (hφ : IsTestOn spatialH φ)
    (j : Fin 3) :
    (∫ z, (X : SliceJetL2) z (0, c) * (z 2 * spatialCoordDeriv φ z j) ∂spatialMeasure) =
      -(∫ z, (X : SliceJetL2) z (j.succ, c) * φ z ∂spatialMeasure) := by
  refine coreElement_denseRange.induction_on X ?_ (fun p => core_pair p.1 p.2 c φ hφ j)
  exact isClosed_eq
    ((pairing_continuous (0, c) _ (weight1_memLp φ hφ j)).comp continuous_subtype_val)
    ((pairing_continuous (j.succ, c) _ (weight2_memLp φ hφ)).neg.comp continuous_subtype_val)

/-- Local integrability on `spatialH` of an L²(spatialMeasure) function times a continuous one. -/
theorem locInt_of_memLp (h g : SpatialPoint → ℝ) (hh : MemLp h 2 spatialMeasure)
    (hg : Continuous g) : LocallyIntegrableOn (fun z => g z * h z) spatialH := by
  rw [locallyIntegrableOn_iff spatialH_isOpen.isLocallyClosed]
  intro K hKH hK
  haveI : IsLocallyFiniteMeasure spatialMeasure := by rw [spatialMeasure_eq]; infer_instance
  have h1 : IntegrableOn h K spatialMeasure :=
    (hh.locallyIntegrable (by norm_num)).integrableOn_isCompact hK
  have h2 : IntegrableOn (fun z => g z * h z) K spatialMeasure :=
    h1.continuousOn_mul hg.continuousOn hK
  rw [IntegrableOn, spatialMeasure_eq, Measure.restrict_restrict_of_subset hKH] at h2
  exact h2

/-- The realized component is a.e. `y ·` Hardy slot. -/
theorem realize_comp_ae (X : E3) (c : Slot) :
    (fun z => realize X z c) =ᵐ[spatialMeasure] fun z => z 2 * (X : SliceJetL2) z (0, c) := by
  filter_upwards [hardyProj.coeFn_compLpL (p := 2) (μ := spatialMeasure) (X : SliceJetL2)]
    with z hz
  simp only [realize, hardyPart, PiLp.smul_apply, smul_eq_mul]
  rw [hz]; rfl

/-- A locally integrable function stays so under `spatialMeasure`-a.e. change. -/
theorem locInt_congr (f f' : SpatialPoint → ℝ) (hf : LocallyIntegrableOn f spatialH)
    (he : f =ᵐ[spatialMeasure] f') : LocallyIntegrableOn f' spatialH := by
  rw [locallyIntegrableOn_iff spatialH_isOpen.isLocallyClosed] at hf ⊢
  intro K hKH hK
  have hK' : volume.restrict K = (volume.restrict spatialH).restrict K :=
    (Measure.restrict_restrict_of_subset hKH).symm
  have he' : f =ᵐ[volume.restrict K] f' := by
    rw [hK']; exact ae_restrict_of_ae he
  exact (hf K hKH hK).congr he'

/-- **Primary conclusion (H¹_loc on E3).** For every `X ∈ E3` and every real slot `c`, the jet
derivative slots `1..3` of `X` form a weak gradient on `spatialH` of component `c` of
`realize X`. -/
theorem E3_weakGrad (X : E3) (c : Slot) :
    WeakGrad spatialH (fun z => realize X z c) (fun j z => (X : SliceJetL2) z (j.succ, c)) := by
  have hf0 : LocallyIntegrableOn (fun z => z 2 * (X : SliceJetL2) z (0, c)) spatialH :=
    locInt_of_memLp _ (fun z => z 2) (coord_memLp (0, c) X) (continuous_apply 2)
  refine ⟨locInt_congr _ _ hf0 (realize_comp_ae X c).symm, fun j => ?_, ?_⟩
  · have := locInt_of_memLp _ (fun _ => (1 : ℝ)) (coord_memLp (j.succ, c) X) continuous_const
    simpa using this
  · intro φ hφ j
    have hp := E3_pair X c φ hφ j
    rw [integral_eq_sm, integral_eq_sm]
    · rw [← hp]
      apply integral_congr_ae
      filter_upwards [realize_comp_ae X c] with z hz
      rw [hz]; ring
    · intro z hz; rw [test_zero_off φ hφ z hz, mul_zero]
    · intro z hz; rw [dtest_zero_off φ hφ j z hz, mul_zero]

/-- Jets built from a spatial weak gradient `G j` (zero time row), in the `jetOf` layout. -/
noncomputable def weakJets (G : Fin 3 → SpatialPoint → Fields) (z : SpatialPoint) : Jets :=
  fun axis => Fin.cases (fun _ _ => 0) (fun j => G j z) axis

/-- The eight rows written in the field's own data: `V_z` on the realized field, `Krow` on a
weak gradient `G s` of each realized component. -/
noncomputable def weakRow (d : Data) (X : E3) (G : Fin 2 → Fin 3 → SpatialPoint → Fields)
    (z : SpatialPoint) : OutputValue :=
  pack (Vrow d z (fun i k => realize X z (0, i, k)) (fun i k => realize X z (1, i, k))) +
    pack (Krow (weakJets (G 0) z) (weakJets (G 1) z))

/-- Any weak gradient of the realized component is a.e. the jet derivative slot. -/
theorem weakGrad_eq_jet (X : E3) (G : Fin 2 → Fin 3 → SpatialPoint → Fields)
    (hG : ∀ s i k, WeakGrad spatialH (fun z => realize X z (s, i, k)) (fun j z => G s j z i k)) :
    ∀ᵐ z ∂spatialMeasure, ∀ s j i k, G s j z i k = (X : SliceJetL2) z (j.succ, (s, i, k)) := by
  simp only [ae_all_iff]
  intro s j i k
  exact weakGrad_unique spatialH spatialH_isOpen _ _ _ (hG s i k) (E3_weakGrad X (s, i, k)) j

theorem rowMap_eq_weakRow (d : Data) (X : E3) (G : Fin 2 → Fin 3 → SpatialPoint → Fields)
    (hG : ∀ s i k, WeakGrad spatialH (fun z => realize X z (s, i, k)) (fun j z => G s j z i k)) :
    ∀ᵐ z ∂spatialMeasure, rowMap d z ((X : SliceJetL2) z) = weakRow d X G z := by
  filter_upwards [weakGrad_eq_jet X G hG, fldOf_realize X 0, fldOf_realize X 1]
    with z hz h0 h1
  have hf0 : fldOf (z 2) 0 ((X : SliceJetL2) z) = fun i k => realize X z (0, i, k) := by
    funext i k; exact h0 i k
  have hf1 : fldOf (z 2) 1 ((X : SliceJetL2) z) = fun i k => realize X z (1, i, k) := by
    funext i k; exact h1 i k
  have hj : ∀ s : Fin 2, jetOf s ((X : SliceJetL2) z) = weakJets (G s) z := by
    intro s; funext axis i k
    refine Fin.cases ?_ (fun j => ?_) axis
    · rfl
    · simp only [jetOf, weakJets, Fin.cases_succ]; exact (hz s j i k).symm
  rw [rowMap, weakRow, hf0, hf1, hj 0, hj 1]

/-- **Generic-operator form (primary a.e. identity).** For any `H` agreeing a.e. with `Hpt d` on
the core and any weak gradient `G` of the realized field: `H X = weakRow d X G` a.e. -/
theorem E3_weakRow_of_agree (d : Data) (H : E3 →L[ℝ] OutL2)
    (hH : ∀ v (hv : SliceCore v), (fun z => H (coreElement v hv) z) =ᵐ[spatialMeasure] Hpt d v)
    (X : E3) (G : Fin 2 → Fin 3 → SpatialPoint → Fields)
    (hG : ∀ s i k, WeakGrad spatialH (fun z => realize X z (s, i, k)) (fun j z => G s j z i k)) :
    (fun z => H X z) =ᵐ[spatialMeasure] weakRow d X G := by
  filter_upwards [E3_rowMap d H hH X, rowMap_eq_weakRow d X G hG] with z h1 h2
  rw [h1, h2]

/-- **Card target (i), Krow on weak gradients, BoundOn only.** For the accepted C2 operator
`HA d hB` and every `X ∈ E3`, for ANY weak gradient `G` of the realized field on `spatialH`:
`H X = 0` iff the eight rows `V_z(v) + Σ_k K_k ∂_k v`, with `∂_k v` the weak gradient `G`,
vanish weakly against `spatialH` tests. -/
theorem E3_rows_iff_weak (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3)
    (G : Fin 2 → Fin 3 → SpatialPoint → Fields)
    (hG : ∀ s i k, WeakGrad spatialH (fun z => realize X z (s, i, k)) (fun j z => G s j z i k)) :
    HA d hB X = 0 ↔ ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
      ∫ z, weakRow d X G z (r, k) * φ z ∂spatialMeasure = 0 := by
  rw [E3_rows_iff d C hB X]
  have he : ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ),
      ∫ z, rowMap d z ((X : SliceJetL2) z) (r, k) * φ z ∂spatialMeasure =
        ∫ z, weakRow d X G z (r, k) * φ z ∂spatialMeasure := by
    intro r k φ
    apply integral_congr_ae
    filter_upwards [rowMap_eq_weakRow d X G hG] with z hz
    rw [hz]
  simp only [he]

/-- Existence of the weak gradient used above: the jet derivative slots themselves. -/
theorem E3_rows_iff_jetgrad (d : Data) (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3) :
    HA d hB X = 0 ↔ ∀ (r : Fin 8) (k : Fin 3) (φ : SpatialPoint → ℝ), IsTestOn spatialH φ →
      ∫ z, weakRow d X (fun s j z i k => (X : SliceJetL2) z (j.succ, (s, i, k))) z (r, k) * φ z
        ∂spatialMeasure = 0 :=
  E3_rows_iff_weak d C hB X _ (fun s i k => E3_weakGrad X (s, i, k))

end KWE3WeakGrad186

#print axioms KWE3WeakGrad186.E3_pair
#print axioms KWE3WeakGrad186.E3_weakGrad
#print axioms KWE3WeakGrad186.E3_rows_iff_weak
#print axioms KWE3WeakGrad186.E3_rows_iff_jetgrad
#print axioms KWE3WeakGrad186.E3_weakRow_of_agree
