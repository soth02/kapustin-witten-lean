import CAngularCoreShellRegular
import CAngularShellLiftMap

/-! # Eighth batch, bridge: full-volume zero extension and the accepted `L²` lifts

The accepted batch-007 `L²` elements live in `Lp ℝ 2 spatialMeasure` with
`spatialMeasure = volume.restrict spatialH`.  The lifted functions are defined on the whole
physical carrier and vanish off `spatialH`, so every integral against them may be taken over the
**full** Lebesgue volume of `SpatialPoint`; this is the bridge Euclidean integration by parts needs.

* `integral_liftGen_mul`, `integral_mul_liftGen`, `lintegral_liftGen_sq`: full-volume integrals of
  `liftGen g φ · ψ`, `ψ · liftGen g φ` and `(liftGen g φ)²` equal the restricted ones (any `g φ ψ`).
* `coreProfileLp hv R s : Lp ℝ 2 σplus`, the actual `L²` element of the core profile, and
  `liftV₀_coreProfileLp_ae_eq`: the **accepted** lift `liftV₀ (coreProfileLp hv R s)` is
  `spatialMeasure`-a.e. equal to the smooth `coreShell v R s`.
* `coreShellLp hv hR s : Lp ℝ 2 volume`, the full-volume `L²` element of the smooth lift, with
  `norm_sq_coreShellLp : ‖coreShellLp‖² = ‖liftV₀ (coreProfileLp)‖² = cV η₀ · ‖coreProfileLp‖²`.

No integration by parts, null limit, closability or graph statement is made here. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreShell

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWRegularityImports
open scoped ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-! ## Zero extension: full volume versus the restricted measure -/

theorem liftGen_eq_zero_of_not_mem (g : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) {z : SpatialPoint}
    (hz : z ∉ spatialH) : liftGen g φ z = 0 := by
  unfold liftGen; rw [dif_neg hz]

theorem liftGen_support_subset (g : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) :
    Function.support (liftGen g φ) ⊆ spatialH := fun z hz => by
  by_contra h; exact hz (liftGen_eq_zero_of_not_mem g φ h)

theorem spatialMeasure_eq :
    KWA3SliceMeasure.spatialMeasure = (volume : Measure SpatialPoint).restrict spatialH := rfl

/-- **Bochner bridge.**  Against any `ψ`, the full-volume integral of the lift is the restricted one. -/
theorem integral_liftGen_mul (g : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) (ψ : SpatialPoint → ℝ) :
    ∫ z, liftGen g φ z * ψ z ∂(volume : Measure SpatialPoint)
      = ∫ z, liftGen g φ z * ψ z ∂KWA3SliceMeasure.spatialMeasure := by
  rw [spatialMeasure_eq]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [liftGen_eq_zero_of_not_mem g φ hz, zero_mul])

theorem integral_mul_liftGen (g : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) (ψ : SpatialPoint → ℝ) :
    ∫ z, ψ z * liftGen g φ z ∂(volume : Measure SpatialPoint)
      = ∫ z, ψ z * liftGen g φ z ∂KWA3SliceMeasure.spatialMeasure := by
  rw [spatialMeasure_eq]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [liftGen_eq_zero_of_not_mem g φ hz, mul_zero])

/-- **Lebesgue bridge** for the squared lift. -/
theorem lintegral_liftGen_sq (g : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) :
    ∫⁻ z, ENNReal.ofReal (liftGen g φ z ^ 2) ∂(volume : Measure SpatialPoint)
      = ∫⁻ z, ENNReal.ofReal (liftGen g φ z ^ 2) ∂KWA3SliceMeasure.spatialMeasure := by
  rw [spatialMeasure_eq]
  symm
  refine setLIntegral_eq_of_support_subset (fun z hz => ?_)
  by_contra h
  apply hz
  show ENNReal.ofReal (liftGen g φ z ^ 2) = 0
  rw [liftGen_eq_zero_of_not_mem g φ h]
  simp

/-- The core lift specialisations. -/
theorem integral_coreShell_mul (R : ℝ) (s : Slot) (ψ : SpatialPoint → ℝ) :
    ∫ z, coreShell v R s z * ψ z ∂(volume : Measure SpatialPoint)
      = ∫ z, coreShell v R s z * ψ z ∂KWA3SliceMeasure.spatialMeasure :=
  integral_liftGen_mul η₀ (coreProfile v R s) ψ

theorem integral_mul_coreShell (R : ℝ) (s : Slot) (ψ : SpatialPoint → ℝ) :
    ∫ z, ψ z * coreShell v R s z ∂(volume : Measure SpatialPoint)
      = ∫ z, ψ z * coreShell v R s z ∂KWA3SliceMeasure.spatialMeasure :=
  integral_mul_liftGen η₀ (coreProfile v R s) ψ

/-! ## The core profile as an actual angular `L²` element -/

theorem coreProfile_continuous (hv : SliceCore v) (R : ℝ) (s : Slot) :
    Continuous (coreProfile v R s) :=
  (sliceCoefficient_core v hv s).1.continuous.comp (polarR_continuous_dir R)

theorem coreProfile_measurable (hv : SliceCore v) (R : ℝ) (s : Slot) :
    Measurable (coreProfile v R s) :=
  (coreProfile_continuous hv R s).measurable

theorem coreProfile_memLp (hv : SliceCore v) (R : ℝ) (s : Slot) :
    MemLp (coreProfile v R s) 2 σplus :=
  (coreProfile_continuous hv R s).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The actual `Lp ℝ 2 σplus` element of the slot-`s` core profile. -/
noncomputable def coreProfileLp (hv : SliceCore v) (R : ℝ) (s : Slot) : Lp ℝ 2 σplus :=
  (coreProfile_memLp hv R s).toLp _

theorem coreProfileLp_ae_eq (hv : SliceCore v) (R : ℝ) (s : Slot) :
    (coreProfileLp hv R s : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus] coreProfile v R s :=
  MemLp.coeFn_toLp _

/-- **Equality to the exact accepted lift.**  The accepted batch-007 `L²` lift of the core profile
is `spatialMeasure`-a.e. the smooth function `coreShell v R s`. -/
theorem liftV₀_coreProfileLp_ae_eq (hv : SliceCore v) (R : ℝ) (s : Slot) :
    (liftV₀ (coreProfileLp hv R s) : SpatialPoint → ℝ)
      =ᵐ[KWA3SliceMeasure.spatialMeasure] coreShell v R s := by
  have h1 := liftVLp_ae_eq η₀_admissible (coreProfileLp hv R s)
  have h2 : rep (coreProfileLp hv R s) =ᵐ[σplus] coreProfile v R s :=
    (rep_ae_eq _).symm.trans (coreProfileLp_ae_eq hv R s)
  have h3 := liftGen_ae_eq_of_ae_eq η₀_admissible.measurable (rep_measurable _)
    (coreProfile_measurable hv R s) h2
  exact h1.trans h3

/-! ## The full-volume `L²` element of the smooth lift -/

theorem coreShell_memLp_volume (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    MemLp (coreShell v R s) 2 (volume : Measure SpatialPoint) :=
  (coreShell_contDiff hv hR s).continuous.memLp_of_hasCompactSupport
    (coreShell_hasCompactSupport R s)

/-- The smooth core lift as an element of the **full-volume** `Lp ℝ 2 volume`. -/
noncomputable def coreShellLp (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    Lp ℝ 2 (volume : Measure SpatialPoint) :=
  (coreShell_memLp_volume hv hR s).toLp _

theorem coreShellLp_ae_eq (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    (coreShellLp hv hR s : SpatialPoint → ℝ) =ᵐ[(volume : Measure SpatialPoint)] coreShell v R s :=
  MemLp.coeFn_toLp _

/-- **Full-volume norm bridge.**  The full-volume `L²` norm of the smooth lift equals the accepted
restricted-measure lift norm. -/
theorem norm_sq_coreShellLp (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ‖coreShellLp hv hR s‖ ^ 2 = ‖liftV₀ (coreProfileLp hv R s)‖ ^ 2 := by
  rw [norm_sq_eq_lintegral, norm_sq_eq_lintegral]
  congr 1
  have e1 : ∫⁻ z, ENNReal.ofReal ((coreShellLp hv hR s : SpatialPoint → ℝ) z ^ 2)
        ∂(volume : Measure SpatialPoint)
      = ∫⁻ z, ENNReal.ofReal (coreShell v R s z ^ 2) ∂(volume : Measure SpatialPoint) :=
    lintegral_congr_ae ((coreShellLp_ae_eq hv hR s).mono fun z hz => by simp only [hz])
  have e2 : ∫⁻ z, ENNReal.ofReal ((liftV₀ (coreProfileLp hv R s) : SpatialPoint → ℝ) z ^ 2)
        ∂KWA3SliceMeasure.spatialMeasure
      = ∫⁻ z, ENNReal.ofReal (coreShell v R s z ^ 2) ∂KWA3SliceMeasure.spatialMeasure :=
    lintegral_congr_ae ((liftV₀_coreProfileLp_ae_eq hv R s).mono fun z hz => by simp only [hz])
  rw [e1, e2]
  exact lintegral_liftGen_sq η₀ (coreProfile v R s)

/-- With the accepted constant: `‖coreShellLp‖² = cV η₀ · ‖coreProfileLp‖²`. -/
theorem norm_sq_coreShellLp_eq_cV (hv : SliceCore v) {R : ℝ} (hR : 0 < R) (s : Slot) :
    ‖coreShellLp hv hR s‖ ^ 2 = cV η₀ * ‖coreProfileLp hv R s‖ ^ 2 := by
  rw [norm_sq_coreShellLp, norm_sq_liftV₀]

end KWAngularCoreShell

#print axioms KWAngularCoreShell.integral_liftGen_mul
#print axioms KWAngularCoreShell.lintegral_liftGen_sq
#print axioms KWAngularCoreShell.liftV₀_coreProfileLp_ae_eq
#print axioms KWAngularCoreShell.norm_sq_coreShellLp_eq_cV
