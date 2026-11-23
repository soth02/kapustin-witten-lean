import CAngularShellNorm
import PolarInverse

/-! # Seventh batch: actual Cartesian L² shell lifts

Plan 007 asks for the **Cartesian** form of the accepted polar shell identities
(`KWAngularShellNorm.lintegral_shell_deriv_polar` / `lintegral_shell_value_polar`): actual
functions on the physical carrier `SpatialPoint`, actual `spatialMeasure` (Lebesgue restricted
to the upper half-space `spatialH`), actual `σplus`, with the radial Jacobian `ρ²` and both
restrictions kept explicit.  For a radial profile `η` and an angular profile `φ` on the sphere:

* value lift        `liftV η φ q = η(rad q) · φ(dirOf q)`            on `spatialH`, `0` elsewhere;
* derivative lift   `liftD η φ q = η(rad q)/rad q · φ(dirOf q)`      on `spatialH`, `0` elsewhere,

where `rad` is the Euclidean radius and `dirOf` the accepted inverse-polar direction map
(`CCorePolarSupport`, `PolarInverse`).  Both are instances of `liftGen g φ` with `g = η` and
`g = η/ρ`.  Proved here for **arbitrary measurable** `φ` (no smoothness, no support hypothesis):

* Cartesian identities `∫ (liftV η φ)² dspatialMeasure = (∫_{r>0} r² η²) · ∫ φ² dσplus` and
  `∫ (liftD η φ)² dspatialMeasure = (∫_{r>0} η²) · ∫ φ² dσplus`, as `ℝ≥0∞` integrals;
* finiteness and strict positivity of the radial constants for an admissible bump
  (continuous, supported in `(1,2)`, bounded by one, not identically zero);
* representative independence: a.e.-equal angular profiles give a.e.-equal lifts;
* the actual `Lp ℝ 2 spatialMeasure` elements of the lifts of an arbitrary `Lp ℝ 2 σplus`
  element (through its measurable representative), with the **real** norm identities
  `‖liftV φ‖² = cV · ‖φ‖²`, `‖liftD φ‖² = cD · ‖φ‖²`, `cV = (∫ r² η²).toReal`,
  `cD = (∫ η²).toReal`.

Not here: the linear/continuous map packaging and the convergence consumer
(`CAngularShellLiftMap`), the concrete smooth bump instance (`CAngularShellBump`), smoothness of
the lift, any derivative identity, closability, or any KW operator.
-/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularShellLift

open MeasureTheory Measure Set Metric Filter
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWCorePolarSupport
open KWCReview008Completion KWAngularCarrier KWAngularShellNorm
open scoped ENNReal Classical

/-! ## The lifts as actual functions on the physical carrier -/

/-- Generic radial-times-angular lift: `g(rad q) · φ(dirOf q)` on the upper half-space
`spatialH`, zero elsewhere. -/
noncomputable def liftGen (g : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) (z : SpatialPoint) : ℝ :=
  if hz : z ∈ spatialH then g (rad z) * φ (dirOf z hz) else 0

/-- **Value lift** `Lη φ(q) = η(‖q‖) φ(q/‖q‖)` (zero outside the upper half-space). -/
noncomputable def liftV (η : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) : SpatialPoint → ℝ := liftGen η φ

/-- **Derivative lift** `Dη φ(q) = η(‖q‖)/‖q‖ · φ(q/‖q‖)` (zero outside the upper half-space). -/
noncomputable def liftD (η : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) : SpatialPoint → ℝ :=
  liftGen (fun r => η r / r) φ

theorem liftV_apply (η : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) (z : SpatialPoint) :
    liftV η φ z = if hz : z ∈ spatialH then η (rad z) * φ (dirOf z hz) else 0 := rfl

theorem liftD_apply (η : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) (z : SpatialPoint) :
    liftD η φ z = if hz : z ∈ spatialH then η (rad z) / rad z * φ (dirOf z hz) else 0 := rfl

theorem measurableSet_spatialH : MeasurableSet spatialH := by
  have : Continuous fun z : SpatialPoint => z 2 := continuous_apply 2
  simpa [spatialH] using measurableSet_lt measurable_const this.measurable

theorem dirOf_measurable_spatialH : Measurable (fun z : spatialH => dirOf z.1 z.2) :=
  dirOf_measurable

theorem liftGen_measurable {g : ℝ → ℝ} {φ : sphere (0 : E3) 1 → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) : Measurable (liftGen g φ) := by
  have hr : Measurable (fun z : spatialH => rad z.1) := rad_measurable.comp measurable_subtype_coe
  have hf : Measurable (fun z : spatialH => g (rad z.1) * φ (dirOf z.1 z.2)) :=
    (hg.comp hr).mul (hφ.comp dirOf_measurable_spatialH)
  have := Measurable.dite (s := spatialH) hf
    (g := fun _ : (spatialHᶜ : Set SpatialPoint) => (0 : ℝ)) measurable_const measurableSet_spatialH
  exact this

theorem liftV_measurable {η : ℝ → ℝ} {φ : sphere (0 : E3) 1 → ℝ}
    (hη : Measurable η) (hφ : Measurable φ) : Measurable (liftV η φ) :=
  liftGen_measurable hη hφ

theorem liftD_measurable {η : ℝ → ℝ} {φ : sphere (0 : E3) 1 → ℝ}
    (hη : Measurable η) (hφ : Measurable φ) : Measurable (liftD η φ) :=
  liftGen_measurable (hη.div measurable_id) hφ

/-- Pointwise linearity of the lift in the angular profile. -/
theorem liftGen_sub (g : ℝ → ℝ) (φ ψ : sphere (0 : E3) 1 → ℝ) (z : SpatialPoint) :
    liftGen g (φ - ψ) z = liftGen g φ z - liftGen g ψ z := by
  unfold liftGen
  split_ifs <;> simp [mul_sub]

/-! ## Evaluation along the accepted polar map -/

theorem polarR_mem_spatialH {r : ℝ} (hr : 0 < r) {ω : sphere (0 : E3) 1} (hω : ω ∈ Splus) :
    polarR r ω ∈ spatialH := by
  show 0 < polar (ω, ⟨r, hr⟩) 2
  exact polar_height_pos hω

/-- On the polar image the lift is literally `g(r) φ(ω)`: the accepted inverse laws
`rad_polarR` and `dirOf_polar` identify radius and direction. -/
theorem liftGen_polarR (g : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) {r : ℝ} (hr : 0 < r)
    {ω : sphere (0 : E3) 1} (hω : ω ∈ Splus) :
    liftGen g φ (polarR r ω) = g r * φ ω := by
  have hz := polarR_mem_spatialH hr hω
  unfold liftGen
  rw [dif_pos hz, rad_polarR hr ω, dirOf_polar hr ω hz]

theorem liftV_polarR (η : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) {r : ℝ} (hr : 0 < r)
    {ω : sphere (0 : E3) 1} (hω : ω ∈ Splus) :
    liftV η φ (polarR r ω) = η r * φ ω := liftGen_polarR η φ hr hω

theorem liftD_polarR (η : ℝ → ℝ) (φ : sphere (0 : E3) 1 → ℝ) {r : ℝ} (hr : 0 < r)
    {ω : sphere (0 : E3) 1} (hω : ω ∈ Splus) :
    liftD η φ (polarR r ω) = η r * φ ω / r := by
  rw [liftD, liftGen_polarR _ φ hr hω, div_mul_eq_mul_div]

/-! ## The Cartesian identities (ℝ≥0∞ form, arbitrary measurable profiles) -/

/-- Transport of the squared lift through the accepted physical polar formula: the Jacobian
`r²` and both restrictions (`Ioi 0`, `Splus`) appear explicitly. -/
theorem lintegral_liftGen_sq_polar {g : ℝ → ℝ} {φ : sphere (0 : E3) 1 → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) :
    ∫⁻ z, ENNReal.ofReal (liftGen g φ z ^ 2) ∂KWA3SliceMeasure.spatialMeasure
      = ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2) *
          ∫⁻ ω in Splus, ENNReal.ofReal ((g r * φ ω) ^ 2) ∂(volume : Measure E3).toSphere := by
  rw [lintegral_spatialMeasure_polar _ ((liftGen_measurable hg hφ).pow_const 2).ennreal_ofReal]
  refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun r hr => ?_)
  congr 1
  refine setLIntegral_congr_fun measurableSet_Splus (Eventually.of_forall fun ω hω => ?_)
  rw [liftGen_polarR g φ (mem_Ioi.mp hr) hω]

/-- Radial constant of the value lift, `∫_{r>0} r² η(r)²` (may be `∞` in general). -/
noncomputable def cVE (η : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (r ^ 2 * η r ^ 2)

/-- Radial constant of the derivative lift, `∫_{r>0} η(r)²` (may be `∞` in general). -/
noncomputable def cDE (η : ℝ → ℝ) : ℝ≥0∞ := ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (η r ^ 2)

/-- **Cartesian value identity.** -/
theorem lintegral_liftV_sq {η : ℝ → ℝ} {φ : sphere (0 : E3) 1 → ℝ}
    (hη : Measurable η) (hφ : Measurable φ) :
    ∫⁻ z, ENNReal.ofReal (liftV η φ z ^ 2) ∂KWA3SliceMeasure.spatialMeasure
      = cVE η * ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus := by
  rw [liftV, lintegral_liftGen_sq_polar hη hφ, lintegral_shell_value_polar η φ hη hφ, cVE]

/-- **Cartesian derivative identity.**  The shell divisor `1/‖q‖` is squared against the
Jacobian `r²` and cancels exactly: the radial constant is `∫ η²`, not `∫ r² η²`. -/
theorem lintegral_liftD_sq {η : ℝ → ℝ} {φ : sphere (0 : E3) 1 → ℝ}
    (hη : Measurable η) (hφ : Measurable φ) :
    ∫⁻ z, ENNReal.ofReal (liftD η φ z ^ 2) ∂KWA3SliceMeasure.spatialMeasure
      = cDE η * ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus := by
  have hg : Measurable fun r => η r / r := hη.div measurable_id
  rw [liftD, lintegral_liftGen_sq_polar hg hφ, cDE, ← lintegral_shell_deriv_polar η φ hη hφ]
  simp_rw [div_mul_eq_mul_div]

/-- The generic radial constant `∫ r² g²` specialises to `cDE η` for `g = η/r`. -/
theorem cVE_div_eq_cDE (η : ℝ → ℝ) : cVE (fun r => η r / r) = cDE η := by
  unfold cVE cDE
  refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun r hr => ?_)
  have hr0 : r ≠ 0 := (mem_Ioi.mp hr).ne'
  congr 1
  rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 hr0)]

/-! ## Admissible bumps: finite, strictly positive constants -/

/-- An admissible radial bump: continuous, supported in the open shell `(1,2)`, bounded by one,
not identically zero.  (A concrete `C^∞` instance is built in `CAngularShellBump`.) -/
structure AdmissibleBump (η : ℝ → ℝ) : Prop where
  continuous : Continuous η
  support_subset : ∀ r, η r ≠ 0 → r ∈ Ioo (1:ℝ) 2
  abs_le_one : ∀ r, |η r| ≤ 1
  nonzero : ∃ r, η r ≠ 0

variable {η : ℝ → ℝ}

theorem AdmissibleBump.measurable (h : AdmissibleBump η) : Measurable η :=
  h.continuous.measurable

theorem AdmissibleBump.measurable_div (h : AdmissibleBump η) : Measurable fun r => η r / r :=
  h.measurable.div measurable_id

theorem AdmissibleBump.sq_le_one (h : AdmissibleBump η) (r : ℝ) : η r ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).mpr (h.abs_le_one r)

theorem AdmissibleBump.eq_zero_of_not_mem (h : AdmissibleBump η) {r : ℝ}
    (hr : r ∉ Ioo (1:ℝ) 2) : η r = 0 := by
  by_contra hne
  exact hr (h.support_subset r hne)

theorem cDE_lt_top (h : AdmissibleBump η) : cDE η < ∞ := by
  have hle : ∀ r, ENNReal.ofReal (η r ^ 2) ≤ (Ioo (1:ℝ) 2).indicator (fun _ => (1:ℝ≥0∞)) r := by
    intro r
    by_cases hr : r ∈ Ioo (1:ℝ) 2
    · rw [indicator_of_mem hr]
      exact ENNReal.ofReal_le_one.mpr (h.sq_le_one r)
    · rw [indicator_of_not_mem hr, h.eq_zero_of_not_mem hr]
      simp
  calc cDE η ≤ ∫⁻ r in Ioi (0:ℝ), (Ioo (1:ℝ) 2).indicator (fun _ => (1:ℝ≥0∞)) r :=
        lintegral_mono hle
    _ ≤ 1 * (volume.restrict (Ioi (0:ℝ))) (Ioo (1:ℝ) 2) := lintegral_indicator_const_le _ _
    _ ≤ 1 * volume (Ioo (1:ℝ) 2) := by
        rw [Measure.restrict_apply measurableSet_Ioo]
        exact mul_le_mul_left' (measure_mono inter_subset_left) _
    _ < ∞ := by rw [Real.volume_Ioo, one_mul]; exact ENNReal.ofReal_lt_top

theorem cVE_lt_top (h : AdmissibleBump η) : cVE η < ∞ := by
  have hle : ∀ r, ENNReal.ofReal (r ^ 2 * η r ^ 2)
      ≤ (Ioo (1:ℝ) 2).indicator (fun _ => (4:ℝ≥0∞)) r := by
    intro r
    by_cases hr : r ∈ Ioo (1:ℝ) 2
    · rw [indicator_of_mem hr]
      have h1 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
      have h2 : r ^ 2 * η r ^ 2 ≤ 4 :=
        (mul_le_mul_of_nonneg_left (h.sq_le_one r) (sq_nonneg r)).trans (by linarith)
      calc ENNReal.ofReal (r ^ 2 * η r ^ 2) ≤ ENNReal.ofReal 4 := ENNReal.ofReal_le_ofReal h2
        _ = 4 := by norm_num
    · rw [indicator_of_not_mem hr, h.eq_zero_of_not_mem hr]
      simp
  calc cVE η ≤ ∫⁻ r in Ioi (0:ℝ), (Ioo (1:ℝ) 2).indicator (fun _ => (4:ℝ≥0∞)) r :=
        lintegral_mono hle
    _ ≤ 4 * (volume.restrict (Ioi (0:ℝ))) (Ioo (1:ℝ) 2) := lintegral_indicator_const_le _ _
    _ ≤ 4 * volume (Ioo (1:ℝ) 2) := by
        rw [Measure.restrict_apply measurableSet_Ioo]
        exact mul_le_mul_left' (measure_mono inter_subset_left) _
    _ < ∞ := by
        rw [Real.volume_Ioo]
        exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top

/-- **Strict positivity of the derivative constant.** -/
theorem cDE_pos (h : AdmissibleBump η) : 0 < cDE η := by
  rw [cDE, lintegral_pos_iff_support (h.measurable.pow_const 2).ennreal_ofReal]
  have hsub : Function.support η ⊆ Function.support fun r => ENNReal.ofReal (η r ^ 2) := by
    intro r hr
    have hne : η r ≠ 0 := hr
    have : 0 < η r ^ 2 := by positivity
    exact (ENNReal.ofReal_pos.mpr this).ne'
  have hopen : IsOpen (Function.support η) := h.continuous.isOpen_support
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.restrict_apply hopen.measurableSet, inter_eq_self_of_subset_left ?_]
  · exact hopen.measure_pos volume h.nonzero
  · intro r hr
    exact lt_trans one_pos (h.support_subset r hr).1

theorem cVE_pos (h : AdmissibleBump η) : 0 < cVE η := by
  have hm : Measurable fun r : ℝ => ENNReal.ofReal (r ^ 2 * η r ^ 2) :=
    ((measurable_id.pow_const 2).mul (h.measurable.pow_const 2)).ennreal_ofReal
  rw [cVE, lintegral_pos_iff_support hm]
  have hsub : Function.support η ⊆ Function.support fun r => ENNReal.ofReal (r ^ 2 * η r ^ 2) := by
    intro r hr
    have hne : η r ≠ 0 := hr
    have hr0 : r ≠ 0 := (lt_trans one_pos (h.support_subset r hne).1).ne'
    have : 0 < r ^ 2 * η r ^ 2 := by positivity
    exact (ENNReal.ofReal_pos.mpr this).ne'
  have hopen : IsOpen (Function.support η) := h.continuous.isOpen_support
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.restrict_apply hopen.measurableSet, inter_eq_self_of_subset_left ?_]
  · exact hopen.measure_pos volume h.nonzero
  · intro r hr
    exact lt_trans one_pos (h.support_subset r hr).1

/-- The real constants of the plan: `cV = ∫ r² η²`, `cD = ∫ η²` (as `toReal` of the finite
`ℝ≥0∞` integrals). -/
noncomputable def cV (η : ℝ → ℝ) : ℝ := (cVE η).toReal
noncomputable def cD (η : ℝ → ℝ) : ℝ := (cDE η).toReal

theorem cD_pos (h : AdmissibleBump η) : 0 < cD η :=
  ENNReal.toReal_pos (cDE_pos h).ne' (cDE_lt_top h).ne

theorem cV_pos (h : AdmissibleBump η) : 0 < cV η :=
  ENNReal.toReal_pos (cVE_pos h).ne' (cVE_lt_top h).ne

/-! ## Representative independence -/

/-- A profile vanishing `σplus`-a.e. lifts to a function vanishing `spatialMeasure`-a.e.
(Derived from the Cartesian identity, so it needs no separate null-set transport.) -/
theorem liftGen_ae_eq_zero {g : ℝ → ℝ} {φ : sphere (0 : E3) 1 → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) (hφ0 : φ =ᵐ[σplus] 0) :
    liftGen g φ =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 := by
  have h0 : ∫⁻ z, ENNReal.ofReal (liftGen g φ z ^ 2) ∂KWA3SliceMeasure.spatialMeasure = 0 := by
    rw [lintegral_liftGen_sq_polar hg hφ, lintegral_shell_value_polar g φ hg hφ]
    have : ∫⁻ ω, ENNReal.ofReal (φ ω ^ 2) ∂σplus = 0 := by
      rw [lintegral_eq_zero_iff (hφ.pow_const 2).ennreal_ofReal]
      exact hφ0.mono fun ω hω => by simp [hω]
    rw [this, mul_zero]
  rw [lintegral_eq_zero_iff ((liftGen_measurable hg hφ).pow_const 2).ennreal_ofReal] at h0
  exact h0.mono fun z hz => by
    have h1 : liftGen g φ z ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 hz
    exact (pow_eq_zero_iff two_ne_zero).1 (le_antisymm h1 (sq_nonneg _))

/-- **Representative independence.** -/
theorem liftGen_ae_eq_of_ae_eq {g : ℝ → ℝ} {φ ψ : sphere (0 : E3) 1 → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) (hψ : Measurable ψ) (h : φ =ᵐ[σplus] ψ) :
    liftGen g φ =ᵐ[KWA3SliceMeasure.spatialMeasure] liftGen g ψ := by
  have h0 : (φ - ψ) =ᵐ[σplus] 0 := h.mono fun ω hω => by simp [hω]
  have := liftGen_ae_eq_zero hg (hφ.sub hψ) h0
  exact this.mono fun z hz => by
    have h1 : liftGen g (φ - ψ) z = 0 := hz
    rw [liftGen_sub] at h1
    exact sub_eq_zero.1 h1

/-! ## The actual `L²` elements and the real norm identities -/

/-- Measurable representative of an angular `L²` element. -/
noncomputable def rep (φ : Lp ℝ 2 σplus) : sphere (0 : E3) 1 → ℝ := (Lp.aestronglyMeasurable φ).mk φ

theorem rep_measurable (φ : Lp ℝ 2 σplus) : Measurable (rep φ) :=
  (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk.measurable

theorem rep_ae_eq (φ : Lp ℝ 2 σplus) : (φ : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus] rep φ :=
  (Lp.aestronglyMeasurable φ).ae_eq_mk

theorem rep_sq_lt_top (φ : Lp ℝ 2 σplus) :
    ∫⁻ ω, ENNReal.ofReal (rep φ ω ^ 2) ∂σplus < ∞ := by
  have h1 : MemLp (rep φ) 2 σplus := (Lp.memLp φ).ae_eq (rep_ae_eq φ)
  have h2 := ((memLp_two_iff_integrable_sq h1.1).1 h1).2
  rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _)] at h2

theorem memLp_liftGen {g : ℝ → ℝ} (hg : Measurable g) (hfin : cVE g < ∞) (φ : Lp ℝ 2 σplus) :
    MemLp (liftGen g (rep φ)) 2 KWA3SliceMeasure.spatialMeasure := by
  have hm := liftGen_measurable hg (rep_measurable φ)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => sq_nonneg _),
    lintegral_liftGen_sq_polar hg (rep_measurable φ),
    lintegral_shell_value_polar g (rep φ) hg (rep_measurable φ)]
  exact ENNReal.mul_lt_top hfin (rep_sq_lt_top φ)

/-- The generic lift as an actual element of `Lp ℝ 2 spatialMeasure`. -/
noncomputable def liftGenLp {g : ℝ → ℝ} (hg : Measurable g) (hfin : cVE g < ∞) (φ : Lp ℝ 2 σplus) :
    Lp ℝ 2 KWA3SliceMeasure.spatialMeasure :=
  (memLp_liftGen hg hfin φ).toLp _

/-- **The actual value lift** in `L²(spatialMeasure)`. -/
noncomputable def liftVLp (h : AdmissibleBump η) (φ : Lp ℝ 2 σplus) : Lp ℝ 2 KWA3SliceMeasure.spatialMeasure :=
  liftGenLp h.measurable (cVE_lt_top h) φ

theorem cVE_div_lt_top (h : AdmissibleBump η) : cVE (fun r => η r / r) < ∞ := by
  rw [cVE_div_eq_cDE]; exact cDE_lt_top h

/-- **The actual derivative lift** in `L²(spatialMeasure)`. -/
noncomputable def liftDLp (h : AdmissibleBump η) (φ : Lp ℝ 2 σplus) : Lp ℝ 2 KWA3SliceMeasure.spatialMeasure :=
  liftGenLp h.measurable_div (cVE_div_lt_top h) φ

theorem liftVLp_ae_eq (h : AdmissibleBump η) (φ : Lp ℝ 2 σplus) :
    (liftVLp h φ : SpatialPoint → ℝ) =ᵐ[KWA3SliceMeasure.spatialMeasure] liftV η (rep φ) :=
  MemLp.coeFn_toLp (memLp_liftGen h.measurable (cVE_lt_top h) φ)

theorem liftDLp_ae_eq (h : AdmissibleBump η) (φ : Lp ℝ 2 σplus) :
    (liftDLp h φ : SpatialPoint → ℝ) =ᵐ[KWA3SliceMeasure.spatialMeasure] liftD η (rep φ) :=
  MemLp.coeFn_toLp (memLp_liftGen h.measurable_div (cVE_div_lt_top h) φ)

/-- Squared `L²` norm as a nonnegative Lebesgue integral (real scalar `L²`). -/
theorem norm_sq_eq_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : Lp ℝ 2 μ) :
    ‖f‖ ^ 2 = (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ).toReal := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have h1 : ∀ x, (@inner ℝ ℝ _ (f x) (f x)) = f x ^ 2 := fun x => by
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  simp_rw [h1]
  exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    ((Lp.aestronglyMeasurable f).aemeasurable.pow_const 2).aestronglyMeasurable

theorem norm_sq_liftGenLp {g : ℝ → ℝ} (hg : Measurable g) (hfin : cVE g < ∞) (φ : Lp ℝ 2 σplus) :
    ‖liftGenLp hg hfin φ‖ ^ 2 = (cVE g).toReal * ‖φ‖ ^ 2 := by
  unfold liftGenLp
  have e1 : ∫⁻ z, ENNReal.ofReal (((memLp_liftGen hg hfin φ).toLp _ : SpatialPoint → ℝ) z ^ 2)
        ∂KWA3SliceMeasure.spatialMeasure
      = ∫⁻ z, ENNReal.ofReal (liftGen g (rep φ) z ^ 2) ∂KWA3SliceMeasure.spatialMeasure :=
    lintegral_congr_ae ((MemLp.coeFn_toLp (memLp_liftGen hg hfin φ)).mono fun z hz => by
      simp only [hz])
  rw [norm_sq_eq_lintegral, norm_sq_eq_lintegral, e1,
    lintegral_liftGen_sq_polar hg (rep_measurable φ),
    lintegral_shell_value_polar g (rep φ) hg (rep_measurable φ), ← cVE, ENNReal.toReal_mul]
  congr 2
  exact lintegral_congr_ae ((rep_ae_eq φ).mono fun ω hω => by simp only [hω])

/-- **Real value-lift norm identity:** `‖Lη φ‖² = cV · ‖φ‖²`. -/
theorem norm_sq_liftVLp (h : AdmissibleBump η) (φ : Lp ℝ 2 σplus) :
    ‖liftVLp h φ‖ ^ 2 = cV η * ‖φ‖ ^ 2 :=
  norm_sq_liftGenLp _ _ φ

/-- **Real derivative-lift norm identity:** `‖Dη φ‖² = cD · ‖φ‖²`, with `0 < cD`. -/
theorem norm_sq_liftDLp (h : AdmissibleBump η) (φ : Lp ℝ 2 σplus) :
    ‖liftDLp h φ‖ ^ 2 = cD η * ‖φ‖ ^ 2 := by
  rw [liftDLp, norm_sq_liftGenLp, cD, cVE_div_eq_cDE]

end KWAngularShellLift

#print axioms KWAngularShellLift.lintegral_liftV_sq
#print axioms KWAngularShellLift.lintegral_liftD_sq
#print axioms KWAngularShellLift.cDE_pos
#print axioms KWAngularShellLift.cDE_lt_top
#print axioms KWAngularShellLift.cVE_lt_top
#print axioms KWAngularShellLift.liftGen_ae_eq_of_ae_eq
#print axioms KWAngularShellLift.norm_sq_liftVLp
#print axioms KWAngularShellLift.norm_sq_liftDLp
#print axioms KWAngularShellLift.cD_pos
