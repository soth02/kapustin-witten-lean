import KerRealJoinObjects796
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! R2 of accepted908 HEADERS: continuous representatives are identified by all compact
smooth test pairings on an open spatial set (Written argument: 905 PROOF section 5).
Route: Mathlib's compact-test separation gives `gs - g = 0` a.e. on `Ω`; continuity on the
open set `Ω` and `IsOpenPosMeasure volume` upgrade this to pointwise equality. -/
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealContinuousRepresentative1019

/-- A coefficient continuous on the open set `Ω`, times a continuous test whose topological
support lies in `Ω`, is continuous on the whole space (zero extension off `tsupport φ`). -/
theorem continuous_mul_of_continuousOn_tsupport
    (Ω : Set SpatialPoint) (hΩ : IsOpen Ω) (h φ : SpatialPoint → ℝ)
    (hh : ContinuousOn h Ω) (hφ : Continuous φ) (hsub : tsupport φ ⊆ Ω) :
    Continuous (fun z => h z * φ z) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ tsupport φ
  · exact (hh.continuousAt (hΩ.mem_nhds (hsub hz))).mul hφ.continuousAt
  · have hev : (fun _ : SpatialPoint => (0 : ℝ)) =ᶠ[𝓝 z] fun y => h y * φ y := by
      refine Filter.eventuallyEq_of_mem ((isClosed_tsupport φ).isOpen_compl.mem_nhds hz) ?_
      intro y hy
      simp only [image_eq_zero_of_nmem_tsupport hy, mul_zero]
    exact continuousAt_const.congr hev

/-- Global integrability of a continuous-on-`Ω` coefficient against an admissible test. -/
theorem integrable_mul_test
    (Ω : Set SpatialPoint) (hΩ : IsOpen Ω) (h φ : SpatialPoint → ℝ)
    (hh : ContinuousOn h Ω) (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hc : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    Integrable (fun z => h z * φ z) := by
  have hcont := continuous_mul_of_continuousOn_tsupport Ω hΩ h φ hh hφ.continuous hsub
  have hcs : HasCompactSupport (fun z => h z * φ z) := by
    have := hc.mul_left (f := h)
    simpa only [Pi.mul_def] using this
  exact hcont.integrable_of_hasCompactSupport hcs

theorem continuous_representative_identification908
    (Ω : Set SpatialPoint) (hΩ : IsOpen Ω) (g gs : SpatialPoint → ℝ)
    (hg : ContinuousOn g Ω) (hgs : ContinuousOn gs Ω)
    (heq : ∀ φ : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ z, gs z * φ z) = ∫ z, g z * φ z) :
    ∀ z ∈ Ω, gs z = g z := by
  have hdiff : ContinuousOn (fun z => gs z - g z) Ω := hgs.sub hg
  have hloc : LocallyIntegrableOn (fun z => gs z - g z) Ω volume :=
    hdiff.locallyIntegrableOn hΩ.measurableSet
  have hae : ∀ᵐ z ∂(volume : Measure SpatialPoint), z ∈ Ω → gs z - g z = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro φ hφ hc hsub
    have hfun : (fun z => φ z • (gs z - g z)) = fun z => gs z * φ z - g z * φ z := by
      funext z
      rw [smul_eq_mul]
      ring
    rw [hfun, integral_sub (integrable_mul_test Ω hΩ gs φ hgs hφ hc hsub)
      (integrable_mul_test Ω hΩ g φ hg hφ hc hsub), heq φ hφ hc hsub, sub_self]
  have hrestr : (fun z => gs z - g z) =ᵐ[(volume : Measure SpatialPoint).restrict Ω]
      fun _ => (0 : ℝ) := by
    rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    exact hae
  have hEq := Measure.eqOn_open_of_ae_eq hrestr hΩ hdiff continuousOn_const
  intro z hz
  have hz0 : gs z - g z = 0 := hEq hz
  linarith

end KerRealContinuousRepresentative1019
