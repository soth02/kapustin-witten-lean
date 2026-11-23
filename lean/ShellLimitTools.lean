import CAngularCoreShellBridge
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Ninth batch, helper B: limit tools for the core-shell pairing argument

Three independent facts consumed by the parent's limit equation:

* the radial constant of the derivative bump, `cVE (deriv η₀) = ∫_{r>0} r² η₀'(r)²`, is finite
  (continuity, compact support in `[1,2]`, an explicit sup bound), so the `η₀'` term of the coordinate
  derivative is an actual `liftGenLp` element with the accepted norm/convergence transport;
* the equator hyperplane `{q | q 2 = 0}` is Lebesgue-null (a proper submodule, `addHaar_submodule`),
  which lets the derivative identity be stated `volume`-a.e. across the zero extension;
* test separation on the restricted measure `spatialMeasure = volume.restrict spatialH`: an `L²`
  function with zero pairing against every smooth compactly supported test is a.e. zero
  (`ae_eq_zero_of_integral_contDiff_smul_eq_zero` on the locally finite restricted measure).

No null-limit, closability, graph or existence statement is made here. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularNullLimit

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWRegularityImports
open KWAngularCoreShell
open scoped ContDiff ENNReal Classical

/-! ## 1. The derivative bump: continuity, support, finite radial constant -/

theorem deriv_η₀_continuous : Continuous (deriv η₀) :=
  η₀_smooth.continuous_deriv (by simp)

theorem deriv_η₀_measurable : Measurable (deriv η₀) :=
  deriv_η₀_continuous.measurable

theorem tsupport_η₀_subset : tsupport η₀ ⊆ Icc (1:ℝ) 2 := by
  have h1 : Function.support η₀ ⊆ Ioo (1:ℝ) 2 := fun r hr => η₀_admissible.support_subset r hr
  calc tsupport η₀ = closure (Function.support η₀) := rfl
    _ ⊆ closure (Ioo (1:ℝ) 2) := closure_mono h1
    _ = Icc (1:ℝ) 2 := closure_Ioo (by norm_num : (1:ℝ) ≠ 2)

theorem η₀_hasCompactSupport : HasCompactSupport η₀ :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (fun r hr => Ioo_subset_Icc_self (η₀_admissible.support_subset r hr))

theorem deriv_η₀_eq_zero_of_not_mem {r : ℝ} (hr : r ∉ Icc (1:ℝ) 2) : deriv η₀ r = 0 := by
  by_contra h
  exact hr (tsupport_η₀_subset (support_deriv_subset h))

/-- **Finite radial constant of the derivative bump.** -/
theorem cVE_deriv_η₀_lt_top : cVE (deriv η₀) < (⊤ : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := deriv_η₀_continuous.bounded_above_of_compact_support η₀_hasCompactSupport.deriv
  have hle : ∀ r, ENNReal.ofReal (r ^ 2 * deriv η₀ r ^ 2)
      ≤ (Icc (1:ℝ) 2).indicator (fun _ => ENNReal.ofReal (4 * C ^ 2)) r := by
    intro r
    by_cases hr : r ∈ Icc (1:ℝ) 2
    · rw [indicator_of_mem hr]
      have h1 : r ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2]
      have h2 : deriv η₀ r ^ 2 ≤ C ^ 2 := by
        have := hC r
        rw [Real.norm_eq_abs] at this
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h3 : r ^ 2 * deriv η₀ r ^ 2 ≤ 4 * C ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      exact ENNReal.ofReal_le_ofReal h3
    · rw [indicator_of_not_mem hr, deriv_η₀_eq_zero_of_not_mem hr]
      simp
  calc cVE (deriv η₀)
      ≤ ∫⁻ r in Ioi (0:ℝ), (Icc (1:ℝ) 2).indicator (fun _ => ENNReal.ofReal (4 * C ^ 2)) r :=
        lintegral_mono hle
    _ ≤ ENNReal.ofReal (4 * C ^ 2) * (volume.restrict (Ioi (0:ℝ))) (Icc (1:ℝ) 2) :=
        lintegral_indicator_const_le _ _
    _ ≤ ENNReal.ofReal (4 * C ^ 2) * volume (Icc (1:ℝ) 2) := by
        rw [Measure.restrict_apply measurableSet_Icc]
        exact mul_le_mul_left' (measure_mono inter_subset_left) _
    _ < (⊤ : ℝ≥0∞) := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-! ## 2. The equator hyperplane is Lebesgue-null -/

theorem volume_height_zero : (volume : Measure SpatialPoint) {q | q 2 = 0} = 0 := by
  haveI : IsAddHaarMeasure (volume : Measure SpatialPoint) := isAddHaarMeasure_volume_pi (Fin 3)
  have hset : ({q : SpatialPoint | q 2 = 0} : Set SpatialPoint)
      = (LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) : Set (Fin 3 → ℝ)) := by
    ext q; simp [LinearMap.mem_ker]
  have hne : LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro h
    have hmem : (Pi.single 2 (1:ℝ) : Fin 3 → ℝ) ∈ LinearMap.ker (LinearMap.proj 2 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) := by
      rw [h]; exact Submodule.mem_top
    simp [LinearMap.mem_ker] at hmem
  rw [hset]
  exact Measure.addHaar_submodule volume _ hne

/-! ## 3. Smooth compactly supported tests are `L²` for both measures -/

theorem memLp_two_volume_of_smooth {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) : MemLp ψ 2 (volume : Measure SpatialPoint) :=
  hψ.continuous.memLp_of_hasCompactSupport hψc

theorem memLp_two_spatialMeasure_of_smooth {ψ : SpatialPoint → ℝ} (hψ : ContDiff ℝ (∞ : WithTop ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) : MemLp ψ 2 KWA3SliceMeasure.spatialMeasure := by
  rw [spatialMeasure_eq]
  exact (memLp_two_volume_of_smooth hψ hψc).restrict spatialH

/-! ## 4. Test separation on the restricted measure -/

/-- **Test separation.**  An `L²(spatialMeasure)` function whose pairing with every smooth compactly
supported test on the physical carrier vanishes is `spatialMeasure`-a.e. zero.  The restricted measure is
locally finite (restriction of Lebesgue, finite on compacts), so Mathlib's distribution-theoretic
separation applies to it directly; no assumed separation, no assumed integrability beyond `L²`. -/
theorem ae_eq_zero_of_integral_smooth_mul_eq_zero {g : SpatialPoint → ℝ}
    (hg : MemLp g 2 KWA3SliceMeasure.spatialMeasure)
    (h : ∀ ψ : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      ∫ q, g q * ψ q ∂KWA3SliceMeasure.spatialMeasure = 0) :
    g =ᵐ[KWA3SliceMeasure.spatialMeasure] 0 := by
  have hloc : LocallyIntegrable g KWA3SliceMeasure.spatialMeasure := by
    rw [spatialMeasure_eq] at hg ⊢
    exact hg.locallyIntegrable (by norm_num)
  have key : ∀ (ψ : SpatialPoint → ℝ), ContDiff ℝ (∞ : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      ∫ q, ψ q • g q ∂KWA3SliceMeasure.spatialMeasure = 0 := by
    intro ψ hψ hψc
    rw [← h ψ hψ hψc]
    exact integral_congr_ae (Eventually.of_forall fun q => by simp [smul_eq_mul, mul_comm])
  exact ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc key

end KWAngularNullLimit

#print axioms KWAngularNullLimit.deriv_η₀_continuous
#print axioms KWAngularNullLimit.deriv_η₀_measurable
#print axioms KWAngularNullLimit.deriv_η₀_eq_zero_of_not_mem
#print axioms KWAngularNullLimit.cVE_deriv_η₀_lt_top
#print axioms KWAngularNullLimit.volume_height_zero
#print axioms KWAngularNullLimit.memLp_two_volume_of_smooth
#print axioms KWAngularNullLimit.memLp_two_spatialMeasure_of_smooth
#print axioms KWAngularNullLimit.ae_eq_zero_of_integral_smooth_mul_eq_zero
