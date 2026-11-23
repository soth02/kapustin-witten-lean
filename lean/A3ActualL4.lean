import A3ActualCarrier
import A2EnergyL4
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
namespace KWA3ActualL4
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWA3SmoothEnergyRepresentative KWA3CutoffBounds KWA3CoreApproximation
open KWA3EnergyCarrier KWA3ActualCarrier KWA3SmoothCoreTools KWA3HalfSpaceCutoff
open KWA2EnergyL4 KWA2CoreL4 MeasureTheory Set Filter
open scoped Topology ENNReal

theorem cutoff_values_eventually_equal (u : Correction) (p : Point) (hp : p ∈ halfSpace) :
    ∀ᶠ n : ℕ in atTop, correctionValue (cutField u n) p = correctionValue u p := by
  filter_upwards [eventually_one p hp] with n hn
  simp [cutField,KWA3StaticCommutator.scalarMultiply,correctionValue,hn]

/-- The L4 extension represents the actual smooth field. The identification
uses the explicit compact sequence from 063; no operator or PDE premise enters. -/
theorem actual_value_represents (u : Correction) (hu : SmoothCorrection u)
    (hf : FiniteEnergy u) :
    (fun p => weightedValueMap 0 (actualCarrier u hu hf) p) =ᵐ[halfSpaceMeasure]
      correctionValue u := by
  have ht := (weightedValueMap 0).continuous.continuousAt.tendsto.comp
    (cutoff_coreElements_tendsto u hu hf)
  obtain ⟨a,ha,hxa⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂halfSpaceMeasure, ∀n,
      weightedValueMap 0 (coreElement 0 (cutField u n) (cutField_core u hu n)) p =
        correctionValue (cutField u n) p := by
    apply ae_all_iff.mpr
    intro n
    simpa only [KWA3NormIntegrals.weightedCorrection_zero] using
      weightedValueMap_represents 0 (cutField u n) (cutField_core u hu n)
  filter_upwards [hxa,hall,ae_restrict_mem halfSpace_open.measurableSet] with p hx he hp
  have hfield : Tendsto (fun n : ℕ => correctionValue (cutField u n) p)
      atTop (𝓝 (correctionValue u p)) :=
    tendsto_const_nhds.congr' ((cutoff_values_eventually_equal u p hp).mono (fun _ h => h.symm))
  have hsame : (fun n => weightedValueMap 0
      (coreElement 0 (cutField u (a n)) (cutField_core u hu (a n))) p) =
      (fun n => correctionValue (cutField u (a n)) p) := funext (fun n => he (a n))
  simp only [Function.comp_apply] at hx
  rw [hsame] at hx
  exact tendsto_nhds_unique hx (hfield.comp ha.tendsto_atTop)

theorem actual_value_memLp (u : Correction) (hu : SmoothCorrection u)
    (hf : FiniteEnergy u) : MemLp (correctionValue u) 4 halfSpaceMeasure := by
  exact (memLp_congr_ae (actual_value_represents u hu hf)).mp
    (Lp.memLp (weightedValueMap 0 (actualCarrier u hu hf)))

theorem actual_value_sobolev (u : Correction) (hu : SmoothCorrection u)
    (hf : FiniteEnergy u) :
    eLpNorm (correctionValue u) 4 halfSpaceMeasure ≤
      (sobolevConstant : ℝ≥0∞) * energy u := by
  have hb := (weightedValueMap 0).le_opNorm (actualCarrier u hu hf)
  have hb' : ‖weightedValueMap 0 (actualCarrier u hu hf)‖ ≤
      (sobolevConstant:ℝ) * ‖actualCarrier u hu hf‖ :=
    hb.trans (mul_le_mul_of_nonneg_right (weightedValueMap_norm 0) (norm_nonneg _))
  have he := ENNReal.ofReal_le_ofReal hb'
  rw [ENNReal.ofReal_mul (show 0 ≤ (sobolevConstant:ℝ) from sobolevConstant.property)] at he
  simpa only [ofReal_norm_eq_enorm,ENNReal.ofReal_coe_nnreal,actualCarrier_enorm,
    Lp.enorm_def,eLpNorm_congr_ae (actual_value_represents u hu hf)] using he

end KWA3ActualL4
