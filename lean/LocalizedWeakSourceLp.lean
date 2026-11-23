import LocalizedWeakSource
import ActualWeakForceL8

noncomputable section
set_option autoImplicit false
namespace KWLocalizedWeakSource
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWWeakClifford KWActualWeakForceEight
open MeasureTheory Set Filter
open scoped ENNReal

theorem compact_smul_memLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (mu : Measure Point) (K : Set Point) (hK : IsCompact K) (q : ℝ≥0∞)
    (f : Point→E) (hf : MemLp f q (mu.restrict K))
    (a : Point→ℝ) (ha : Continuous a) :
    MemLp (fun p=>a p • f p) q (mu.restrict K) := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  apply hf.of_le_mul (ha.aestronglyMeasurable.smul hf.1)
  filter_upwards [ae_restrict_mem hK.measurableSet] with p hp
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hM p hp) (norm_nonneg _)

theorem localizedSource_compact (chi : Point→ℝ) (hchi : scalarTest chi) (B v : Correction) :
    HasCompactSupport (localizedSource chi B v) := by
  exact hchi.2.1.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (localizedSource_support chi hchi B v) (isClosed_tsupport chi))

/-- The constructed source is globally L8, once the same actual field is
L16 on the cutoff support. The force is the literal nonlinear force. -/
theorem actual_localized_source_memLp (d : Data) (s : Amplitude) (nu : ℝ)
    (hnu : 0≤nu) (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (chi : Point→ℝ) (hchi : scalarTest chi)
    (hu : MemLp (fieldVector (physicalField d s nu X)) 16
      (volume.restrict (tsupport chi))) :
    MemLp (localizedSource chi (approximation d s) (physicalField d s nu X)) 8 volume := by
  let K := tsupport chi
  have hK : IsCompact K := hchi.2.1
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  have hu8 : MemLp (fieldVector (physicalField d s nu X)) 8 (volume.restrict K) :=
    hu.mono_exponent (by norm_num)
  have hm : halfSpaceMeasure.restrict K=volume.restrict K :=
    Measure.restrict_restrict_of_subset hchi.2.2
  have huH : MemLp (fieldVector (physicalField d s nu X)) 16 (halfSpaceMeasure.restrict K) := by
    rwa [hm]
  have hf := compact_actual_force_memLp_eight (approximation d s) (physicalField d s nu X)
    K hK huH (he.2.2.2.2.1.continuousOn.mono hchi.2.2)
      (he.2.2.2.2.2.1.continuousOn.mono hchi.2.2)
  rw [hm] at hf
  have hcf := compact_smul_memLp volume K hK 8 _ hf chi hchi.1.continuous
  have hs : MemLp (cutoffSymbol chi (physicalField d s nu X)) 8 (volume.restrict K) := by
    exact memLp_finset_sum Finset.univ fun i _=>
      (axisMap i).comp_memLp' (compact_smul_memLp volume K hK 8 _ hu8
        (D chi i) (D_smooth chi hchi.1 i).continuous)
  have hh : MemLp (localizedSource chi (approximation d s) (physicalField d s nu X))
      8 (volume.restrict K) := hcf.add hs
  have hg := (memLp_indicator_iff_restrict hK.measurableSet).mpr hh
  rwa [Set.indicator_eq_self.2 (localizedSource_support chi hchi _ _)] at hg

theorem localized_source_component_memLp (chi : Point→ℝ) (B v : Correction)
    (h : MemLp (localizedSource chi B v) 8 volume) (r : Fin 8) (k : Fin 3) :
    MemLp (fun p=>localizedSource chi B v p (r,k)) 8 volume :=
  (PiLp.proj (𝕜:=ℝ) 2 (fun _ : Fin 8×Fin 3=>ℝ) (r,k)).comp_memLp' h

end KWLocalizedWeakSource
