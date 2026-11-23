import A3EndTail

noncomputable section
namespace KWA3EndTailActual
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWMinimumTarget KWTargetBoundary KWA3PhysicalWeakField KWA3EuclideanCoordinates
open KWA3UniformPhysicalL4 KWA3HeightWeightAbsorption KWA3EndTail MeasureTheory Set Filter
open scoped ENNReal Topology

/-- Removing the capped positive-height weight cannot enlarge the L4 norm.
The only sign assumption is the actual exponent's nonnegativity. -/
theorem physical_eLpNorm_le_normalized (d : Data) (s : Amplitude)
    (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    eLpNorm (euclideanState ∘ correctionValue (physicalField d s nu X)) 4 halfSpaceMeasure ≤
      eLpNorm (normalizedPhysicalValue d s nu X) 4 halfSpaceMeasure := by
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp
  have hp0 : 0 < p 3 := hp
  have hw : 0 < weight nu (p 3) := Real.rpow_pos_of_pos (div_pos hp0 (by linarith)) _
  have he : euclideanState (correctionValue (physicalField d s nu X) p) =
      weight nu (p 3) • normalizedPhysicalValue d s nu X p := by
    simp [normalizedPhysicalValue,smul_smul,mul_inv_cancel₀ hw.ne']
  change ‖euclideanState (correctionValue (physicalField d s nu X) p)‖ ≤ _
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one nu (p 3) hnu hp)

/-- Every smooth representative of the original physical carrier has genuine
global L4 membership and a vanishing four-dimensional Euclidean tail. No
equation, inverse, scalar input, amplitude norm bound or extra integrability
hypothesis is used. -/
theorem small_actual_smooth_L4_tail (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ∀ nu : ℝ, 0 ≤ nu → ∀ X : EnergyCarrier nu, ∀ v : Correction,
      SmoothCorrection v →
      correctionValue v =ᵐ[halfSpaceMeasure] correctionValue (physicalField d s nu X) →
      MemLp (euclideanState ∘ correctionValue v) 4 halfSpaceMeasure ∧
      Tendsto (tailL4 (euclideanState ∘ correctionValue v)) atTop (𝓝 0) := by
  obtain ⟨C,hC,rho,hrho,hb⟩ := small_normalized_physical_L4 d hd
  refine ⟨rho,hrho,?_⟩
  intro s hs nu hnu X v hv he
  have hev : euclideanState ∘ correctionValue v =ᵐ[halfSpaceMeasure]
      euclideanState ∘ correctionValue (physicalField d s nu X) := by
    filter_upwards [he] with p hp
    exact congrArg euclideanState hp
  have hnorm : eLpNorm (euclideanState ∘ correctionValue v) 4 halfSpaceMeasure < ⊤ := by
    rw [eLpNorm_congr_ae hev]
    exact ((physical_eLpNorm_le_normalized d s nu hnu X).trans (hb s hs nu X)).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hmem : MemLp (euclideanState ∘ correctionValue v) 4 halfSpaceMeasure :=
    ⟨(euclideanState.continuous.comp_continuousOn hv.continuousOn).aestronglyMeasurable
      KWA3SmoothCoreTools.halfSpace_open.measurableSet,hnorm⟩
  exact ⟨hmem,finite_tail_tendsto_zero _ hmem⟩

end KWA3EndTailActual
