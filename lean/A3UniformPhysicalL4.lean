import A3EuclideanPhysicalL4
import A2EnergyL4
import A3UniformGeometryMeasure

noncomputable section
namespace KWA3UniformPhysicalL4
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWMinimumTarget
open KWAlignedAugmentedSource KWA3EnergyCarrier KWA3PhysicalWeakField
open KWA3PhysicalLocalL4 KWA3EuclideanCoordinates KWA3EuclideanPhysicalL4
open KWA3WeakValue KWA3UnweightBounds KWA2AlignedQuadratic KWA2CoreL4
open KWA3WeakCoordinateMeasure KWA1BackgroundGlobal KWA2EnergyL4 KWA2CoreSobolev
open MeasureTheory Set Filter
open scoped ENNReal Topology
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

/-- The inverse height weight is applied to the actual physical field,
in all 24 Euclidean components, on the original half-space measure. -/
def normalizedPhysicalValue (d : Data) (s : Amplitude) (nu : ℝ)
    (X : EnergyCarrier nu) (p : Point) : EuclideanState :=
  (weight nu (p 3))⁻¹ • euclideanState (correctionValue (physicalField d s nu X) p)

/-- Exact cancellation uses height preservation and the literal Jacobian
one-form pullback. It is valid for every real exponent. -/
theorem normalized_physical_value (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (X : EnergyCarrier nu) (p : Point) (hp : p ∈ halfSpace) :
    normalizedPhysicalValue d s nu X p =
      euclideanState (stateMap (jacobian (Function.invFun (alignment d s)) p)
        (correctionValue (valueField nu X) (Function.invFun (alignment d s) p))) := by
  have hw : weight nu (p 3) ≠ 0 := ne_of_gt
    (Real.rpow_pos_of_pos (div_pos hp (by linarith [show 0 < p 3 from hp])) nu)
  unfold normalizedPhysicalValue
  rw [physicalField_value,unweighted_value,
    inverse_alignment_height d s hg.2.1.surjective,map_smul,map_smul,
    smul_smul,inv_mul_cancel₀ hw,one_smul]

theorem normalized_physical_point_bound (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s)
    (hJ : ∀ p ∈ halfSpace, ‖jacobian (Function.invFun (alignment d s)) p‖ ≤ 2)
    (nu : ℝ) (X : EnergyCarrier nu) (p : Point) (hp : p ∈ halfSpace) :
    ‖normalizedPhysicalValue d s nu X p‖ ≤
      (Real.sqrt 24 * 8) *
        ‖correctionValue (valueField nu X) (Function.invFun (alignment d s) p)‖ := by
  rw [normalized_physical_value d s hg nu X p hp]
  apply (euclideanState_norm_bound _).trans
  have hb := statePull_bound (jacobian (Function.invFun (alignment d s)) p)
    (correctionValue (valueField nu X) (Function.invFun (alignment d s) p))
  have hh : ‖stateMap (jacobian (Function.invFun (alignment d s)) p)
        (correctionValue (valueField nu X) (Function.invFun (alignment d s) p))‖ ≤
      8 * ‖correctionValue (valueField nu X) (Function.invFun (alignment d s) p)‖ := by
    exact hb.trans (by nlinarith [hJ p hp, (norm_nonneg
      (correctionValue (valueField nu X) (Function.invFun (alignment d s) p)))])
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg 24)

/-- An elementary fourth-root consequence of an inverse-coordinate integral
bound. The geometric input is supplied by the uniform geometry theorem. -/
theorem inverse_eLpNorm_bound (H : Point → Point) (D : ℝ)
    (hD : ∀ g : Point → ℝ≥0∞,
      (∫⁻ p, g (H p) ∂halfSpaceMeasure) ≤ ENNReal.ofReal D * ∫⁻ q, g q ∂halfSpaceMeasure)
    (f : Point → State) :
    eLpNorm (fun p => f (H p)) 4 halfSpaceMeasure ≤
      (ENNReal.ofReal D) ^ (1 / 4 : ℝ) * eLpNorm f 4 halfSpaceMeasure := by
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by norm_num : (4 : ℝ≥0∞) ≠ ⊤),ENNReal.toReal_ofNat]
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  exact ENNReal.rpow_le_rpow (hD _) (by norm_num)

theorem normalized_physical_eLpNorm_bound (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s)
    (hJ : ∀ p ∈ halfSpace, ‖jacobian (Function.invFun (alignment d s)) p‖ ≤ 2)
    (D : ℝ) (hD : ∀ g : Point → ℝ≥0∞,
      (∫⁻ p, g (Function.invFun (alignment d s) p) ∂halfSpaceMeasure) ≤
        ENNReal.ofReal D * ∫⁻ q, g q ∂halfSpaceMeasure)
    (nu : ℝ) (X : EnergyCarrier nu) :
    eLpNorm (normalizedPhysicalValue d s nu X) 4 halfSpaceMeasure ≤
      (ENNReal.ofReal (Real.sqrt 24 * 8) * (ENNReal.ofReal D) ^ (1 / 4 : ℝ) *
        ENNReal.ofReal (sobolevConstant : ℝ)) * ENNReal.ofReal ‖X‖ := by
  have hn : eLpNorm (correctionValue (valueField nu X)) 4 halfSpaceMeasure ≤
      ENNReal.ofReal ((sobolevConstant : ℝ) * ‖X‖) := by
    change eLpNorm (fun p => weightedValueMap nu X p) 4 halfSpaceMeasure ≤ _
    rw [← Lp.enorm_def, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal
      (((weightedValueMap nu).le_opNorm X).trans
        (mul_le_mul_of_nonneg_right (weightedValueMap_norm nu) (norm_nonneg X)))
  calc
    _ ≤ ENNReal.ofReal (Real.sqrt 24 * 8) *
        eLpNorm (fun p => correctionValue (valueField nu X)
          (Function.invFun (alignment d s) p)) 4 halfSpaceMeasure := by
      apply eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp
      exact normalized_physical_point_bound d s hg hJ nu X p hp
    _ ≤ ENNReal.ofReal (Real.sqrt 24 * 8) *
        ((ENNReal.ofReal D) ^ (1 / 4 : ℝ) *
          ENNReal.ofReal ((sobolevConstant : ℝ) * ‖X‖)) :=
      mul_le_mul_left' ((inverse_eLpNorm_bound _ D hD _).trans
        (mul_le_mul_left' hn _)) _
    _ = _ := by rw [ENNReal.ofReal_mul' (norm_nonneg X)]; ac_rfl

/-- One radius and one constant work for every exponent and every original
carrier. The normalization cancels exactly, so no sign restriction on nu,
scalar equation, inverse, or regularity theorem is required. -/
theorem small_normalized_physical_L4 (d : Data) (hd : ValidData d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ nu : ℝ, ∀ X : EnergyCarrier nu,
        eLpNorm (normalizedPhysicalValue d s nu X) 4 halfSpaceMeasure ≤
          ENNReal.ofReal C * ENNReal.ofReal ‖X‖ := by
  obtain ⟨D,hD,rho,hrho,hgeom⟩ := KWA3UniformGeometryMeasure.uniform_geometry_measure d hd
  let C := (Real.sqrt 24 * 8) * D ^ (1 / 4 : ℝ) * (sobolevConstant : ℝ)
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs nu X
  obtain ⟨hg,hb⟩ := hgeom s hs
  have hJ : ∀ p ∈ halfSpace, ‖jacobian (Function.invFun (alignment d s)) p‖ ≤ 2 :=
    KWA3UniformGeometryMeasure.inverse_jacobian_norm_of_aligned_bound d s hg
      (fun q hq => (hb q hq).2.1)
  have hI := KWA3UniformGeometryMeasure.inverse_integral_bound d s hg D
    (fun q hq => (hb q hq).2.2)
  have h := normalized_physical_eLpNorm_bound d s hg hJ D hI nu X
  have hc : ENNReal.ofReal C = ENNReal.ofReal (Real.sqrt 24 * 8) *
      (ENNReal.ofReal D) ^ (1 / 4 : ℝ) * ENNReal.ofReal (sobolevConstant : ℝ) := by
    dsimp [C]
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hD (by norm_num)]
  simpa only [hc] using h

end KWA3UniformPhysicalL4
