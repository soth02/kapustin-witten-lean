import A3GrowthPullbackBounds
import A3ActualAllBoundary

noncomputable section
namespace KWA3GrowthPullback
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA3GrowthCalculus KWA3GrowthPullbackBounds KWA3OrdinaryTraceRate Set

/-- Growth of the same physical correction on the actual images of compact
ordinary chart windows. This is a concrete norm estimate, not a PDE import. -/
def OrdinaryPhysicalGrowth (d : Data) (s : Amplitude) (v : Correction) (a : ℝ) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    HasCollarGrowth (psi d s '' K) a (correctionValue v)

/-- Physical half-order growth gives the required chart trace, with the
actual Jacobian retained and bounded on a closed collar. -/
theorem half_growth_trace (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (v : Correction) (hv : OrdinaryPhysicalGrowth d s v (1/2)) :
    OrdinaryHalfPowerControl d s v := by
  intro K hK hKo
  obtain ⟨M,hM,hj⟩ := compact_collar_derivative d s hg K hK
  obtain ⟨C,hC,eta,heta,he1,hv⟩ := hv K hK hKo
  refine ⟨4*M*C,by positivity,eta,heta,?_⟩
  intro y hy hye q hq
  have hbound := hv (psi d s q) ⟨q,hq,rfl⟩ y hy hye
  have hfield : ‖v.1 (extendPoint (psi d s q) y)‖ ≤ C*Real.sqrt y := by
    have hf := (norm_fst_le (correctionValue v (extendPoint (psi d s q) y))).trans hbound
    simpa only [correctionValue,Real.sqrt_eq_rpow] using hf
  have hd := hj q hq y ⟨hy.le,hye.le.trans he1⟩
  calc
    _ ≤ 4*‖fderiv ℝ (collarMap d s) (extendPoint q y)‖*
      ‖v.1 (extendPoint (psi d s q) y)‖ := tangentialRead_norm d s v.1 q y
    _ ≤ 4*M*(C*Real.sqrt y) := mul_le_mul
      (mul_le_mul_of_nonneg_left hd (by norm_num)) hfield (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- A single geometry radius suffices for the actual physical-to-chart
consumer. It does not assert the half-order physical growth itself. -/
theorem small_half_growth_trace (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ∀ v : Correction, OrdinaryPhysicalGrowth d s v (1/2) → OrdinaryHalfPowerControl d s v := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  exact ⟨rho,hrho,fun s hs v hv => half_growth_trace d s (hg s hs).1 v hv⟩

end KWA3GrowthPullback
