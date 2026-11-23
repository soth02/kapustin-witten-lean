import CPhysHeightChartDerivative141
import E3JetCarrier121

set_option autoImplicit false
open scoped Matrix
namespace CPhysHeightChartDerivativeApplication141

/-- A separate importing application at arbitrary strict height and azimuth,
including every nonzero coordinate index. -/
theorem physical_height_deriv
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) (hh : (h : ℝ) < 1)
    (φ : ℝ) (k : Fin 24) (_hk : k ≠ 0) :
    let z : ℝ → KWCPhys363.Cartesian := fun u =>
      (Real.exp t) •
        (![Real.sqrt (1 - u ^ 2) * Real.cos φ,
          Real.sqrt (1 - u ^ 2) * Real.sin φ, u] : KWCPhys363.Cartesian)
    let w : KWCPhys363.Cartesian := (Real.exp t) •
      (![-(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.cos φ,
        -(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.sin φ, 1] : KWCPhys363.Cartesian)
    deriv (fun u : ℝ =>
      Real.exp (t / 2) * KWCPhys363.sourceValue v (z u) k) (h : ℝ) =
      Real.exp (t / 2) *
        (fderiv ℝ (fun q : KWCPhys363.Cartesian =>
          KWCPhys363.sourceValue v q k) (z (h : ℝ)) w) := by
  exact (CPhysHeightChartDerivative141.physical_height_hasDerivAt v hv t h hh φ k).deriv

/-- The source hypothesis and all strict interior guards are jointly satisfiable. -/
theorem guards_satisfiable :
    ∃ v : KWA3StaticSlices.SliceCorrection, KWA3SliceCore.SliceCore v ∧
      ∃ h : KWCPhys363.Height, (h : ℝ) < 1 ∧ ∃ k : Fin 24, k ≠ 0 := by
  refine ⟨0, KWE3JetCarrier121.sliceCore_zero, ⟨1 / 2, by norm_num⟩, by norm_num,
    1, by decide⟩

end CPhysHeightChartDerivativeApplication141
