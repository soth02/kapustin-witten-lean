import CPhysOriginalFourierHeightDerivative094
import CPhysSourceValueSmooth114

set_option autoImplicit false
open scoped Matrix
namespace CPhysHeightChartDerivative141
theorem physical_height_hasDerivAt
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) (hh : (h : ℝ) < 1)
    (φ : ℝ) (k : Fin 24) :
    let z : ℝ → KWCPhys363.Cartesian := fun u =>
      (Real.exp t) •
        (![Real.sqrt (1 - u ^ 2) * Real.cos φ,
          Real.sqrt (1 - u ^ 2) * Real.sin φ, u] : KWCPhys363.Cartesian)
    let w : KWCPhys363.Cartesian := (Real.exp t) •
      (![-(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.cos φ,
        -(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.sin φ, 1] : KWCPhys363.Cartesian)
    HasDerivAt (fun u : ℝ =>
      Real.exp (t / 2) * KWCPhys363.sourceValue v (z u) k)
      (Real.exp (t / 2) *
        (fderiv ℝ (fun q : KWCPhys363.Cartesian =>
          KWCPhys363.sourceValue v q k) (z (h : ℝ)) w)) (h : ℝ) := by
  intro z w
  have hchart := CPhysOriginalFourierHeightDerivative094.chart_hasDerivAt
    (h : ℝ) h.2.1 hh
  have hs : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2))
      (-(h : ℝ) / KWCPhys363.s (h : ℝ)) (h : ℝ) := by
    simpa using (hasDerivAt_pi.1 hchart) (0 : Fin 3)
  have hmeridian : HasDerivAt
      (fun u : ℝ => (![Real.sqrt (1 - u ^ 2) * Real.cos φ,
        Real.sqrt (1 - u ^ 2) * Real.sin φ, u] : KWCPhys363.Cartesian))
      (![-(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.cos φ,
        -(h : ℝ) / KWCPhys363.s (h : ℝ) * Real.sin φ, 1] : KWCPhys363.Cartesian)
      (h : ℝ) := by
    refine hasDerivAt_pi.2 (fun i => ?_)
    fin_cases i
    · simpa using hs.mul_const (Real.cos φ)
    · simpa using hs.mul_const (Real.sin φ)
    · simpa using hasDerivAt_id (h : ℝ)
  have hz : HasDerivAt z w (h : ℝ) := hmeridian.const_smul (Real.exp t)
  have hf := (CPhysSourceValueSmooth114.sourceValue_differentiable v hv k)
    (z (h : ℝ))
  exact (hf.hasFDerivAt.comp_hasDerivAt (h : ℝ) hz).const_mul (Real.exp (t / 2))
end CPhysHeightChartDerivative141
