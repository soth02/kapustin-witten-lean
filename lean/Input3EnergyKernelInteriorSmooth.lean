import Input3PropagatedSmooth
import Input3EnergyKernelPhysicalODE
open KWTargetPerturbation KWMW268 KWMW272 KWOneSided419 KWL0321
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3InteriorSmooth

/-- Interior smoothness on the original periodic cover for every true integral
energy kernel field at λ≥−1, without an interior-regularity import. -/
theorem kernel_smooth {k : ℕ} {lam : ℝ} {u : MState k} (hl : -1≤lam)
    (hu : u∈KsetS1 k (PhysLm0 k) lam) : ContDiffOn ℝ ∞ (lift k u) Slab :=
  propagated_smooth hu.1.1.continuousOn (Input3Period.lift_per k u)
    (by intro n y b hy hb _;exact Input3EnergyDivergence.kernel_propagation hl hu n hy hb)

end Input3InteriorSmooth
