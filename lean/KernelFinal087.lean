/-
Packet 087 -- the COMPLETE positive-kernel package on the frozen actual objects.

Every hypothesis of `KWKernelJoin087.kernel_package087` is discharged here from the
compiled lane theorems.  The only remaining premise of the actual-family clause is
`PairCore084 p`, which is the accepted core predicate of the 084 chain and is
explicitly permitted by the frozen plan ("without any unsupplied kernel or
field-continuity premise beyond PairCore084").

Scope (honest): this is a reusable INPUT to compact-C1 convergence.  It is NOT a
convergence theorem and NOT an energy statement.
-/
import KernelJoin087
import KernelFourier087
import KernelTail087
import ActualKernel087

set_option autoImplicit false

noncomputable section

namespace KWKernelFinal087

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087
open scoped ContDiff

/-- **P087, items 1–4 for each order `N`.**  Unconditional apart from `PairCore084`. -/
theorem kernel_package_final087 (N : ℕ) :
    (∀ θ : ℝ, 0 ≤ K087 N θ)
      ∧ Continuous (K087 N)
      ∧ (∀ θ : ℝ, K087 N (θ + 2 * Real.pi) = K087 N θ)
      ∧ KWKernelJoin087.FourierStmt087 N
      ∧ (((2 * Real.pi)⁻¹ : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ = 1)
      ∧ (∀ θ : ℝ, KWPole066.Phase066 θ ≠ 1 →
          K087 N θ ≤ 4 / (((N : ℝ) + 1) * ‖1 - KWPole066.Phase066 θ‖ ^ 2))
      ∧ KWKernelJoin087.ActualStmt087 N :=
  KWKernelJoin087.kernel_package087 N
    (fun θ => KWKernelFourier087.kernel_fourier087 N θ)
    (fun θ => KWKernelFourier087.kernel_nonneg087 N θ)
    (KWKernelFourier087.continuous_kernel087 N)
    (fun θ => KWKernelFourier087.kernel_periodic087 N θ)
    (fun θ h => KWKernelTail087.kernel_geometric_bound087 N θ h)
    (fun p hp hf z => KWActualKernel087.complexAt_fejer_kernel087 N p hp hf z)

/-- **P087, item 2 (concentration).**  The normalised tail on any closed band that keeps
a margin `δ` away from BOTH representatives of the identity rotation tends to zero. -/
theorem kernel_concentration_final087 {δ : ℝ} (hδ : 0 < δ) (hδπ : δ ≤ Real.pi) :
    Filter.Tendsto
      (fun N : ℕ => (2 * Real.pi)⁻¹ * ∫ θ in δ..(2 * Real.pi - δ), K087 N θ)
      Filter.atTop (nhds 0) :=
  KWKernelTail087.kernel_tail_tendsto087 hδ hδπ

end KWKernelFinal087

#print axioms KWKernelFinal087.kernel_package_final087
#print axioms KWKernelFinal087.kernel_concentration_final087
