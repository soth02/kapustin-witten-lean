/-
Packet 087 -- the HYPOTHESIS-FIRST parent join.

Every lane result enters as an explicit binder; nothing is assumed as an axiom and
there is no `sorry`.  The only mathematical content here is (i) discharging the
scalar Fourier binder of the actual-family clause from the single `hfourier`
binder, and (ii) discharging the normalised mass from `hfourier` via the already
compiled `KWKernelMass087.kernel_mass087`.

`KernelFinal087` substitutes the compiled lane theorems for these binders and is
then unconditional apart from `PairCore084`.
-/
import KernelMass087

set_option autoImplicit false

noncomputable section

namespace KWKernelJoin087

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087
open scoped ContDiff

/-- The frozen scalar finite Fourier statement, as a named abbreviation used only to
keep the join statement readable.  It is a `Prop`, never a definition of `K087`. -/
def FourierStmt087 (N : ℕ) : Prop :=
  ∀ θ : ℝ, ((K087 N θ : ℝ) : ℂ)
    = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * θ)

/-- The frozen actual-family integral representation, as a named `Prop`. -/
def ActualStmt087 (N : ℕ) : Prop :=
  ∀ p : Pair084, PairCore084 p → ∀ z : SpatialPoint,
    KWActual070.complexAt070 (Fejer084 N p).1 (Fejer084 N p).2 z
      = ((2 * Real.pi)⁻¹ : ℝ) •
          ∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ • O087 p θ z

/-- **The parent join.**  All five per-`N` clauses of the P087 package from the
lane facts, with the mass clause proved here. -/
theorem kernel_package087 (N : ℕ)
    (hfourier : FourierStmt087 N)
    (hnonneg : ∀ θ : ℝ, 0 ≤ K087 N θ)
    (hcont : Continuous (K087 N))
    (hper : ∀ θ : ℝ, K087 N (θ + 2 * Real.pi) = K087 N θ)
    (hbound : ∀ θ : ℝ, KWPole066.Phase066 θ ≠ 1 →
      K087 N θ ≤ 4 / (((N : ℝ) + 1) * ‖1 - KWPole066.Phase066 θ‖ ^ 2))
    (hactual : ∀ p : Pair084, PairCore084 p → FourierStmt087 N → ∀ z : SpatialPoint,
      KWActual070.complexAt070 (Fejer084 N p).1 (Fejer084 N p).2 z
        = ((2 * Real.pi)⁻¹ : ℝ) •
            ∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ • O087 p θ z) :
    (∀ θ : ℝ, 0 ≤ K087 N θ)
      ∧ Continuous (K087 N)
      ∧ (∀ θ : ℝ, K087 N (θ + 2 * Real.pi) = K087 N θ)
      ∧ FourierStmt087 N
      ∧ (((2 * Real.pi)⁻¹ : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ = 1)
      ∧ (∀ θ : ℝ, KWPole066.Phase066 θ ≠ 1 →
          K087 N θ ≤ 4 / (((N : ℝ) + 1) * ‖1 - KWPole066.Phase066 θ‖ ^ 2))
      ∧ ActualStmt087 N :=
  ⟨hnonneg, hcont, hper, hfourier,
    KWKernelMass087.kernel_mass087 N hfourier, hbound,
    fun p hp z => hactual p hp hfourier z⟩

end KWKernelJoin087

#print axioms KWKernelJoin087.kernel_package087
