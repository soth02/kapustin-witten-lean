/-
Packet 088 HYPOTHESIS-FIRST parent join.

Every lane fact enters as an explicit hypothesis with fully explicit binders, so
that this module compiles and is inspectable BEFORE the lanes finish (plan 088:
"hypothesis-first `CompactJoin088.lean`").  Nothing about the lanes is assumed
anywhere else; `CompactFinal088` discharges every hypothesis below against the
compiled lane theorems.

The only accepted input used unconditionally here is the 087 actual integral
representation `ActualStmt087` (the seventh clause of `kernel_package_final087`).
-/
import CompactData088

set_option autoImplicit false

noncomputable section

namespace KWCompactJoin088

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087 KWCompact088
open scoped ContDiff

/-- The accepted 087 representation, in the frozen 088 abbreviations. -/
theorem fejer_repr088 (N : ℕ) (p : Pair084) (hp : PairCore084 p) (z : SpatialPoint) :
    FN088 N p z
      = ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • G088 p (θ, z) :=
  (KWKernelFinal087.kernel_package_final087 N).2.2.2.2.2.2 p hp z

/-- Function-level form of the representation. -/
theorem fejer_repr_fun088 (N : ℕ) (p : Pair084) (hp : PairCore084 p) :
    FN088 N p
      = fun z : SpatialPoint =>
          ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • G088 p (θ, z) :=
  funext fun z => fejer_repr088 N p hp z

/-- **The parent join.**  Uniform value AND first-derivative convergence on every fixed
compact set, from the lane suppliers. -/
theorem compact_c1_join088
    -- lane A at the fibre `Fin 24 → ℂ`
    (hUniF : ∀ (C : Set SpatialPoint), IsCompact C →
      ∀ (H : ℝ × SpatialPoint → (Fin 24 → ℂ)), Continuous H →
      ∀ (f : SpatialPoint → (Fin 24 → ℂ)),
      (∀ z ∈ C, H (0, z) = f z) → (∀ z ∈ C, H (2 * Real.pi, z) = f z) →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop, ∀ z ∈ C,
        ‖((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • H (θ, z)) - f z‖ < ε)
    -- lane A at the operator space `SpatialPoint →L[ℝ] (Fin 24 → ℂ)`
    (hUniD : ∀ (C : Set SpatialPoint), IsCompact C →
      ∀ (H : ℝ × SpatialPoint → (SpatialPoint →L[ℝ] (Fin 24 → ℂ))), Continuous H →
      ∀ (f : SpatialPoint → (SpatialPoint →L[ℝ] (Fin 24 → ℂ))),
      (∀ z ∈ C, H (0, z) = f z) → (∀ z ∈ C, H (2 * Real.pi, z) = f z) →
      ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in Filter.atTop, ∀ z ∈ C,
        ‖((2 * Real.pi)⁻¹ : ℝ) • (∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • H (θ, z)) - f z‖ < ε)
    -- lane B
    (hDeriv : ∀ (N : ℕ) (G : ℝ × SpatialPoint → (Fin 24 → ℂ)), ContDiff ℝ ∞ G →
      ∀ z₀ : SpatialPoint,
        fderiv ℝ (fun z : SpatialPoint =>
            ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • G (θ, z)) z₀
          = ((2 * Real.pi)⁻¹ : ℝ) •
              ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • KWSmooth082.slotFDeriv G (θ, z₀))
    -- lane C
    (hG : ∀ q : Pair084, PairCore084 q → ContDiff ℝ ∞ (G088 q))
    (hD : ∀ q : Pair084, PairCore084 q → Continuous (D088 q))
    (hG0 : ∀ (q : Pair084) (z : SpatialPoint), G088 q (0, z) = F088 q z)
    (hG2 : ∀ (q : Pair084) (z : SpatialPoint), G088 q (2 * Real.pi, z) = F088 q z)
    (hD0 : ∀ (q : Pair084), PairCore084 q → ∀ z : SpatialPoint,
      D088 q (0, z) = fderiv ℝ (F088 q) z)
    (hD2 : ∀ (q : Pair084), PairCore084 q → ∀ z : SpatialPoint,
      D088 q (2 * Real.pi, z) = fderiv ℝ (F088 q) z)
    -- the actual data
    (p : Pair084) (hp : PairCore084 p) (C : Set SpatialPoint) (hC : IsCompact C)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ z ∈ C,
      ‖FN088 N p z - F088 p z‖ < ε
        ∧ ‖fderiv ℝ (FN088 N p) z - fderiv ℝ (F088 p) z‖ < ε := by
  have hfd : ∀ (N : ℕ) (z : SpatialPoint),
      fderiv ℝ (FN088 N p) z
        = ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • D088 p (θ, z) := by
    intro N z
    rw [fejer_repr_fun088 N p hp]
    exact hDeriv N (G088 p) (hG p hp) z
  have hvalue := hUniF C hC (G088 p) (hG p hp).continuous (F088 p)
    (fun z _ => hG0 p z) (fun z _ => hG2 p z) ε hε
  have hderivU := hUniD C hC (D088 p) (hD p hp) (fun z => fderiv ℝ (F088 p) z)
    (fun z _ => hD0 p hp z) (fun z _ => hD2 p hp z) ε hε
  filter_upwards [hvalue, hderivU] with N h1 h2
  intro z hz
  refine ⟨?_, ?_⟩
  · rw [fejer_repr088 N p hp z]; exact h1 z hz
  · rw [hfd N z]; exact h2 z hz

/-- Nonvacuity companion: the approximants are actually differentiable everywhere. -/
theorem differentiable_FN088_join
    (hDerivHas : ∀ (N : ℕ) (G : ℝ × SpatialPoint → (Fin 24 → ℂ)), ContDiff ℝ ∞ G →
      ∀ z₀ : SpatialPoint,
        HasFDerivAt (fun z : SpatialPoint =>
            ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • G (θ, z))
          (((2 * Real.pi)⁻¹ : ℝ) •
              ∫ θ in (0:ℝ)..(2 * Real.pi), K087 N θ • KWSmooth082.slotFDeriv G (θ, z₀)) z₀)
    (hG : ∀ q : Pair084, PairCore084 q → ContDiff ℝ ∞ (G088 q))
    (N : ℕ) (p : Pair084) (hp : PairCore084 p) :
    Differentiable ℝ (FN088 N p) := by
  rw [fejer_repr_fun088 N p hp]
  exact fun z => (hDerivHas N (G088 p) (hG p hp) z).differentiableAt

end KWCompactJoin088
