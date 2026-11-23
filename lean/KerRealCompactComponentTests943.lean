import KerRealSmoothTestComposition927
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Algebra.Support
set_option autoImplicit false
open scoped ContDiff
namespace KerRealCompactComponentTests943
abbrev Z := KerRealE1SymbolBridge924.Z
abbrev E := KerRealE1SymbolBridge924.E
theorem component_derivative_tests
    (G : Z → E) (hG : ContDiff ℝ (∞ : WithTop ℕ∞) G)
    (hGc : HasCompactSupport G) :
    (∀ b : Fin 4,
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun q : Z => G q b) ∧
      HasCompactSupport (fun q : Z => G q b)) ∧
    (∀ (j : Fin 3) (b : Fin 4),
      ContDiff ℝ (∞ : WithTop ℕ∞)
        (fun q : Z => KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j) ∧
      HasCompactSupport
        (fun q : Z => KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j)) := by
  constructor
  · intro b
    exact ⟨(EuclideanSpace.proj b : E →L[ℝ] ℝ).contDiff.comp hG,
      hGc.comp_left (g := fun v : E => v b) rfl⟩
  · intro j b
    have he : (fun q : Z => KerRealE1SymbolBridge924.coordDeriv (fun p => G p b) q j) =
        (fun q : Z => KerRealE1SymbolBridge924.dvec G q j b) := rfl
    rw [he]
    constructor
    · exact (EuclideanSpace.proj b : E →L[ℝ] ℝ).contDiff.comp
        (KerRealSmoothTestComposition927.contDiff_dvec hG j)
    · have hd : HasCompactSupport (fun q : Z => KerRealE1SymbolBridge924.dvec G q j) := by
        have he' : (fun q : Z => KerRealE1SymbolBridge924.dvec G q j) =
            (fun q : Z => fderiv ℝ G q (Pi.single j 1)) :=
          funext (fun q => KerRealSmoothTestComposition927.dvec_eq_fderiv
            (hG.differentiable (by simp)) q j)
        rw [he']
        exact hGc.fderiv_apply ℝ (Pi.single j 1)
      exact hd.comp_left (g := fun v : E => v b) rfl
end KerRealCompactComponentTests943
