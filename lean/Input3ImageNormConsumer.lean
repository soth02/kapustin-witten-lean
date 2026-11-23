import Input3FiniteImageNorm
import MWLitL8CshellLeanTwin1192

open Set KWTargetPerturbation KWXprimeU1 KWFprime255 Input3ImageData Input3SourceCutoffs
open MWLitLprimeCLM775 MWLitCpackElaboration1201 Input3FiniteDimg MWLitL8CshellLeanTwin1192
set_option autoImplicit false
noncomputable section
namespace Input3ImageNorm

/-- The actual Green action recovers every finite-X datum of the program. -/
theorem finite_x_image (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime) (hI2 : ProjectionChart PiX)
    (u : Xprime) (hu : MWLitFiniteRangeApplication914.IsFinX u) (F : Point → KWFmu370.St)
    (hc : ContinuousOn F KWMW272.Slab) (hp : KWGraph545.PeriodicInterior 0 F) (he : ImageEq F u)
    (p : Point) (h : p ∈ KWMW268.Q0box 0) : RowImage u F p := by
  obtain ⟨S,w,rfl⟩ := isFinX_imp_sumShell1192 PiX hI2 u hu
  exact Input3FiniteChart.dimg_actual PiX hI2 S w F hc hp he p h

/-- The uniform scalar estimate on the five physical operators suffices for the 775 input. -/
theorem l8prop_of_uniform_action (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime) (hI2 : ProjectionChart PiX)
    (B : ℝ) (hB : 0 ≤ B)
    (hOp : ∀ H : Point → KWFmu370.St, ContinuousOn H KWMW272.Slab → KWGraph545.PeriodicInterior 0 H →
      (BddAbove (VSet H) ∧ BddAbove (HSet H)) → ∀ i : Fin 5, NN (action i H) ≤ B * NN H) :
    L8PropShell1192 (5 * ‖Cpack1201‖ * B) :=
  l8endShell1192 PiX hI2 _ (by positivity) (l8_of_uniform_action PiX hI2 B hB hOp)

end Input3ImageNorm
