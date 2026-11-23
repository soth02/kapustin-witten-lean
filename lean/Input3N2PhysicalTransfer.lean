import Input3N2Cancellation
import Input3PhysicalC5Transfer
open Set KWTargetPerturbation KWFprime255 Input3ImageData Input3SourceCutoffs Input3Shell
open MWLitSmoothCutoffAdmissibility1197 MWLitCpackElaboration1201 MWLitL8CshellLeanTwin1192
set_option autoImplicit false
namespace Input3N2

/-- The five 920 physical actions obey G3 when the actual near size and slope and far
absolute moments hold. The fixed left matrices determine the cancellation constant. -/
theorem c5_of_size_slope_far {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A B : ℝ}
    (hN : NearEstimates ζ A) (hF : FarMoments ζ B) (H : Point → KWFmu370.St)
    (hc : ContinuousOn H KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 H)
    (hb : ChartBdd H) (i : Fin 5) :
    ChartBdd (action i H) ∧ NN (action i H) ≤ (16768*A+8*constant A+78*B+86*Sspec)*NN H :=
  c5_of_tests hζ hN (cancellation hζ (size_of_near hN)) hF H hc hP hb i

/-- The corresponding actual finite-frequency L8 estimate, with constants preceding the datum. -/
theorem l8_of_size_slope_far {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {A B : ℝ}
    (hN : NearEstimates ζ A) (hF : FarMoments ζ B) :
    L8PropShell1192 (5*‖Cpack1201‖*(16768*A+8*constant A+78*B+86*Sspec)) :=
  l8_of_tests hζ hN (cancellation hζ (size_of_near hN)) hF

end Input3N2
