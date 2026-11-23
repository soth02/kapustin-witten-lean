import ScalarCollarJets
import PackagedScalarImport

/-! The scalar import is reduced to its remaining knot estimate. Its frozen
definition is unchanged. Ordinary first derivatives and the full thin-collar
second-jet clause are supplied by the actual scalar argument, while classical
Schauder and the corner-uniform knot estimate remain explicit. -/
set_option autoImplicit false
noncomputable section
namespace KWScalarUpgradePackage
open KWTargetApproximation KWMinimumTarget KWTargetKnotRates
open KWA3ScalarSchauder KWScalarCollarJets

theorem packaged_scalar_from_knots_and_schauder (d : Data) (hs : ScalarData d)
    (hSch : ClassicalScalarSchauder) (hknots : KnotsEstimate d)
    (beta : ℝ) (hb1 : 1 < beta) (hb2 : beta < 2) :
    KWPackagedScalarImport.I0 d beta := by
  have hj := thin_scalar_jets_from_schauder d hs hSch beta hb1 hb2
  refine ⟨⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,?_,hknots⟩,hj⟩
  exact ⟨beta,hb1,hb2,KWTargetScalarResidualInput.thin_jets_imply_compact_gradient
    d beta (by linarith) hj⟩

theorem packaged_scalar_seven_fourths (d : Data) (hs : ScalarData d)
    (hSch : ClassicalScalarSchauder) (hknots : KnotsEstimate d) :
    KWPackagedScalarImport.I0 d (7/4:ℝ) :=
  packaged_scalar_from_knots_and_schauder d hs hSch hknots (7/4) (by norm_num) (by norm_num)

end KWScalarUpgradePackage
