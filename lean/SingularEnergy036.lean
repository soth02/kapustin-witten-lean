/-
Packet 036, parent lane: the assembly of the singular energy identity.

`KWSingular035I.singular_energy_identity_of_analysis` reduced the target

    ES v r = ET v r + EM v r + EC v r

to exactly three integral equalities: `hsplit`, `hIBP`, `hEM`.  Two of them are now theorems of
`KWSingular036P` for every actual core field and every positive radius, so the whole target reduces
to the single weighted operator integration-by-parts seam `hIBP`.  That is the statement recorded
here as `singular_energy_identity_of_ibp`.
-/
import SingularSplits036
import WeightedPairing036

set_option autoImplicit false

namespace KWSingular036

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- **The singular energy identity, reduced to the operator seam alone.**

Compared with the accepted `singular_energy_identity_of_analysis`, the two analytic premises
`hsplit` and `hEM` are gone: they are discharged by `KWSingular036P.singular_split` and
`KWSingular036P.singular_EM_split`, which retain only `SliceCore v` and `0 < r`.  The single
remaining hypothesis is the weighted operator integration by parts `hIBP` — a substantial
identity, not an additivity rule. -/
theorem singular_energy_identity_of_ibp {v : SliceCorrection} (hv : SliceCore v) {r : ℝ}
    (hr : 0 < r)
    (hIBP : (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C ((u : E3)) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus) :
    ES v r = ET v r + EM v r + EC v r :=
  KWSingular035I.singular_energy_identity_of_analysis v r
    (KWSingular036P.singular_split hv hr) hIBP (KWSingular036P.singular_EM_split hv hr)

#print axioms singular_energy_identity_of_ibp
#print axioms KWSingular036P.singular_split
#print axioms KWSingular036P.singular_EM_split
#print axioms KWSingular036P.integrable_div_height_pow

end KWSingular036
