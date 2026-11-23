import Input1Case2Embedding
import Input1Case23Numerators
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Input1Case2Quotient Input1Case2Gauge Input1Case2Embedding Input1CapExtension Input1UpperGraphGeometry1547
open scoped ContDiff Topology
namespace Input1Case2Trace

theorem ratio (psi : Space → V) (x : Space) :
    quotient psi x = Input1Case23Numerators.W2 psi x / (horizontal x)^2 := by
  unfold quotient factor Input1Case23Numerators.W2 Input1Case23Numerators.multiplier
  push_cast
  ring

theorem measurable (psi : Space → V) (hs : ContDiffOn ℝ ∞ psi {x : Space | 0 < x 2}) :
    AEStronglyMeasurable (fun p : Sphere => ‖G psi p.val‖^2) area := by
  let g := fun p : Sphere => psi p.val
  have cg : ContinuousOn g upper := hs.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)
  have mg : AEMeasurable (fun p : Sphere => amplitude (g p)) area :=
    (amplitude.continuous.comp_continuousOn cg |>.aestronglyMeasurable upper_open.measurableSet).aemeasurable
  have mM : Continuous (fun p : Sphere => M p.val) := M_smooth.continuous.comp continuous_subtype_val
  have mz : Continuous (fun p : Sphere => (horizontal p.val)^2) := (z_smooth.continuous.comp continuous_subtype_val).pow 2
  have mq : AEStronglyMeasurable (fun p : Sphere => quotient psi p.val) area := by
    simp only [ratio,Input1Case23Numerators.W2, ← amplitude_eq]
    exact ((mM.aemeasurable.mul mg).div mz.aemeasurable).aestronglyMeasurable
  simp only [G,norm_embed]
  exact mq.norm.pow 2

end Input1Case2Trace
#print axioms Input1Case2Trace.measurable
