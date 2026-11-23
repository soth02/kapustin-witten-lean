import ConsumerTrace298
import Final165
import Scale161
import Sign166

set_option autoImplicit false
set_option pp.fullNames true
noncomputable section
open Filter
open scoped Topology

namespace PoissonC1301

theorem same_unit : PoissonInterior165.hUnit = PoissonReflection166.hUnit := rfl

theorem sixth (a : ℝ) (c : PoissonC161.E) (A : ℝ)
    (ha : 0 < a) (hc : c 2 = 0) (hA : 0 ≤ A) :
    ∀ xi ∈ Metric.sphere c a, xi 2 ≠ 0 →
      Tendsto (PoissonReflection166.hScaled a c A)
        (nhdsWithin xi (Metric.ball c a)) (nhds (A * PoissonC161.sign (xi 2))) :=
  PoissonTraceConsumer298.literal_sixth a c A ha hc hA

end PoissonC1301

#print PoissonC161.C1
#print PoissonReflection166.hScaled
#print PoissonReflection166.hUnit
#print PoissonInterior165.hUnit
#print PoissonTraceConsumer298.literal_sixth
#print KWPoissonMass296.mass
#print OpenGradient161.affine_lap
#print KWPoissonMass296.bounded_weight
#print PoissonReflection166.reflection_sign_consumer
#check ContDiffOn.comp
#check ContDiff.contDiffOn
#check ContDiff.smul
#check Measurable.ite
