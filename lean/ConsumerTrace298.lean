import Trace298
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology

namespace PoissonTraceConsumer298

/-- Independent literal transcription of the sixth conjunct of PoissonC161.C1. -/
theorem literal_sixth (a : ℝ) (c : PoissonC161.E) (A : ℝ)
    (ha : 0 < a) (hc : c 2 = 0) (hA : 0 ≤ A) :
    ∀ xi ∈ Metric.sphere c a, xi 2 ≠ 0 →
      Tendsto (PoissonReflection166.hScaled a c A)
        (nhdsWithin xi (Metric.ball c a)) (nhds (A * PoissonC161.sign (xi 2))) :=
  PoissonTrace298.sixth_C1_consumer a c A ha hc hA

/-- Extract the very same type from literal C1, without changing the function. -/
example (a : ℝ) (c : PoissonC161.E) (A : ℝ)
    (hC : PoissonC161.C1 a c A (PoissonReflection166.hScaled a c A)) :
    ∀ xi ∈ Metric.sphere c a, xi 2 ≠ 0 →
      Tendsto (PoissonReflection166.hScaled a c A)
        (nhdsWithin xi (Metric.ball c a)) (nhds (A * PoissonC161.sign (xi 2))) :=
  hC.2.2.2.2.2

example (x : PoissonC161.E) :
    PoissonReflection166.hUnit x =
      ∫ w : PoissonC161.S, PoissonC161.areaKernel x w *
        PoissonC161.sign ((w : PoissonC161.E) 2) ∂PoissonC161.area := rfl

example (a : ℝ) (c : PoissonC161.E) (A : ℝ) (x : PoissonC161.E) :
    PoissonReflection166.hScaled a c A x =
      A * PoissonReflection166.hUnit ((1 / a) • (x - c)) := rfl

end PoissonTraceConsumer298
