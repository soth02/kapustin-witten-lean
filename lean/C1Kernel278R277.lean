import S1278
import VVControlsR277

/-! C1 (job 278) at the literal consumer: the reviewed `KWPlanVV267Controls.c1_kernel_exists`
(the PlanVVKernel conjunct of hseamE, HtailSeam258.lean:117,129) with `hK` supplied by the new term. -/

set_option autoImplicit false

namespace KWS1278C1

theorem c1_kernel_hK_free {X : Type*} [MeasurableSpace X] (μX : MeasureTheory.Measure X)
    [TopologicalSpace.SeparableSpace (KWSzaHtail258.Carrier μX)] (hC : KWSzaD7251.PlanVV ℂ) :
    ∃ U, KWSzaD7251.PlanVVKernel (KWSzaHtail258.Carrier μX) U :=
  KWPlanVV267Controls.c1_kernel_exists μX hC (KWS1278.coordUnitary_of_separable _)

end KWS1278C1

set_option pp.fullNames true in
#check @KWS1278C1.c1_kernel_hK_free
#print axioms KWS1278C1.c1_kernel_hK_free
