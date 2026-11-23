import Kernel161

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace PoissonInterior165

noncomputable def hUnit (x : PoissonC161.E) : ℝ :=
  ∫ w : PoissonC161.S, PoissonC161.areaKernel x w *
    PoissonC161.sign ((w : PoissonC161.E) 2) ∂PoissonC161.area

-- Statement-only diagnostic: no assertion of harmonicity is made here.
noncomputable def kernelHarmonicityTarget : Prop :=
  ∀ (w : PoissonC161.S) (x : PoissonC161.E), x ≠ (w : PoissonC161.E) →
    KWP7Ball459.lap (fun z => PoissonC161.areaKernel z w) x = 0

end PoissonInterior165
