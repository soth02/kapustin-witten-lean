import KWPoissonBoxC1
import KWPoissonMollification
import KWPoissonBootstrap

noncomputable section
open KWCoordinateLaplacian KWPoisson KWPoissonBootstrap
namespace KWInteriorRegularity

/-- Interior regularity for continuous distributional solutions on the physical
three-dimensional coordinate space, with its own volume and Cartesian Laplacian. -/
theorem base_gain : BaseGain := by
  intro O hO _ u g hu hg hw q hq
  obtain ⟨R,hR,_,h⟩ := KWPoissonMollification.local_approximation hO hu hg hw hq
  exact (c1_near hR (g := g) h).contDiffWithinAt

theorem local_gain : LocalGain := KWPoissonBootstrap.local_gain base_gain

theorem box_solvers : KWBoxLinear.PoissonBoxes := boxes_of_gain local_gain

theorem half_space_gain : KWScalarBox.PoissonGain := half_gain local_gain

end KWInteriorRegularity
