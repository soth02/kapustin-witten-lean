import ActualFiniteOrderBootstrap
import A3InteriorRegularityAssembly
import A3BranchGood

/-! Discharge the original smoothing APPLICATION, not a weakened regularity
predicate. The radius is chosen before every amplitude and weak carrier. -/
noncomputable section
set_option autoImplicit false
namespace KWActualInteriorSmoothing
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWRegularityImports KWA3EnergyCarrier KWA3EuclideanInteriorEntry
open KWA3PhysicalWeakField KWA3InteriorRegularityAssembly KWA3BranchGood
open KWA3ApproximationSmooth KWActualFiniteOrderBootstrap

theorem actual_local_elliptic_smoothing (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (nu : ℝ) (hnu : 0≤nu) :
    LocalEllipticSmoothing d s nu hnu := by
  intro X he
  exact actual_local_smooth_representatives d s hg nu hnu X he

/-- The exact original supplier is proved. ScalarData remains supplied;
only its scalar-smoothness clause is consumed by the radius choice here. -/
theorem actual_small_interior_smoothing (d : Data) (hd : ValidData d)
    (hs : ScalarData d) (nu : ℝ) (hnu : 0≤nu) : SmallInteriorSmoothing d nu hnu := by
  obtain ⟨rho,hrho,hgeom⟩ := small_geometry_and_approximation_smooth d hd hs.1
  refine ⟨rho,hrho,?_⟩
  intro s hsize
  exact actual_local_elliptic_smoothing d s (hgeom s hsize).1 nu hnu

end KWActualInteriorSmoothing
