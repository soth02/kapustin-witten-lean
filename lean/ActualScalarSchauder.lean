import ActualScalarPairBound
import ScalarSchauderAssembly

/-! Standalone proof of the exact original083 scalar Schauder predicate.
Both conclusions hold for the original actual derivatives and nested
Pi-norm cubes, with one constant before all scalar data. -/
namespace KWActualScalarSchauder

/-- The scalar Schauder supplier is proved, with no analytic premise.
This is a smooth a-priori estimate. It does not construct a scalar
solution, regularize a rough weak field, or supply a KW inverse. -/
theorem actual_classical_scalar_schauder :
    KWA3ScalarSchauder.ClassicalScalarSchauder :=
  KWScalarSchauderAssembly.classical_scalar_schauder_of_local_pair
    KWActualScalarPairBound.actual_local_scalar_pair_bound

end KWActualScalarSchauder
