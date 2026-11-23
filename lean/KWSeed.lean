import AdmissibleDataFixture

/-! A small entry point for the reference two-knot geometry. -/
namespace KWScaffold

open KWTargetApproximation KWTargetAdmissibleDataFixture

theorem reference_geometry : ValidData data := valid_data

theorem reference_profiles (j : Fin 2) : data.profile j 0 = 1 := profiles_nonzero j

theorem unbent_geometry : ValidGeometry data 0 := zero_geometry

end KWScaffold
