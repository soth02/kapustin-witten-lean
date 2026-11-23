import Input1UpperGraphGeometry1547
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set Classical
namespace Input1PullbackMeasurable1552
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

theorem measurableSet_B : MeasurableSet B := by
  exact (isOpen_lt continuous_norm continuous_const).measurableSet

theorem measurable_pullback (f0 : Sphere → V) (hf0 : Measurable f0) :
    Measurable (Input1UpperGraphGeometry1547.pullback f0) := by
  exact (hf0.comp measurable_graph).dite measurable_const measurableSet_B

end Input1PullbackMeasurable1552
