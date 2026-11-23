import Input2ExceptionalGeometry
import Input2ExceptionalK0PSD

set_option autoImplicit false
noncomputable section
open scoped Matrix
open Input2AngularForm Input2AngularGauge Input2ExceptionalChart
namespace Input2ExceptionalGeometryK0

noncomputable def coeff (_s : ℝ) : Coeff :=
  ![![![-1/1000, 0, 0, 0],
      ![0, 51/500, 0, 0],
      ![0, 0, 109/1000, 0],
      ![0, 0, 0, 3/25]],
    ![![0, 0, 0, 0],
      ![0, 33/500, 0, 0],
      ![0, 0, 161/1000, 0],
      ![0, 0, 0, 131/500]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]],
    ![![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0],
      ![0, 0, 0, 0]]]

theorem coeff_symm (s : ℝ) (h i j : Fin 4) : coeff s h i j = coeff s h j i := by
  fin_cases h <;> fin_cases i <;> fin_cases j <;> rfl

noncomputable def terms00 : List Term :=
  [(-1,4,4), (3000,4,2), (1250000,4,0), (-1000,2,4), (186500,2,2), (750000,2,0), (250000,0,2), (2000000,0,0)]

noncomputable def terms01 : List Term :=
  [(-1000000,2,3)]

noncomputable def terms02 : List Term :=
  [(-80500,5,3), (-55000,3,3), (500000,3,1), (1000000,1,1)]

noncomputable def terms03 : List Term :=
  [(-1000000,1,4)]

noncomputable def terms11 : List Term :=
  [(-2178,8,4), (-6732,6,4), (-165000,6,2), (27798,4,4), (-54000,4,2), (1125000,4,0), (51000,2,4), (144750,2,2), (-1625000,2,0), (125000,0,2), (1000000,0,0)]

noncomputable def terms12 : List Term :=
  [(-1000000,3,2), (-1000000,1,2)]

noncomputable def terms13 : List Term :=
  [(-49000,5,3), (-4500,3,3), (250000,3,1)]

noncomputable def terms22 : List Term :=
  [(-25921,8,4), (-35098,6,4), (-805000,6,2), (149119,4,4), (156000,4,2), (2250000,4,0), (109000,2,4), (296500,2,2), (-5250000,2,0), (250000,0,2), (4000000,0,0)]

noncomputable def terms23 : List Term :=
  [(-1000000,2,3), (-2000000,0,3)]

noncomputable def terms33 : List Term :=
  [(-34322,8,4), (-31440,6,4), (-655000,6,2), (123800,4,4), (213000,4,2), (625000,4,0), (60000,2,4), (153750,2,2), (-1625000,2,0), (125000,0,2), (1000000,0,0)]

noncomputable def terms : Fin 4 → Fin 4 → List Term :=
  ![![terms00, terms01, terms02, terms03],
    ![terms01, terms11, terms12, terms13],
    ![terms02, terms12, terms22, terms23],
    ![terms03, terms13, terms23, terms33]]

noncomputable def normalizer (b r : ℝ) := 1000000*b^2*r^2

noncomputable def denominator (t : ℝ) : ℝ := 500000*(t)^2*(1-t)^2*(1+t)^2*(1+t^2)^8

theorem denominator_pos (t : ℝ) (ht : 0<t) (hu : t<1) : 0<denominator t := by
  have hh := sub_pos.mpr hu
  unfold denominator
  positivity

end Input2ExceptionalGeometryK0
