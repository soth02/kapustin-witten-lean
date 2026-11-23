import Input1ConePatchImage1554
import Input1ConeDifferential1553
import Input1ConeInjective1552
import Mathlib.MeasureTheory.Function.Jacobian
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped Pointwise ENNReal
namespace Input1ConeJacobian1557
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547 Input1ConePatchImage1554

theorem region_subset (s : Set Sphere) :
    coneRegion s ⊆ Input1ConeDifferential1553.coneDomain := by
  rintro q ⟨hz, _, h0, h1⟩
  exact ⟨hz, h0, h1⟩

theorem cone_patch_volume (s : Set Sphere) (hs : MeasurableSet s) (hsu : s ⊆ upper) :
    (∫⁻ q in coneRegion s, ENNReal.ofReal (q 2 ^ 2 / height (planar q))
      ∂(volume : Measure Space)) =
    (volume : Measure Space) (Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere → Space) '' s)) := by
  have hd : ∀ q ∈ coneRegion s,
      HasFDerivWithinAt coneMap (Input1ConeDifferential1553.D q) (coneRegion s) q := by
    intro q hq
    exact (Input1ConeDifferential1553.cone_hasFDerivAt q (region_subset s hq)).hasFDerivWithinAt
  have hi : InjOn coneMap (coneRegion s) := by
    apply Input1UpperAreaL11549.cone_injective.mono
    exact region_subset s
  have hj := MeasureTheory.lintegral_abs_det_fderiv_eq_addHaar_image
    (volume : Measure Space) (measurable_coneRegion s hs) hd hi
  rw [cone_image s hsu] at hj
  rw [← hj]
  apply setLIntegral_congr_fun (measurable_coneRegion s hs)
  apply Filter.Eventually.of_forall
  intro q hq
  rw [Input1ConeDifferential1553.D_det q (region_subset s hq)]
  exact congrArg ENNReal.ofReal (abs_of_nonneg
    (div_nonneg (sq_nonneg (q 2)) (le_of_lt (height_pos _ (region_subset s hq).1)))).symm
end Input1ConeJacobian1557
