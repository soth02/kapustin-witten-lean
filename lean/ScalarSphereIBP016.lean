import Input1AnnularBalance012
import RadialFactor014
import PositiveRadialMass015
import Mathlib.MeasureTheory.Function.LocallyIntegrable
open MeasureTheory Metric Set Input1AnnularTrace011
namespace Input1ScalarSphereIBP016
theorem scalar_sphere_ibp (g : E → ℝ) (j : Fin 3)
    (hg : ContDiff ℝ 1 g) :
    Integrable
      (fun omega : sphere (0 : E) 1 =>
        (fderiv ℝ g (omega : E)) (tangent (omega : E) j))
      ((volume : Measure E).toSphere) ∧
    Integrable
      (fun omega : sphere (0 : E) 1 => (omega : E) j * g (omega : E))
      ((volume : Measure E).toSphere) ∧
    (∫ omega : sphere (0 : E) 1,
      (fderiv ℝ g (omega : E)) (tangent (omega : E) j)
      ∂((volume : Measure E).toSphere)) =
      2 * (∫ omega : sphere (0 : E) 1,
        (omega : E) j * g (omega : E)
        ∂((volume : Measure E).toSphere)) := by
  have ht : Continuous (fun p : E => tangent p j) :=
    continuous_const.sub (((EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous).smul continuous_id)
  have hA : Continuous (fun p : E => (fderiv ℝ g p) (tangent p j)) :=
    (hg.continuous_fderiv_apply le_rfl).comp (continuous_id.prodMk ht)
  have hB : Continuous (fun p : E => p j * g p) :=
    (EuclideanSpace.proj j : E →L[ℝ] ℝ).continuous.mul hg.continuous
  refine ⟨(hA.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _),
    (hB.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _), ?_⟩
  obtain ⟨chi, hc, hs, _, _, _, hm⟩ :=
    Input1PositiveRadialMass015.exists_positive_radial_cutoff
  obtain ⟨ha, hb, he⟩ :=
    Input1AnnularBalance012.annular_integrated_balance chi g j hc hg hs
  have fa := Input1PolarFactor014.radial_factor chi
    (fun p => (fderiv ℝ g p) (tangent p j)) ha
  have hb' : Integrable (fun x : E =>
      (chi ‖x‖ / ‖x‖) * ((radial x) j * g (radial x))) := by
    simpa only [mul_assoc] using hb
  have fb := Input1PolarFactor014.radial_factor chi (fun p => p j * g p) hb'
  change (∫ x : E, (chi ‖x‖ / ‖x‖) *
    (fderiv ℝ g (radial x)) (tangent (radial x) j)) = _ at fa
  change (∫ x : E, (chi ‖x‖ / ‖x‖) * ((radial x) j * g (radial x))) = _ at fb
  simp only [← mul_assoc] at fb
  rw [fa, fb] at he
  apply (mul_left_cancel₀ (ne_of_gt hm))
  calc
    _ = 2 * ((∫ r in Ioi (0 : ℝ), r * chi r) *
      (∫ omega : sphere (0 : E) 1, (omega : E) j * g (omega : E)
        ∂((volume : Measure E).toSphere))) := he
    _ = _ := by ring

end Input1ScalarSphereIBP016
