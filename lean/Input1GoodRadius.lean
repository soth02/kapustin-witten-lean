import KerRealPolarNullTransport1188
import Input1ActualSmooth1565
import Input1ConeEquation061
set_option autoImplicit false
noncomputable section
open MeasureTheory Set KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWKerRealRadialClose719 Input1UpperGraphGeometry1547 KWA3StaticSlices KWA3SliceMeasure
open scoped ContDiff
namespace Input1GoodRadius

/-- Undo the positive radial weight and restore the forward angular frame on one sphere. -/
def slice (lambda r : ℝ) (g : Space → V) (z : E) : V :=
  r ^ lambda • frame 1 (graphVec z) (g (r • graphVec z))

theorem slice_smooth (lambda r : ℝ) (hr : 0 < r) (g : Space → V)
    (hg : ContDiffOn ℝ ∞ g {x : Space | 0 < x 2}) :
    ContDiffOn ℝ ∞ (slice lambda r g) B := by
  have hv := Input1ActualSmooth1565.graphVec_smooth
  have hrg : ContDiffOn ℝ ∞ (fun z => r • graphVec z) B := contDiffOn_const.smul hv
  have hval := hg.comp hrg (fun z hz => show 0 < r * height z from mul_pos hr (height_pos z hz))
  have hc (i : Fin 3) : ContDiffOn ℝ ∞ (fun z => graphVec z i) B :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
  apply contDiffOn_const.smul
  exact ((hc 2).smul hval).add
    (((contDiffOn_const.mul (hc 0)).smul (gamma1.contDiff.comp_contDiffOn hval))) |>.add
    ((contDiffOn_const.mul (hc 1)).smul (gamma2.contDiff.comp_contDiffOn hval))

theorem slice_recovers (lambda r : ℝ) (hr : 0 < r) (g : Space → V)
    (p : Sphere) (hp : p ∈ upper) (v : V)
    (hv : g (r • p.val) = r ^ (-lambda) • Uinv p v) :
    slice lambda r g (diskCoordinates p) = v := by
  have hpv : graphVec (diskCoordinates p) = p.val := congrArg Subtype.val (graph_diskCoordinates p hp)
  rw [slice, hpv, hv, frame_smul_input]
  change r ^ lambda • (r ^ (-lambda) • U p (Uinv p v)) = v
  rw [U_Uinv, smul_smul, Real.rpow_neg hr.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_smul]

/-- A spatial a.e. representative may fail on the whole unit sphere. Polar transport
selects one common positive radius with a.e. agreement on the original upper area. -/
theorem disk_representative (lambda : ℝ) (f : Sphere → V) (F g : Space → V)
    (hray : ∀ r : ℝ, 0 < r → ∀ p : Sphere, F (r • p.val) = r ^ (-lambda) • Uinv p (f p))
    (hg : ContDiffOn ℝ ∞ g {x : Space | 0 < x 2})
    (hag : ∀ᵐ z ∂spatialMeasure,
      F ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z) = g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z)) :
    ∃ H : E → V, ContDiffOn ℝ ∞ H B ∧ ∀ᵐ p ∂area, f p = H (diskCoordinates p) := by
  let P (z : SpatialPoint) := F ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z) =
    g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm z)
  have hprod : ∀ᵐ q ∂((volume : Measure ℝ).prod area),
      P (fun i => Real.exp q.1 * q.2.val i) :=
    KerRealPolarNullTransport1188.polar_null_transport1188 {z | ¬ P z} hag
  obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod hprod).exists
  let r := Real.exp s
  have hr : 0 < r := Real.exp_pos _
  refine ⟨slice lambda r g, slice_smooth lambda r hr g hg, ?_⟩
  filter_upwards [hs, ae_restrict_mem upper_open.measurableSet] with p hsp hp
  change F (r • p.val) = g (r • p.val) at hsp
  exact (slice_recovers lambda r hr g p hp (f p) (hsp.symm.trans (hray r hr p))).symm

end Input1GoodRadius
#print axioms Input1GoodRadius.disk_representative
