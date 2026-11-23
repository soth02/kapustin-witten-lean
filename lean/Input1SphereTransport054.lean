import Input1DiskSquareTransfer1579
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1UpperGraphGeometry1547
namespace Input1SphereTransport054

theorem sphere_smooth_ae_of_disk (f0 : Sphere → V)
    (G : E → RegularDistribution1545.I → ℂ)
    (hG : ∀ j : RegularDistribution1545.I, ContDiffOn ℝ ∞ (fun z => G z j) B)
    (hae : ∀ᵐ z ∂(volume.restrict B),
      ∀ j : RegularDistribution1545.I, ((pullback f0 z j : ℝ) : ℂ) = G z j) :
    ∃ H : E → V, ContDiffOn ℝ ∞ H B ∧ ∀ᵐ p ∂area, f0 p = H (diskCoordinates p) := by
  -- (1) the real-part representative, built coordinatewise in `V = EuclideanSpace ℝ I`
  refine ⟨fun z => (WithLp.equiv 2 (RegularDistribution1545.I → ℝ)).symm
      (fun j => (G z j).re), ?_, ?_⟩
  · refine (contDiffOn_piLp 2).2 fun j => ?_
    exact Complex.reCLM.contDiff.comp_contDiffOn (hG j)
  · -- (2) the a.e. identity on the disk, as an identity in `V`
    have h1 : ∀ᵐ z ∂(volume.restrict B), pullback f0 z =
        (WithLp.equiv 2 (RegularDistribution1545.I → ℝ)).symm (fun j => (G z j).re) := by
      filter_upwards [hae] with z hz
      refine PiLp.ext fun j => ?_
      have hre := congrArg Complex.re (hz j)
      rw [Complex.ofReal_re] at hre
      rw [hre]
      rfl
    -- (3) transfer to the chart measure `map diskCoordinates area` (1559)
    have h2 : ∀ᵐ z ∂(Measure.map diskCoordinates area), pullback f0 z =
        (WithLp.equiv 2 (RegularDistribution1545.I → ℝ)).symm (fun j => (G z j).re) := by
      rw [Input1OriginalChartArea1559.original_chart_area]
      exact (withDensity_absolutelyContinuous _ _).ae_le h1
    -- (4) pull back along the chart
    have h3 := ae_of_ae_map measurable_diskCoordinates.aemeasurable h2
    -- (5) recover `f0` from its pullback on the upper hemisphere (1579)
    filter_upwards [h3, Input1DiskSquareTransfer1579.ae_area_upper] with p hp hup
    rw [← Input1DiskSquareTransfer1579.pullback_diskCoordinates f0 p hup]
    exact hp

end Input1SphereTransport054
