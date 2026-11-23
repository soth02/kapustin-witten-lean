import Input1UpperGraphGeometry1547
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace Input1CompactSquareL11560
open Input1UpperGraphGeometry1547 KWKerRealSourceBindCore717

theorem coordinate_norm_le (v : V) (i : RegularDistribution1545.I) :
    ‖(v i : ℂ)‖ ≤ ‖v‖ := by
  simpa only [Complex.norm_real, Real.norm_eq_abs] using (PiLp.norm_apply_le v i)

theorem compact_coordinate_integrable
    (f : E → V) (hf : Measurable f) (K : Set E) (hK : IsCompact K)
    (hsq : IntegrableOn (fun z => ‖f z‖ ^ 2) K volume)
    (i : RegularDistribution1545.I) :
    IntegrableOn (fun z => (f z i : ℂ)) K volume := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := volume)⟩
  have h2 : MemLp f 2 (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hsq
  have hc : AEStronglyMeasurable (fun z => (f z i : ℂ)) (volume.restrict K) :=
    (Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous).measurable.comp hf
      |>.aestronglyMeasurable
  exact (h2.norm.mono' hc (Filter.Eventually.of_forall fun z => coordinate_norm_le (f z) i)).integrable
    (by norm_num)

theorem compact_square_to_coordL1
    (f : Input1UpperGraphGeometry1547.E → KWKerRealSourceBindCore717.V)
    (hf : Measurable f)
    (hsq : ∀ K : Set Input1UpperGraphGeometry1547.E, IsCompact K →
      K ⊆ Input1UpperGraphGeometry1547.B → IntegrableOn (fun z => ‖f z‖ ^ 2) K volume) :
    RegularDistribution1545.CoordL1 (fun z i => (f z i : ℂ)) := by
  intro i
  have hB : IsOpen B := isOpen_lt continuous_norm continuous_const
  apply (locallyIntegrableOn_iff hB.isLocallyClosed).mpr
  intro K hKB hK
  exact compact_coordinate_integrable f hf K hK (hsq K hK hKB) i
end Input1CompactSquareL11560
