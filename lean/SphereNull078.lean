/-
Packet 078, lane C: the great circle `x₁ = 0` of the unit sphere of `E3` is
`σplus`-null.  The set deliberately contains BOTH the `φ = ±π` slit of the
hemisphere chart AND the north pole, so it absorbs every chart exclusion at once.

The argument is the written one, with nothing sampled and nothing assumed:
`σplus = volume.toSphere.restrict Splus ≤ volume.toSphere`, `toSphere_apply'`
turns the sphere measure into the Lebesgue measure of the open cone
`Ioo 0 1 • ((↑) '' S)`, that cone sits inside the coordinate hyperplane
`ker (EuclideanSpace.projₗ 1)`, which is a PROPER submodule of `E3` because it
misses `EuclideanSpace.single 1 1`, and `Measure.addHaar_submodule` gives it
Lebesgue measure zero.  Measurability of `S` is proved (it is closed), not assumed.
-/
import MeasureInterface078

set_option autoImplicit false

noncomputable section

namespace KWLaneC078

open MeasureTheory Measure Metric Set
open KWPhysPolar KWAngularCarrier
open scoped Pointwise ENNReal

/-- The great circle `x₁ = 0` inside the unit sphere of the actual space `E3`. -/
def nullSlice078 : Set (Metric.sphere (0 : E3) 1) :=
  {w : Metric.sphere (0 : E3) 1 | (w : E3) 1 = 0}

/-- The coordinate hyperplane `{x | x 1 = 0}`, as an honest `Submodule ℝ E3`. -/
def hyperplane078 : Submodule ℝ E3 :=
  LinearMap.ker (EuclideanSpace.projₗ (1 : Fin 3) : E3 →ₗ[ℝ] ℝ)

theorem mem_hyperplane078 {x : E3} : x ∈ hyperplane078 ↔ x 1 = 0 :=
  LinearMap.mem_ker

/-- The hyperplane is proper: it misses the first coordinate vector. -/
theorem hyperplane078_ne_top : hyperplane078 ≠ ⊤ := by
  intro h
  have hx : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ∈ hyperplane078 := by
    rw [h]; exact Submodule.mem_top
  rw [mem_hyperplane078, EuclideanSpace.single_apply] at hx
  simp at hx

/-- `S` is closed, hence measurable: the coordinate map is continuous on the sphere. -/
theorem measurableSet_nullSlice078 : MeasurableSet nullSlice078 := by
  have hc : Continuous fun w : Metric.sphere (0 : E3) 1 => (w : E3) 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  exact (isClosed_eq hc continuous_const).measurableSet

/-- The open cone over the slice lies in the coordinate hyperplane. -/
theorem cone_subset_hyperplane078 :
    (Set.Ioo (0 : ℝ) 1) • ((↑) '' nullSlice078) ⊆ (hyperplane078 : Set E3) := by
  rintro x ⟨r, -, y, ⟨w, hw, rfl⟩, rfl⟩
  refine mem_hyperplane078.2 ?_
  have hw1 : (w : E3) 1 = 0 := hw
  show (r • (w : E3)) 1 = 0
  rw [PiLp.smul_apply, hw1, smul_zero]

/-- Lebesgue measure of the cone is zero, because a proper submodule is Haar-null. -/
theorem volume_cone_zero078 :
    (volume : Measure E3) ((Set.Ioo (0 : ℝ) 1) • ((↑) '' nullSlice078)) = 0 :=
  measure_mono_null cone_subset_hyperplane078
    (Measure.addHaar_submodule (volume : Measure E3) hyperplane078 hyperplane078_ne_top)

/-- The unrestricted sphere measure of the great circle is zero. -/
theorem toSphere_nullSlice078 :
    (volume : Measure E3).toSphere nullSlice078 = 0 := by
  rw [Measure.toSphere_apply' _ measurableSet_nullSlice078, volume_cone_zero078, mul_zero]

/-- MAIN: the great circle `x₁ = 0` is `σplus`-null. -/
theorem sigmaPlus_slice_null078 :
    KWAngularCarrier.σplus {w : Metric.sphere (0 : KWPhysPolar.E3) 1 | (w : KWPhysPolar.E3) 1 = 0}
      = 0 := by
  refine le_antisymm ?_ (zero_le _)
  calc KWAngularCarrier.σplus nullSlice078
      = ((volume : Measure E3).toSphere.restrict Splus) nullSlice078 := rfl
    _ ≤ (volume : Measure E3).toSphere nullSlice078 := Measure.restrict_apply_le _ _
    _ = 0 := toSphere_nullSlice078

/-- Corollary: the closed half of that great circle is null too. -/
theorem sigmaPlus_halfSlice_null078 :
    KWAngularCarrier.σplus
      {w : Metric.sphere (0 : KWPhysPolar.E3) 1 |
        (w : KWPhysPolar.E3) 1 = 0 ∧ (w : KWPhysPolar.E3) 0 ≤ 0} = 0 :=
  measure_mono_null (fun _ hw => hw.1) sigmaPlus_slice_null078

/-- The slice is a measurable set (stated on the literal set-builder form). -/
theorem measurableSet_slice078 :
    MeasurableSet {w : Metric.sphere (0 : KWPhysPolar.E3) 1 | (w : KWPhysPolar.E3) 1 = 0} :=
  measurableSet_nullSlice078

end KWLaneC078
