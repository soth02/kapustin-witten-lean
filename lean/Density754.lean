import KerRealStep5HardyPrimitiveFlux751
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness
import Mathlib.Topology.Algebra.Support
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
namespace KerRealStep5A5Completion754
abbrev Pos := {y : ℝ // y ∈ Ioi (0 : ℝ)}
attribute [local instance] MeasureTheory.Measure.Subtype.measureSpace
local instance : LocallyCompactSpace Pos := isOpen_Ioi.locallyCompactSpace
local instance : IsFiniteMeasureOnCompacts (volume : Measure Pos) := by
  constructor
  intro K hK
  rw [← volume_image_subtype_coe measurableSet_Ioi K]
  exact (hK.image continuous_subtype_val).measure_lt_top

/-- The compact support of a function on the open ray stays a positive distance
from the missing endpoint after zero extension. -/
theorem zero_extend_core {n : ℕ} (g : Pos → EuclideanSpace ℝ (Fin n))
    (hg : Continuous g) (hs : HasCompactSupport g) :
    Continuous (Subtype.val.extend g 0) ∧
    HasCompactSupport (Subtype.val.extend g 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ x, x ≤ c → Subtype.val.extend g 0 x = 0 := by
  have hcont : Continuous (Subtype.val.extend g 0) :=
    hs.continuous_extend_zero isOpen_Ioi hg
  have hsupp := hs.extend_zero continuous_subtype_val
  refine ⟨hcont, hsupp, ?_⟩
  let K : Set ℝ := Subtype.val '' tsupport g
  have hK : IsCompact K := hs.image continuous_subtype_val
  have hpos : ∀ x ∈ K, 0 < x := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  by_cases hn : K.Nonempty
  · obtain ⟨m, hm⟩ := hK.exists_isLeast hn
    refine ⟨m / 2, by linarith [hpos m hm.1], ?_⟩
    intro x hx
    by_contra hne
    have hxK : x ∈ K := hs.tsupport_extend_zero_subset continuous_subtype_val
      (subset_tsupport _ hne)
    have := hm.2 hxK
    linarith [hpos m hm.1]
  · refine ⟨1, by norm_num, ?_⟩
    intro x _
    by_contra hne
    exact hn ⟨x, hs.tsupport_extend_zero_subset continuous_subtype_val
      (subset_tsupport _ hne)⟩

/-- Quantitative density of the actual accepted Hardy core, in half-line L2.
The source is arbitrary, not assumed continuous or zero near the endpoint. -/
theorem core_dense {n : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin n))
    (hf : MemLp f 2 (volume.restrict (Ioi 0)))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin n),
      Continuous g ∧ HasCompactSupport g ∧
      (∃ c : ℝ, 0 < c ∧ ∀ x, x ≤ c → g x = 0) ∧
      MemLp g 2 (volume.restrict (Ioi 0)) ∧
      eLpNorm (f - g) 2 (volume.restrict (Ioi 0)) ≤ ε := by
  have hmap : (volume : Measure Pos).map Subtype.val = volume.restrict (Ioi 0) :=
    map_comap_subtype_coe measurableSet_Ioi volume
  have he := MeasurableEmbedding.subtype_coe (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))
  have hfp : MemLp (fun y : Pos => f y) 2 volume := by
    rw [← hmap] at hf
    exact he.memLp_map_measure_iff.mp hf
  obtain ⟨g, hs, happ, hg, hgm⟩ :=
    hfp.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hε
  obtain ⟨hcont, hsupp, hz⟩ := zero_extend_core g hg hs
  refine ⟨Subtype.val.extend g 0, hcont, hsupp, hz, ?_, ?_⟩
  · rw [← hmap, he.memLp_map_measure_iff]
    simpa only [Function.extend_comp Subtype.val_injective] using hgm
  · rw [← hmap, he.eLpNorm_map_measure]
    simpa only [Function.comp_def, Pi.sub_apply, Subtype.val_injective.extend_apply] using happ

end KerRealStep5A5Completion754
