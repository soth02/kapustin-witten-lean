import Input1UpperGraphGeometry1547
import Mathlib.Algebra.Group.Pointwise.Set.Scalar
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open scoped Pointwise
namespace Input1ConePatchImage1554
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547

noncomputable def planar (q : Space) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0, q 1]
noncomputable def coneMap (q : Space) : Space := q 2 • graphVec (planar q)
noncomputable def coneRegion (s : Set Sphere) : Set Space :=
  {q | ∃ hz : planar q ∈ B, graph ⟨planar q, hz⟩ ∈ s ∧ 0 < q 2 ∧ q 2 < 1}

theorem cone_image (s : Set Sphere) (hsu : s ⊆ upper) :
    coneMap '' coneRegion s = Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere → Space) '' s) := by
  ext v
  constructor
  · rintro ⟨q, ⟨hz, hp, h0, h1⟩, rfl⟩
    exact ⟨q 2, ⟨h0, h1⟩, (graph ⟨planar q, hz⟩).val,
      ⟨graph ⟨planar q, hz⟩, hp, rfl⟩, rfl⟩
  · rintro ⟨r, hr, _, ⟨p, hp, rfl⟩, rfl⟩
    let q := coordVec ![(diskCoordinates p) 0, (diskCoordinates p) 1, r]
    have hplan : planar q = diskCoordinates p := by ext i; fin_cases i <;> rfl
    have hrad : q 2 = r := rfl
    have hz : planar q ∈ B := hplan ▸ diskCoordinates_mem_B p (hsu hp)
    have hg : graph ⟨planar q, hz⟩ = p := by
      have hh := graph_diskCoordinates p (hsu hp)
      simpa only [hplan] using hh
    refine ⟨q, ⟨hz, ?_, hrad ▸ hr.1, hrad ▸ hr.2⟩, ?_⟩
    · rw [hg]; exact hp
    · change q 2 • (graph ⟨planar q, hz⟩).val = r • p.val
      rw [hg, hrad]

theorem continuous_planar : Continuous planar := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3)).continuous
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous

theorem measurable_coneRegion (s : Set Sphere) (hs : MeasurableSet s) :
    MeasurableSet (coneRegion s) := by
  have hB : MeasurableSet (B : Set E) := by
    have he : (B : Set E) = Metric.ball 0 1 := by
      ext z
      simp [RegularDistribution1545.B, Metric.mem_ball, dist_zero_right]
    rw [he]
    exact Metric.isOpen_ball.measurableSet
  have ht : MeasurableSet ((Subtype.val : B → E) '' (graph ⁻¹' s)) :=
    hB.subtype_image (hs.preimage measurable_graph)
  have he : coneRegion s =
      (planar ⁻¹' ((Subtype.val : B → E) '' (graph ⁻¹' s))) ∩
      {q : Space | 0 < q 2} ∩ {q : Space | q 2 < 1} := by
    ext q
    constructor
    · rintro ⟨hz, hp, h0, h1⟩
      exact ⟨⟨⟨⟨planar q, hz⟩, hp, rfl⟩, h0⟩, h1⟩
    · rintro ⟨⟨⟨z, hp, he⟩, h0⟩, h1⟩
      have hz : planar q ∈ B := he ▸ z.property
      refine ⟨hz, ?_, h0, h1⟩
      have hz' : (⟨planar q, hz⟩ : B) = z := Subtype.ext he.symm
      simpa only [hz'] using hp
  rw [he]
  exact ((ht.preimage continuous_planar.measurable).inter
    (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).measurableSet).inter
    (isOpen_lt (EuclideanSpace.proj (2 : Fin 3)).continuous continuous_const).measurableSet

theorem patch_adapter (s : Set Sphere) (hs : MeasurableSet s) (hsu : s ⊆ upper) :
    MeasurableSet (coneRegion s) ∧
    coneMap '' coneRegion s = Ioo (0 : ℝ) 1 • ((Subtype.val : Sphere → Space) '' s) :=
  ⟨measurable_coneRegion s hs, cone_image s hsu⟩
end Input1ConePatchImage1554
