import KerRealSourceBindCore717
import RegularDistribution1545
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Set
open Classical
namespace Input1UpperGraphGeometry1547
open KWKerRealSourceBindCore717
abbrev E := RegularDistribution1545.E
abbrev B := RegularDistribution1545.B

noncomputable def coordVec (c : Fin 3 → ℝ) : Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm c
noncomputable def height (z : E) : ℝ := Real.sqrt (1 - z 0 ^ 2 - z 1 ^ 2)
noncomputable def graphVec (z : E) : Space := coordVec ![z 0, z 1, height z]

theorem mem_B_iff (z : E) : z ∈ B ↔ z 0 ^ 2 + z 1 ^ 2 < 1 := by
  have h := EuclideanSpace.ball_zero_eq (n := Fin 2) (1 : ℝ) (by norm_num)
  have he : z ∈ B ↔ z ∈ Metric.ball (0 : E) 1 := by
    simp [RegularDistribution1545.B, Metric.mem_ball, dist_zero_right]
  rw [he, h]
  simp [Fin.sum_univ_succ]

theorem radicand_pos (z : E) (hz : z ∈ B) : 0 < 1 - z 0 ^ 2 - z 1 ^ 2 := by
  have := (mem_B_iff z).mp hz
  linarith

theorem height_pos (z : E) (hz : z ∈ B) : 0 < height z :=
  Real.sqrt_pos.mpr (radicand_pos z hz)

theorem height_sq (z : E) (hz : z ∈ B) : height z ^ 2 = 1 - z 0 ^ 2 - z 1 ^ 2 :=
  Real.sq_sqrt (le_of_lt (radicand_pos z hz))

theorem graphVec_mem_sphere (z : E) (hz : z ∈ B) :
    graphVec z ∈ Metric.sphere (0 : Space) 1 := by
  rw [EuclideanSpace.sphere_zero_eq (1 : ℝ) (by norm_num)]
  simp only [Set.mem_setOf_eq]
  simpa [graphVec, coordVec, Fin.sum_univ_succ] using
    (show z 0 ^ 2 + (z 1 ^ 2 + height z ^ 2) = 1 ^ 2 by rw [height_sq z hz]; ring)

noncomputable def graph (z : B) : Sphere := ⟨graphVec z.val, graphVec_mem_sphere z.val z.property⟩
noncomputable def diskCoordinates (p : Sphere) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.val 0, p.val 1]
noncomputable def pullback (f0 : Sphere → V) : E → V :=
  fun z => if hz : z ∈ B then f0 (graph ⟨z, hz⟩) else 0
noncomputable def GraphRel (x : E) (p : Sphere) : Prop :=
  p.val 0 = x 0 ∧ p.val 1 = x 1 ∧ 0 < p.val 2
noncomputable def Pullback (f0 : Sphere → V) (f : E → V) : Prop :=
  ∀ x ∈ B, ∀ p : Sphere, GraphRel x p → f x = f0 p

theorem graph_mem_upper (z : B) : graph z ∈ upper := by
  exact height_pos z.val z.property

theorem diskCoordinates_graph (z : B) : diskCoordinates (graph z) = z.val := by
  ext i
  fin_cases i <;> rfl

theorem sphere_squares (p : Sphere) : p.val 0 ^ 2 + p.val 1 ^ 2 + p.val 2 ^ 2 = 1 := by
  have hp := p.property
  change p.val ∈ Metric.sphere (0 : Space) 1 at hp
  rw [EuclideanSpace.sphere_zero_eq (1 : ℝ) (by norm_num)] at hp
  simpa [Fin.sum_univ_succ, add_assoc] using hp

theorem diskCoordinates_mem_B (p : Sphere) (hp : p ∈ upper) : diskCoordinates p ∈ B := by
  rw [mem_B_iff]
  have hs := sphere_squares p
  have ht : 0 < p.val 2 := hp
  change p.val 0 ^ 2 + p.val 1 ^ 2 < 1
  nlinarith [sq_pos_of_pos ht]

theorem height_diskCoordinates (p : Sphere) (hp : p ∈ upper) :
    height (diskCoordinates p) = p.val 2 := by
  have hs := sphere_squares p
  have ht : 0 < p.val 2 := hp
  unfold height
  change Real.sqrt (1 - p.val 0 ^ 2 - p.val 1 ^ 2) = p.val 2
  rw [show 1 - p.val 0 ^ 2 - p.val 1 ^ 2 = p.val 2 ^ 2 by linarith]
  rw [Real.sqrt_sq_eq_abs, abs_of_pos ht]

theorem graph_diskCoordinates (p : Sphere) (hp : p ∈ upper) :
    graph ⟨diskCoordinates p, diskCoordinates_mem_B p hp⟩ = p := by
  apply Subtype.ext
  ext i
  fin_cases i
  · rfl
  · rfl
  · exact height_diskCoordinates p hp

theorem graph_eq_of_GraphRel (x : E) (hx : x ∈ B) (p : Sphere) (hp : GraphRel x p) :
    graph ⟨x, hx⟩ = p := by
  have he : diskCoordinates p = x := by
    ext i
    fin_cases i
    · exact hp.1
    · exact hp.2.1
  have hu : p ∈ upper := hp.2.2
  have h := graph_diskCoordinates p hu
  simpa only [he] using h

theorem pullback_spec (f0 : Sphere → V) : Pullback f0 (pullback f0) := by
  intro x hx p hp
  simp only [pullback, dif_pos hx]
  rw [graph_eq_of_GraphRel x hx p hp]

theorem continuous_height : Continuous height := by
  exact (continuous_const.sub (((EuclideanSpace.proj (0 : Fin 2)).continuous).pow 2) |>.sub
    (((EuclideanSpace.proj (1 : Fin 2)).continuous).pow 2)).sqrt

theorem continuous_graphVec : Continuous graphVec := by
  apply (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
  · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
  · exact continuous_height

theorem continuous_graph : Continuous graph := by
  exact (continuous_graphVec.comp continuous_subtype_val).subtype_mk _

theorem continuous_diskCoordinates : Continuous diskCoordinates := by
  apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val
  · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val

noncomputable def upperCoordinates (p : Splus) : B :=
  ⟨diskCoordinates p.val, diskCoordinates_mem_B p.val p.property⟩
noncomputable def upperGraph (z : B) : Splus := ⟨graph z, graph_mem_upper z⟩

theorem continuous_upperCoordinates : Continuous upperCoordinates :=
  (continuous_diskCoordinates.comp continuous_subtype_val).subtype_mk _
theorem continuous_upperGraph : Continuous upperGraph := continuous_graph.subtype_mk _
theorem measurable_graph : Measurable graph := continuous_graph.measurable
theorem measurable_diskCoordinates : Measurable diskCoordinates := continuous_diskCoordinates.measurable
theorem measurable_upperCoordinates : Measurable upperCoordinates := continuous_upperCoordinates.measurable
theorem measurable_upperGraph : Measurable upperGraph := continuous_upperGraph.measurable
end Input1UpperGraphGeometry1547
