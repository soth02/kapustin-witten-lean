import CInteriorRegion
import CLpTools
import Mathlib.Analysis.InnerProductSpace.Projection

/-! # The finite-rank cell-average approximants of the interior restriction

The interior region is the closed box `[-R,R]²×[δ,R]`.  Subdividing each side
into `m` equal parts gives `m ^ 3` congruent half-open cells that are pairwise
disjoint and tile the half-open box exactly (`CBoxGrid`).

`stepSpace R δ m` is the span of the `m ^ 3 * 24` single-slot step functions
carried by those cells.  It is **finite-dimensional**, so the orthogonal
projection onto it, composed with the actual interior restriction, is a
**compact operator** — proved through `CFiniteRank.isCompactOperator_of_range_le`,
whose proof is the honest Heine–Borel argument, not an appeal to an abstract
"finite rank implies compact" axiom.

Nothing in this file estimates the approximation error; it only builds the
approximants and records that they are compact, together with the explicit
step function `stepOf` used as the competitor in the minimality inequality.
-/

noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
namespace KWCCellProjection

open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWCSliceJets KWCSliceCarrier
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCPhysicalSlice KWCBoxGrid
open KWCInteriorRegion
open MeasureTheory Set Filter
open scoped ENNReal Topology

/-! ## The grid on the interior region -/

/-- Side vector of the `m`-fold subdivision of the interior box. -/
def gridSide (R δ : ℝ) (m : ℕ) : SpatialPoint :=
  fun j => (regionHi R j - regionLo R δ j) / m

/-- One cell of the `m`-fold subdivision. -/
def gcell (R δ : ℝ) (m : ℕ) (c : Fin 3 → Fin m) : Set SpatialPoint :=
  cell (regionLo R δ) (gridSide R δ m) m c

theorem gridSide_pos {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) {m : ℕ} (hm : 0 < m) (j : Fin 3) :
    0 < gridSide R δ m j := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [gridSide]
  apply div_pos _ hm'
  by_cases h2 : j = 2
  · subst h2; simp only [regionHi_apply, regionLo_two]; linarith
  · rw [regionLo_of_ne h2, regionHi_apply]; linarith

theorem gridSide_le {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) {m : ℕ} (hm : 0 < m) (j : Fin 3) :
    gridSide R δ m j ≤ 2 * R / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hnum : regionHi R j - regionLo R δ j ≤ 2 * R := by
    by_cases h2 : j = 2
    · subst h2; simp only [regionHi_apply, regionLo_two]; linarith
    · rw [regionLo_of_ne h2, regionHi_apply]; linarith
  simp only [gridSide]
  exact div_le_div_of_nonneg_right hnum hm'.le

theorem gridHi_eq {R δ : ℝ} {m : ℕ} (hm : 0 < m) :
    gridHi (regionLo R δ) (gridSide R δ m) m = regionHi R := by
  funext j
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simp only [gridHi, gridSide]
  field_simp

/-- **The cells tile the half-open interior box.** -/
theorem iUnion_gcell {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) {m : ℕ} (hm : 0 < m) :
    (⋃ c : Fin 3 → Fin m, gcell R δ m c) = box (regionLo R δ) (regionHi R) := by
  rw [show (⋃ c : Fin 3 → Fin m, gcell R δ m c)
      = ⋃ c : Fin 3 → Fin m, cell (regionLo R δ) (gridSide R δ m) m c from rfl,
    iUnion_cell (fun j => gridSide_pos hδ hR hm j), gridHi_eq hm]

theorem gcell_disjoint {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) {m : ℕ} (hm : 0 < m)
    {c c' : Fin 3 → Fin m} (h : c ≠ c') : Disjoint (gcell R δ m c) (gcell R δ m c') :=
  cell_disjoint (fun j => (gridSide_pos hδ hR hm j).le) h

theorem measurableSet_gcell (R δ : ℝ) (m : ℕ) (c : Fin 3 → Fin m) :
    MeasurableSet (gcell R δ m c) := measurableSet_cell c

theorem gcell_subset_region {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) {m : ℕ} (hm : 0 < m)
    (c : Fin 3 → Fin m) : gcell R δ m c ⊆ interiorRegion R δ := by
  rw [interiorRegion_eq_closedBox R δ hδ]
  refine le_trans ?_ (box_subset_closedBox _ _)
  rw [← iUnion_gcell hδ hR hm]
  exact Set.subset_iUnion _ c

theorem volume_gcell_ne_top (R δ : ℝ) (m : ℕ) (c : Fin 3 → Fin m) :
    volume (gcell R δ m c) ≠ ⊤ := (volume_box_lt_top _ _).ne

theorem physicalMeasure_gcell_ne_top (R δ : ℝ) (m : ℕ) (c : Fin 3 → Fin m) :
    physicalMeasure R (gcell R δ m c) ≠ ⊤ :=
  ne_top_of_le_ne_top (volume_gcell_ne_top R δ m c) (physicalMeasure_le_volume R _)

theorem volume_gcell_pos {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) {m : ℕ} (hm : 0 < m)
    (c : Fin 3 → Fin m) : 0 < volume (gcell R δ m c) :=
  volume_cell_pos (fun j => gridSide_pos hδ hR hm j) c

/-! ## The finite-dimensional space of cell-wise constant fields -/

/-- The step function carried by one cell in one of the 24 physical slots. -/
def stepEl (R δ : ℝ) (m : ℕ) (c : Fin 3 → Fin m) (i : Slot) : PhysicalL2 R :=
  indicatorConstLp 2 (measurableSet_gcell R δ m c) (physicalMeasure_gcell_ne_top R δ m c)
    (EuclideanSpace.single i (1 : ℝ))

/-- **The finite-dimensional space of cell-wise constant physical fields.** -/
def stepSpace (R δ : ℝ) (m : ℕ) : Submodule ℝ (PhysicalL2 R) :=
  Submodule.span ℝ (Set.range fun p : (Fin 3 → Fin m) × Slot => stepEl R δ m p.1 p.2)

instance stepSpace_finiteDimensional (R δ : ℝ) (m : ℕ) :
    FiniteDimensional ℝ (stepSpace R δ m) :=
  Module.Finite.span_of_finite ℝ (Set.finite_range _)

/-- The cell-wise constant field with prescribed values. -/
def stepOf (R δ : ℝ) (m : ℕ) (α : (Fin 3 → Fin m) → PhysicalValue) : PhysicalL2 R :=
  ∑ p : (Fin 3 → Fin m) × Slot, (α p.1 p.2) • stepEl R δ m p.1 p.2

theorem stepOf_mem (R δ : ℝ) (m : ℕ) (α : (Fin 3 → Fin m) → PhysicalValue) :
    stepOf R δ m α ∈ stepSpace R δ m := by
  refine Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨p, rfl⟩

/-! ## The explicit pointwise value of `stepOf` -/

/-- The raw step function: a finite sum of cell indicators. -/
def stepFun (R δ : ℝ) (m : ℕ) (α : (Fin 3 → Fin m) → PhysicalValue) :
    SpatialPoint → PhysicalValue :=
  fun z => ∑ p : (Fin 3 → Fin m) × Slot,
    (α p.1 p.2) • (gcell R δ m p.1).indicator (fun _ => EuclideanSpace.single p.2 (1 : ℝ)) z

theorem single_expansion (w : PhysicalValue) :
    ∑ i : Slot, (w i) • EuclideanSpace.single i (1 : ℝ) = w := by
  have h := (EuclideanSpace.basisFun Slot ℝ).sum_repr w
  simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using h

/-- **On a cell the step function takes the prescribed value.** -/
theorem stepFun_on_cell {R δ : ℝ} (hδ : 0 < δ) (hR : δ < R) {m : ℕ} (hm : 0 < m)
    (α : (Fin 3 → Fin m) → PhysicalValue) {c : Fin 3 → Fin m} {z : SpatialPoint}
    (hz : z ∈ gcell R δ m c) : stepFun R δ m α z = α c := by
  classical
  rw [stepFun, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · simp only [Set.indicator_of_mem hz]
    exact single_expansion (α c)
  · intro c' _ hne
    apply Finset.sum_eq_zero
    intro i _
    have hnot : z ∉ gcell R δ m c' :=
      fun hc => (Set.disjoint_left.mp (gcell_disjoint hδ hR hm (Ne.symm hne)) hz) hc
    rw [Set.indicator_of_not_mem hnot, smul_zero]

/-- **Off every cell the step function vanishes.** -/
theorem stepFun_off_cells {R δ : ℝ} {m : ℕ} (α : (Fin 3 → Fin m) → PhysicalValue)
    {z : SpatialPoint} (hz : ∀ c : Fin 3 → Fin m, z ∉ gcell R δ m c) :
    stepFun R δ m α z = 0 := by
  rw [stepFun]
  apply Finset.sum_eq_zero
  intro p _
  rw [Set.indicator_of_not_mem (hz p.1), smul_zero]

theorem stepOf_represents (R δ : ℝ) (m : ℕ) (α : (Fin 3 → Fin m) → PhysicalValue) :
    (fun z => (stepOf R δ m α : SpatialPoint → PhysicalValue) z) =ᵐ[physicalMeasure R]
      stepFun R δ m α := by
  have h1 := KWCLpTools.coeFn_sum (μ := physicalMeasure R) (Finset.univ)
    (fun p : (Fin 3 → Fin m) × Slot => (α p.1 p.2) • stepEl R δ m p.1 p.2)
  have h2 : ∀ p : (Fin 3 → Fin m) × Slot,
      (fun z => (((α p.1 p.2) • stepEl R δ m p.1 p.2 : PhysicalL2 R) :
        SpatialPoint → PhysicalValue) z) =ᵐ[physicalMeasure R]
      fun z => (α p.1 p.2) •
        (gcell R δ m p.1).indicator (fun _ => EuclideanSpace.single p.2 (1 : ℝ)) z := by
    intro p
    filter_upwards [Lp.coeFn_smul (α p.1 p.2) (stepEl R δ m p.1 p.2),
      indicatorConstLp_coeFn (p := (2 : ℝ≥0∞)) (hs := measurableSet_gcell R δ m p.1)
        (hμs := physicalMeasure_gcell_ne_top R δ m p.1)
        (c := EuclideanSpace.single p.2 (1 : ℝ))] with z hz1 hz2
    have hstep : ((stepEl R δ m p.1 p.2 : PhysicalL2 R) : SpatialPoint → PhysicalValue) z
        = (gcell R δ m p.1).indicator (fun _ => EuclideanSpace.single p.2 (1 : ℝ)) z := hz2
    rw [hz1, Pi.smul_apply, hstep]
  have h3 := ae_all_iff.mpr h2
  filter_upwards [h1, h3] with z hz1 hz2
  rw [stepOf, hz1, stepFun]
  exact Finset.sum_congr rfl fun p _ => hz2 p

/-! ## The compact approximants -/

/-- **The finite-rank approximant**: orthogonal projection of the actual
interior restriction onto the cell-wise constant fields. -/
def cellProj (R δ : ℝ) (m : ℕ) : SliceCarrier →L[ℝ] PhysicalL2 R :=
  ((stepSpace R δ m).subtypeL.comp (stepSpace R δ m).orthogonalProjection).comp
    (restrictAbove R δ)

theorem cellProj_apply (R δ : ℝ) (m : ℕ) (X : SliceCarrier) :
    cellProj R δ m X =
      (((stepSpace R δ m).orthogonalProjection (restrictAbove R δ X) : stepSpace R δ m) :
        PhysicalL2 R) := rfl

/-- **The approximants are compact operators.** -/
theorem cellProj_isCompactOperator (R δ : ℝ) (m : ℕ) :
    IsCompactOperator (cellProj R δ m) :=
  KWCFiniteRank.isCompactOperator_of_range_le (cellProj R δ m) (stepSpace R δ m)
    fun X => SetLike.coe_mem _

/-- **Minimality of the projection**: the approximation error is at most the
error of any cell-wise constant competitor. -/
theorem cellProj_error_le (R δ : ℝ) (m : ℕ) (X : SliceCarrier) {u : PhysicalL2 R}
    (hu : u ∈ stepSpace R δ m) :
    ‖restrictAbove R δ X - cellProj R δ m X‖ ≤ ‖restrictAbove R δ X - u‖ := by
  rw [cellProj_apply, Submodule.orthogonalProjection_minimal]
  refine ciInf_le ⟨0, ?_⟩ (⟨u, hu⟩ : stepSpace R δ m)
  rintro y ⟨x, rfl⟩
  exact norm_nonneg _

end KWCCellProjection

#print axioms KWCCellProjection.iUnion_gcell
#print axioms KWCCellProjection.stepFun_on_cell
#print axioms KWCCellProjection.stepOf_represents
#print axioms KWCCellProjection.cellProj_isCompactOperator
#print axioms KWCCellProjection.cellProj_error_le
