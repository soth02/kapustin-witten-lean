import Input2CompactPotentialL2Difference066
set_option autoImplicit false
open MeasureTheory
namespace Input2CompactPotentialL2DifferenceApp066
open KWSeamm280 KWSzaHtail258

/-- Full-telescope importing application, consumer shape (INT-GRAPH-APPROX): on one fixed
compact interior `L`, with `B` chosen before the fields, the compactly truncated potential
difference plus any further `L²` error `h` is bounded by `B‖g-g'‖₂ + ‖h‖₂`. -/
theorem consumer_error_bound (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (L : Set X3) (hL : IsCompact L)
    (hLpos : L ⊆ {x : X3 | 0 < x 2}) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g g' h : X3 → CValue),
        MemLp g 2 (volume : Measure X3) →
        MemLp g' 2 (volume : Measure X3) →
        MemLp h 2 (volume : Measure X3) →
        MemLp (fun x => L.indicator
            (fun y => KWPairConsumer330.potential d y (g y) -
              KWPairConsumer330.potential d y (g' y)) x + h x) 2 (volume : Measure X3) ∧
        eLpNorm (fun x => L.indicator
            (fun y => KWPairConsumer330.potential d y (g y) -
              KWPairConsumer330.potential d y (g' y)) x + h x) 2 (volume : Measure X3) ≤
          ENNReal.ofReal B * eLpNorm (fun x => g x - g' x) 2 (volume : Measure X3) +
            eLpNorm h 2 (volume : Measure X3) := by
  obtain ⟨B, hB0, hB⟩ :=
    Input2CompactPotentialL2Difference066.compact_potential_l2_difference d hs L hL hLpos
  refine ⟨B, hB0, fun g g' h hg hg' hh => ?_⟩
  obtain ⟨hm, hle⟩ := hB g g' hg hg'
  refine ⟨hm.add hh, ?_⟩
  calc _ ≤ _ := eLpNorm_add_le hm.aestronglyMeasurable hh.aestronglyMeasurable (by norm_num)
    _ ≤ _ := add_le_add_right hle _

/-- Consistency: equal fields give zero truncated error in `L²`. -/
theorem equal_fields_zero (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (L : Set X3) (hL : IsCompact L)
    (hLpos : L ⊆ {x : X3 | 0 < x 2})
    (g : X3 → CValue) (hg : MemLp g 2 (volume : Measure X3)) :
    eLpNorm (L.indicator (fun x => KWPairConsumer330.potential d x (g x) -
      KWPairConsumer330.potential d x (g x))) 2 (volume : Measure X3) = 0 := by
  obtain ⟨B, -, hB⟩ :=
    Input2CompactPotentialL2Difference066.compact_potential_l2_difference d hs L hL hLpos
  have h := (hB g g hg hg).2
  refine le_antisymm (h.trans ?_) (zero_le _)
  simp

/-- Consistency: the empty compact set applies (hypotheses satisfiable) and truncation is zero. -/
theorem empty_set_instance (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d) (g g' : X3 → CValue)
    (hg : MemLp g 2 (volume : Measure X3)) (hg' : MemLp g' 2 (volume : Measure X3)) :
    MemLp ((∅ : Set X3).indicator (fun x => KWPairConsumer330.potential d x (g x) -
      KWPairConsumer330.potential d x (g' x))) 2 (volume : Measure X3) := by
  obtain ⟨B, -, hB⟩ :=
    Input2CompactPotentialL2Difference066.compact_potential_l2_difference d hs ∅
      isCompact_empty (Set.empty_subset _)
  exact (hB g g' hg hg').1

/-- An interior box strictly above height zero. -/
def box : Set X3 := Set.Icc (fun i => if i = 2 then 1 else 0) (fun i => if i = 2 then 2 else 1)

theorem box_compact : IsCompact box := isCompact_Icc

theorem box_pos : box ⊆ {x : X3 | 0 < x 2} := by
  intro x hx
  have h := hx.1 2
  simp only [if_true] at h
  show 0 < x 2
  linarith

/-- A fixed nonzero fibre vector. -/
noncomputable def z0 : CValue := EuclideanSpace.single ((0 : Fin 8), (0 : Fin 3)) 1

theorem z0_ne : z0 ≠ 0 := by
  intro h
  have := congrArg (fun v : CValue => v ((0 : Fin 8), (0 : Fin 3))) h
  simp [z0] at this

theorem box_input_memLp : MemLp (box.indicator (fun _ => z0)) 2 (volume : Measure X3) :=
  memLp_indicator_const 2 box_compact.measurableSet z0
    (Or.inr box_compact.measure_lt_top.ne)

/-- Nonzero bounded interior instance: the target applies to the box input against zero. -/
theorem box_instance (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d) :
    ∃ B : ℝ, 0 ≤ B ∧
      eLpNorm (box.indicator (fun x => KWPairConsumer330.potential d x
          (box.indicator (fun _ => z0) x) - KWPairConsumer330.potential d x (0 : CValue)))
          2 (volume : Measure X3) ≤
        ENNReal.ofReal B * eLpNorm (fun x => box.indicator (fun _ => z0) x - (0 : CValue))
          2 (volume : Measure X3) := by
  obtain ⟨B, hB0, hB⟩ :=
    Input2CompactPotentialL2Difference066.compact_potential_l2_difference d hs box
      box_compact box_pos
  exact ⟨B, hB0, (hB _ (fun _ => (0 : CValue)) box_input_memLp MemLp.zero').2⟩

end Input2CompactPotentialL2DifferenceApp066
