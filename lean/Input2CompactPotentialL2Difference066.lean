import Input2CompactPotentialBounds070
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
set_option autoImplicit false
open MeasureTheory
namespace Input2CompactPotentialL2Difference066
open KWSeamm280 KWSzaHtail258

/-- Additivity of the actual complexified potential in the fibre, derived from the
accepted conjugate-first symmetry `potential_clause` (nondegeneracy of the inner product). -/
theorem potential_add (d : KWTargetApproximation.Data) (x : X3) (z z' : CValue) :
    KWPairConsumer330.potential d x (z + z') =
      KWPairConsumer330.potential d x z + KWPairConsumer330.potential d x z' := by
  apply ext_inner_right ℂ
  intro w
  rw [KWPairConsumer330.potential_clause, inner_add_left, inner_add_left,
    KWPairConsumer330.potential_clause, KWPairConsumer330.potential_clause]

/-- Fibrewise difference: `V x z - V x z' = V x (z - z')`. -/
theorem potential_sub (d : KWTargetApproximation.Data) (x : X3) (z z' : CValue) :
    KWPairConsumer330.potential d x z - KWPairConsumer330.potential d x z' =
      KWPairConsumer330.potential d x (z - z') := by
  rw [sub_eq_iff_eq_add, ← potential_add, sub_add_cancel]

/-- The potential, cut off to `L × CValue` and extended by zero, is Borel measurable on
`X3 × CValue`, for any Borel structure on the fibre (Mathlib supplies none for complex
`EuclideanSpace`); only continuity on `L × CValue` (inside positive height) is used. -/
theorem cutoff_potential_measurable [MeasurableSpace CValue] [BorelSpace CValue]
    (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (L : Set X3) (hL : IsCompact L)
    (hLpos : L ⊆ {x : X3 | 0 < x 2})
    [∀ j : X3 × CValue, Decidable (j ∈ L ×ˢ (Set.univ : Set CValue))] :
    Measurable ((L ×ˢ (Set.univ : Set CValue)).piecewise
      (fun p : X3 × CValue => KWPairConsumer330.potential d p.1 p.2)
      (fun _ => (0 : CValue))) := by
  refine ContinuousOn.measurable_piecewise ?_ continuousOn_const
    (hL.measurableSet.prod MeasurableSet.univ)
  exact (Input2PotentialJointContinuity070.potential_continuousOn d hs).mono
    (fun p hp => hLpos hp.1)

theorem compact_potential_l2_difference (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (L : Set X3) (hL : IsCompact L)
    (hLpos : L ⊆ {x : X3 | 0 < x 2}) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (g g' : X3 → CValue),
        MemLp g 2 (volume : Measure X3) →
        MemLp g' 2 (volume : Measure X3) →
        let e : X3 → CValue := L.indicator
          (fun x => KWPairConsumer330.potential d x (g x) -
            KWPairConsumer330.potential d x (g' x))
        MemLp e 2 (volume : Measure X3) ∧
          eLpNorm e 2 (volume : Measure X3) ≤
            ENNReal.ofReal B *
              eLpNorm (fun x => g x - g' x) 2 (volume : Measure X3) := by
  classical
  letI : MeasurableSpace CValue := borel CValue
  haveI : BorelSpace CValue := ⟨rfl⟩
  obtain ⟨B, hB0, hB⟩ :=
    Input2CompactPotentialBounds070.compact_potential_bound d hs L hL hLpos
  refine ⟨B, hB0, ?_⟩
  intro g g' hg hg'
  intro e
  have hh : MemLp (fun x => g x - g' x) 2 (volume : Measure X3) := hg.sub hg'
  let Φ : X3 × CValue → CValue := (L ×ˢ (Set.univ : Set CValue)).piecewise
    (fun p : X3 × CValue => KWPairConsumer330.potential d p.1 p.2)
    (fun _ => (0 : CValue))
  have hΦ : Measurable Φ := cutoff_potential_measurable d hs L hL hLpos
  have he : e = fun x => Φ (x, g x - g' x) := by
    funext x
    by_cases hx : x ∈ L
    · have hm : (x, g x - g' x) ∈ L ×ˢ (Set.univ : Set CValue) := ⟨hx, Set.mem_univ _⟩
      simp only [e, Φ, Set.indicator_of_mem hx, Set.piecewise_eq_of_mem _ _ _ hm,
        potential_sub]
    · have hm : (x, g x - g' x) ∉ L ×ˢ (Set.univ : Set CValue) := fun h => hx h.1
      simp only [e, Φ, Set.indicator_of_not_mem hx, Set.piecewise_eq_of_not_mem _ _ _ hm]
  have hmeas : AEStronglyMeasurable e (volume : Measure X3) := by
    rw [he]
    exact (hΦ.comp_aemeasurable
      (aemeasurable_id.prodMk hh.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hle : ∀ᵐ x ∂(volume : Measure X3), ‖e x‖ ≤ B * ‖g x - g' x‖ := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hx : x ∈ L
    · simp only [e, Set.indicator_of_mem hx, potential_sub]
      exact hB x hx (g x - g' x)
    · simp only [e, Set.indicator_of_not_mem hx, norm_zero]
      exact mul_nonneg hB0 (norm_nonneg _)
  exact ⟨hh.of_le_mul hmeas hle, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hle 2⟩

end Input2CompactPotentialL2Difference066
