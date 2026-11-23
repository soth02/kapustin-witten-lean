import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Notation
import PeriodicNull497
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

set_option autoImplicit false

open MeasureTheory Metric

namespace Input2ProfileNullShift497

theorem chart_null_shift
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (N : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (hN : MeasurableSet N)
    (h0 : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) N = 0)
    (t : ℝ) :
    ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))),
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - p.1 ^ 2) * Real.cos (p.2 + t),
            Real.sqrt (1 - p.1 ^ 2) * Real.sin (p.2 + t), p.1]) ∉
        (Subtype.val '' N : Set (EuclideanSpace ℝ (Fin 3))) := by
  let Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
        Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])
  have hQ : Continuous Q := by
    apply (PiLp.continuous_equiv_symm 2 _).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : ℝ × ℝ => Real.sqrt (1-p.1^2) * Real.cos p.2)
      fun_prop
    · change Continuous (fun p : ℝ × ℝ => Real.sqrt (1-p.1^2) * Real.sin p.2)
      fun_prop
    · change Continuous (fun p : ℝ × ℝ => p.1)
      exact continuous_fst
  have hS : MeasurableSet (Subtype.val '' N : Set (EuclideanSpace ℝ (Fin 3))) :=
    MeasurableSet.subtype_image isClosed_sphere.measurableSet hN
  have hz : ((volume : Measure (ℝ × ℝ)).restrict
      (Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) (2*Real.pi)))
      (Q ⁻¹' (Subtype.val '' N)) = 0 := by
    rw [← Measure.map_apply hQ.measurable hS]
    change (Measure.map Q _) _ = 0
    rw [hmap, Measure.map_apply measurable_subtype_coe hS]
    simpa only [Set.preimage_image_eq _ Subtype.val_injective] using h0
  have hb : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
      p ∈ Set.Ioo (0:ℝ) 1 ×ˢ Set.Ioo (0:ℝ) (2*Real.pi) →
      Q p ∉ Subtype.val '' N := by
    apply (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mp
    apply ae_iff.mpr
    simpa only [not_not] using hz
  have hp : ∀ (b x : ℝ) (n : ℤ),
      (Q (b,x+n*(2*Real.pi)) ∉ Subtype.val '' N) ↔
      (Q (b,x) ∉ Subtype.val '' N) := by
    intro b x n
    have hc := Real.cos_periodic.int_mul n x
    have hs := Real.sin_periodic.int_mul n x
    dsimp [Q]
    rw [hc, hs]
  have hall := periodic_null (fun p => Q p ∉ Subtype.val '' N)
    (2*Real.pi) (by positivity) hp hb t
  apply (ae_restrict_iff' (measurableSet_Ioo.prod MeasurableSet.univ)).mpr
  filter_upwards [hall] with p h hmem
  exact h hmem.1

end Input2ProfileNullShift497
