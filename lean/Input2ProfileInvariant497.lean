import CircleAction
import CirclePairing1416
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false

open MeasureTheory

namespace Input2ProfileInvariant497

theorem profile_measurable_periodic
    (D : KWCircle.Datum (F := EuclideanSpace ℂ (Fin 8 × Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
          0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hWc : Continuous D.W) (k : ℤ)
    (Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hXt : StronglyMeasurable Xt)
    (H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hH : ∀ p : ℝ × ℝ, H p = CirclePairing1416.phase k p.2 • D.W (-p.2)
      (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))) :
    StronglyMeasurable H ∧ ∀ b θ : ℝ, H (b, θ + 2 * Real.pi) = H (b, θ) := by
  have hfun := funext hH
  rw [hfun]
  have hq : Continuous (fun p : ℝ × ℝ =>
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2,
          Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]) := by
    apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2)
      fun_prop
    · change Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2)
      fun_prop
    · change Continuous (fun p : ℝ × ℝ => p.1)
      exact continuous_fst
  have hx := hXt.comp_measurable hq.measurable
  have hw : Continuous (fun p : ℝ × ℝ => D.W (-p.2)) :=
    hWc.comp (continuous_neg.comp continuous_snd)
  have hev : Continuous (fun p : (EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ]
      EuclideanSpace ℂ (Fin 8 × Fin 3)) × EuclideanSpace ℂ (Fin 8 × Fin 3) => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  constructor
  · exact ((CirclePairing1416.phase_continuous k).comp continuous_snd).stronglyMeasurable.smul
      (hev.comp_stronglyMeasurable (hw.stronglyMeasurable.prodMk hx))
  · intro b θ
    dsimp only
    rw [CirclePairing1416.phase_periodic k θ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    have ht : -(θ + 2 * Real.pi) + 2 * Real.pi = -θ := by ring
    have hp := D.W_period (-(θ + 2 * Real.pi))
    rw [ht] at hp
    rw [← hp]

end Input2ProfileInvariant497
