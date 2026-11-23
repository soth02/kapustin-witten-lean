import CircleAction
import CirclePairing1416
import Input2ProfileNullShift497
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Notation

set_option autoImplicit false

open MeasureTheory Metric

namespace Input2ProfileInvariantB497

theorem profile_shift_invariant
    (D : KWCircle.Datum (F := EuclideanSpace ℂ (Fin 8 × Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hρ : ∀ (s : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ((D.rho s n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 0 + Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 1,
            -(Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 0) + Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 1,
            (n : EuclideanSpace ℝ (Fin 3)) 2])
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (k : ℤ)
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hx : ∀ t : ℝ, D.U t x = CirclePairing1416.phase k t • x)
    (Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hXt : StronglyMeasurable Xt)
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hH : ∀ p : ℝ × ℝ, H p = CirclePairing1416.phase k p.2 • D.W (-p.2)
      (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))) :
    ∀ t : ℝ, ∀ᵐ p ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ))),
      H (p.1, p.2 + t) = H p := by
  intro t
  -- (1) the type relation at the fixed time `t`, on the class `x`
  have h1 : ∀ᵐ n ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}),
      D.W t (x (D.rho t n)) = CirclePairing1416.phase k t • x n := by
    have hr := D.representative t x
    rw [hx t] at hr
    filter_upwards [hr, Lp.coeFn_smul (CirclePairing1416.phase k t) x] with n hrn hsn
    rw [← hrn, hsn]
    rfl
  -- (2) the same relation for the ambient representative `Xt`
  have h2 : ∀ᵐ n ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}),
      D.W t (Xt (D.rho t n : EuclideanSpace ℝ (Fin 3))) =
        CirclePairing1416.phase k t • Xt (n : EuclideanSpace ℝ (Fin 3)) := by
    have hpull := (D.mp t).quasiMeasurePreserving.ae_eq_comp hXtx
    filter_upwards [h1, hXtx, hpull] with n h1n h2n h3n
    have e2 : Xt (n : EuclideanSpace ℝ (Fin 3)) = x n := h2n
    have e3 : Xt (D.rho t n : EuclideanSpace ℝ (Fin 3)) = x (D.rho t n) := h3n
    rw [e3, e2]
    exact h1n
  -- a measurable null superset of the exceptional set
  set N : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    toMeasurable ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})
      {n | ¬ (D.W t (Xt (D.rho t n : EuclideanSpace ℝ (Fin 3))) =
        CirclePairing1416.phase k t • Xt (n : EuclideanSpace ℝ (Fin 3)))} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 h2
  -- (4) fixed-shift null transport through the chart
  have hnull := Input2ProfileNullShift497.chart_null_shift hmap N hNm hN0 t
  have hmeas : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  filter_upwards [hnull, ae_restrict_mem hmeas] with p hp hmem
  have hb0 : 0 ≤ 1 - p.1 ^ 2 := by
    have h0 : 0 < p.1 := hmem.1.1
    have h1' : p.1 < 1 := hmem.1.2
    nlinarith
  -- (3) the shifted chart point lies on the sphere
  have hsph : (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos (p.2 + t), Real.sqrt (1 - p.1 ^ 2) * Real.sin (p.2 + t), p.1] ∈
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.sq_sqrt hb0]
    linear_combination (1 - p.1 ^ 2) * Real.cos_sq_add_sin_sq (p.2 + t)
  have hnot : (⟨_, hsph⟩ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∉ N := fun h => hp ⟨_, h, rfl⟩
  have hrel : D.W t (Xt (D.rho t ⟨_, hsph⟩ : EuclideanSpace ℝ (Fin 3))) =
      CirclePairing1416.phase k t • Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos (p.2 + t), Real.sqrt (1 - p.1 ^ 2) * Real.sin (p.2 + t),
          p.1]) := by
    by_contra hc
    exact hnot (subset_toMeasurable _ _ hc)
  -- the rotation by `t` carries the shifted chart point back to the unshifted one
  have hrot : (D.rho t ⟨_, hsph⟩ : EuclideanSpace ℝ (Fin 3)) = (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1] := by
    rw [hρ]
    congr 1
    funext i
    fin_cases i
    · simp only [WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Fin.zero_eta, Matrix.cons_val_one,
        Matrix.head_cons, Real.cos_add, Real.sin_add]
      linear_combination (Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2) * Real.cos_sq_add_sin_sq t
    · simp only [WithLp.equiv_symm_pi_apply, Matrix.cons_val_zero, Fin.mk_one, Matrix.cons_val_one,
        Matrix.head_cons, Real.cos_add, Real.sin_add]
      linear_combination (Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2) * Real.cos_sq_add_sin_sq t
    · simp only [WithLp.equiv_symm_pi_apply, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      rfl
  rw [hrot] at hrel
  -- (5) the profile identity
  have hW : D.W (-p.2) = (D.W (-(p.2 + t))).comp (D.W t) := by
    rw [← D.W_add]
    congr 1
    ring
  rw [hH (p.1, p.2 + t), hH p]
  dsimp only
  rw [hW, ContinuousLinearMap.comp_apply, hrel, map_smul, smul_smul,
    ← CirclePairing1416.phase_add]

end Input2ProfileInvariantB497
