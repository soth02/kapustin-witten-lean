import KerRealE1SymbolBridge924
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

set_option autoImplicit false
noncomputable section
namespace KerRealPuncturedKernel933
open KerRealE1SymbolBridge924
open scoped ContDiff Matrix

noncomputable def radiusSq (t : Z) : ℝ := ∑ j : Fin 3, (t j)^2
noncomputable def radius (t : Z) : ℝ := Real.sqrt (radiusSq t)
noncomputable def c0 : ℝ := (4 * Real.pi)⁻¹
noncomputable def newtonian (t : Z) : ℝ := (4 * Real.pi * radius t)⁻¹
noncomputable def kappa (t : Z) (j : Fin 3) : ℝ :=
  t j / (4 * Real.pi * (radius t)^3)
noncomputable def transposeA (j : Fin 3) : E →L[ℝ] E :=
  (Matrix.toEuclideanLin ((KerRealE1Clifford922.A j).transpose)).toContinuousLinearMap
noncomputable def kernel (t : Z) : E →L[ℝ] E :=
  ∑ j : Fin 3, kappa t j • transposeA j
noncomputable def truncatedMajorant (t : Z) : ℝ :=
  if 0 < radius t ∧ radius t < 2 then c0 / (radius t)^2 else 0

theorem radiusSq_nonneg (t : Z) : 0 ≤ radiusSq t :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem radiusSq_pos (t : Z) (ht : t ≠ 0) : 0 < radiusSq t := by
  have hn := radiusSq_nonneg t
  by_contra h
  have hz : radiusSq t = 0 := le_antisymm (le_of_not_gt h) hn
  apply ht
  ext i
  have hs : (t 0)^2 + (t 1)^2 + (t 2)^2 = 0 := by
    simpa only [radiusSq, Fin.sum_univ_three] using hz
  have h0 : t 0 = 0 := by nlinarith [sq_nonneg (t 1), sq_nonneg (t 2)]
  have h1 : t 1 = 0 := by nlinarith [sq_nonneg (t 0), sq_nonneg (t 2)]
  have h2 : t 2 = 0 := by nlinarith [sq_nonneg (t 0), sq_nonneg (t 1)]
  fin_cases i <;> assumption

theorem radius_pos (t : Z) (ht : t ≠ 0) : 0 < radius t :=
  Real.sqrt_pos.2 (radiusSq_pos t ht)

theorem radius_sq (t : Z) : (radius t)^2 = radiusSq t :=
  Real.sq_sqrt (radiusSq_nonneg t)

theorem c0_pos : 0 < c0 := by
  exact inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos)

theorem radiusSq_contDiff : ContDiff ℝ (∞ : WithTop ℕ∞) radiusSq := by
  exact ContDiff.sum (fun j _ => (contDiff_apply ℝ ℝ j).pow 2)

theorem newtonian_contDiffOn :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) newtonian {t : Z | t ≠ 0} := by
  intro t ht
  have hr : ContDiffAt ℝ (∞ : WithTop ℕ∞) radius t :=
    radiusSq_contDiff.contDiffAt.sqrt (ne_of_gt (radiusSq_pos t ht))
  exact ((contDiffAt_const.mul hr).inv
    (mul_ne_zero (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos))
      (ne_of_gt (radius_pos t ht)))).contDiffWithinAt

theorem radiusSq_update_deriv (t : Z) (j : Fin 3) :
    HasDerivAt (fun s => radiusSq (Function.update t j s)) (2 * t j) (t j) := by
  have h : ∀ i : Fin 3, HasDerivAt (fun s => (Function.update t j s i)^2)
      (if i = j then 2 * t j else 0) (t j) := by
    intro i
    by_cases hij : i = j
    · subst i
      simpa using (hasDerivAt_id (t j)).pow 2
    · simpa [Function.update_of_ne hij, hij] using
        (hasDerivAt_const (t j) ((t i)^2))
  simpa [radiusSq] using HasDerivAt.sum (u := Finset.univ) (fun i _ => h i)

theorem coordDeriv_newtonian (t : Z) (ht : t ≠ 0) (j : Fin 3) :
    coordDeriv newtonian t j = -kappa t j := by
  have hs := radiusSq_update_deriv t j
  have hr := hs.sqrt (by simpa using ne_of_gt (radiusSq_pos t ht))
  have hd := (hr.const_mul (4 * Real.pi)).inv
    (by simpa [radius] using
      mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
        (ne_of_gt Real.pi_pos)) (ne_of_gt (radius_pos t ht)))
  have h := hd.deriv
  simp only [Function.update_eq_self] at h
  change coordDeriv newtonian t j = _ at h
  rw [h]
  unfold kappa
  change -(4 * Real.pi * (2 * t j / (2 * radius t))) /
      (4 * Real.pi * radius t)^2 = -(t j / (4 * Real.pi * radius t ^ 3))
  field_simp [ne_of_gt (radius_pos t ht), ne_of_gt Real.pi_pos]
  ring

theorem kernel_derivative (t : Z) (ht : t ≠ 0) :
    kernel t = - ∑ j : Fin 3, coordDeriv newtonian t j • transposeA j := by
  simp only [kernel, coordDeriv_newtonian t ht]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [neg_neg] using (neg_smul (-kappa t j) (transposeA j))

theorem kernel_eq_transposeSymbol (t : Z) (v : E) :
    kernel t v = transposeSymbol (kappa t) v := by
  simp only [kernel, transposeA, transposeSymbol, symbolMatrix,
    Matrix.transpose_sum, Matrix.transpose_smul, map_sum, map_smul,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rfl

theorem kappa_sq_sum (t : Z) (ht : t ≠ 0) :
    (∑ j : Fin 3, (kappa t j)^2) = (c0 / (radius t)^2)^2 := by
  have hr := radius_sq t
  simp only [radiusSq, Fin.sum_univ_three] at hr
  simp only [kappa, c0, Fin.sum_univ_three]
  field_simp [ne_of_gt (radius_pos t ht), ne_of_gt Real.pi_pos]
  nlinarith [hr]

theorem kernel_action_norm (t : Z) (ht : t ≠ 0) (v : E) :
    ‖kernel t v‖ = (c0 / (radius t)^2) * ‖v‖ := by
  have h := transpose_symbol_norm_sq (kappa t) v
  rw [← kernel_eq_transposeSymbol, kappa_sq_sum t ht] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg
    (div_nonneg (le_of_lt c0_pos) (sq_nonneg _)) (norm_nonneg _))).mp
  simpa only [mul_pow] using h

theorem kernel_opNorm (t : Z) (ht : t ≠ 0) :
    ‖kernel t‖ = c0 / (radius t)^2 := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _
      (div_nonneg (le_of_lt c0_pos) (sq_nonneg _))
    intro v
    exact le_of_eq (kernel_action_norm t ht v)
  · have h := (kernel t).le_opNorm e0
    simpa only [kernel_action_norm t ht, e0_norm, mul_one] using h

theorem radius_zero : radius 0 = 0 := by simp [radius, radiusSq]
theorem kernel_zero : kernel 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hk : kappa 0 j = (0 : ℝ) := by simp [kappa]
  rw [hk]
  exact zero_smul ℝ (transposeA j)
theorem truncatedMajorant_zero : truncatedMajorant 0 = 0 := by
  simp [truncatedMajorant, radius_zero]

theorem kernel_domination (t : Z) (ht : radius t < 2) (v : E) :
    ‖kernel t v‖ ≤ truncatedMajorant t * ‖v‖ := by
  by_cases hz : t = 0
  · subst t
    simp [kernel_zero, truncatedMajorant_zero]
  · rw [truncatedMajorant, if_pos ⟨radius_pos t hz, ht⟩, kernel_action_norm t hz]

end KerRealPuncturedKernel933
