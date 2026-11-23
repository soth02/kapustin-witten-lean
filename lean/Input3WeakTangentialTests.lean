import Input3InfinitePacked
import Input3TangentialDerivative

open MeasureTheory Set
open Input3InfiniteGreen Input3SeparatedKernel Input3TangentialDerivative GmOffDiagSym159 GmOffDiagOverlap159
noncomputable section
namespace Input3FullWeak

noncomputable def factor (n : Lattice) (j : Fin 3) : ℂ := -Complex.I * (xi n j : ℂ)

theorem factor_bound (n : Lattice) (j : Fin 3) :
    ‖factor n j‖ ≤ (Real.pi / 3) * weight n := by
  simp only [factor, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    xi, abs_mul, abs_of_pos (show 0 < Real.pi/3 by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h := Finset.single_le_sum (f := fun j : Fin 3 => |(n j : ℝ)|)
    (fun k _ => abs_nonneg (n k : ℝ)) (Finset.mem_univ j)
  unfold weight
  linarith

theorem character_deriv (n : Lattice) (r : Tangent) (j : Fin 3) (t : ℝ) :
    HasDerivAt (fun u : ℝ => character n (line r j u)) (factor n j * character n (line r j t)) t := by
  have dot (u : ℝ) : (∑ a : Fin 3, (n a : ℝ) * (line r j u : Tangent) a) =
      (∑ a : Fin 3, (n a : ℝ) * r a) + (n j : ℝ) * u := by
    simp [line, Pi.add_apply, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite]
  have h := (((hasDerivAt_id t).const_mul (n j : ℝ)).const_add
    (∑ a : Fin 3, (n a : ℝ) * r a)).const_mul (Real.pi / 3)
  have hp : HasDerivAt (fun u : ℝ => ephase (line r j u) n)
      (ephase (line r j t) n * ((xi n j : ℂ) * Complex.I)) t := by
    simp only [ephase, dot]
    simpa [xi, mul_assoc] using (h.ofReal_comp.mul_const Complex.I).cexp
  have hh := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp
  convert hh using 1
  · ext u
    simp [character, phase_eq, Function.comp_def]
  · simp [factor, character, phase_eq]
    ring

theorem split_frequency {a b : ℝ} {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A)
    {y : ℝ} (hy : y ∈ Icc a b) (j : Fin 3) (n : Lattice) :
    ‖factor n j * φ n y‖ ≤ (Real.pi/3) * (weight n * A n) := by
  rw [norm_mul, ← mul_assoc]
  apply mul_le_mul (factor_bound n j) _ (norm_nonneg _) (by
    exact mul_nonneg (by positivity) (zero_le_one.trans (one_le_weight n)))
  exact (le_add_of_nonneg_right (norm_nonneg _)).trans (T.bound n y hy)

theorem test_horizontal_deriv {a b : ℝ} {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A)
    {y : ℝ} (hy : y ∈ Icc a b) (r : Tangent) (j : Fin 3) :
    HasDerivAt (fun t => horizontal (fun n => φ n y) (line r j t))
      (horizontal (fun n => factor n j * φ n y) r) 0 := by
  let d := fun n t => (factor n j * φ n y) * character n (line r j t)
  have h := hasDerivAt_tsum (g := fun n t => φ n y * character n (line r j t)) (g' := d)
    (y₀ := 0) (T.summable.mul_left (Real.pi/3))
    (fun n t => by simpa only [d, mul_left_comm, mul_comm, mul_assoc] using
      (character_deriv n r j t).const_mul (φ n y))
    (fun n t => by simpa [d, norm_mul, character_norm] using split_frequency T hy j n)
    ((horizontal_hasSum (T.profile_summable hy).1 (line r j 0)).summable) 0
  simpa only [horizontal, d, line, Pi.single_zero, add_zero] using h

def tangentRead (φ : Lattice → ℝ → ℂ) (j : Fin 3) (s : ℝ) (k l : Fin 24) (y : ℝ) : ℂ :=
  ∫ r in CubeOrthogonality1160.Q 3, deriv (fun t : ℝ => horizontal (fun n => φ n y) (line r j t)) 0 *
    Input3PhysicalKernel.readout 0 y s k l r

theorem tangent_slice {a b : ℝ} {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A)
    {y s : ℝ} (hy : y ∈ Icc a b) (hy0 : 0 < y) (hy4 : y < 4) (hs : 0 < s) (hs4 : s < 4)
    (hne : y ≠ s) (j : Fin 3) (k l : Fin 24) :
    IntegrableOn (fun r => deriv (fun t : ℝ => horizontal (fun n => φ n y) (line r j t)) 0 *
      Input3PhysicalKernel.readout 0 y s k l r) (CubeOrthogonality1160.Q 3) ∧
    tangentRead φ j s k l y = -(((y⁻¹ : ℝ) : ℂ) * read j.succ.castSucc (fun n => φ n y) y s k l) := by
  have hsD := Summable.of_nonneg_of_le (fun n => norm_nonneg (factor n j * φ n y))
    (split_frequency T hy j) (T.summable.mul_left (Real.pi/3))
  have dv (r : Tangent) := (test_horizontal_deriv T hy r j).deriv
  have ht := inner 0 _ hsD hy0 hy4 hs hs4 hne k l
  unfold tangentRead
  simp_rw [dv]
  refine ⟨ht.1, ht.2.unique ?_⟩
  have hr := (inner j.succ.castSucc _ (T.profile_summable hy).1 hy0 hy4 hs hs4 hne k l).2
  apply (hr.mul_left (((y⁻¹ : ℝ) : ℂ))).neg.congr_fun
  intro n
  rw [coefficient_derivative_row j]
  simp only [factor, Complex.ofReal_inv, Complex.ofReal_mul]
  field_simp [Complex.ofReal_ne_zero.mpr hy0.ne']
  ring

end Input3FullWeak
