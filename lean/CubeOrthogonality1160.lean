import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite Fourier orthogonality on the unnormalized cube (job gm-cubeorthog-1160-15c89a)

Target ORDINARY-GM-FINITE-CUBE-ORTHOGONALITY-1160-Lean: on `Q_a = (-a,a)^3` with ordinary product
Lebesgue measure, for finite `F` and `v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 24)`,
`∫_{Q_a} ‖∑_{n∈F} phase_a(n,x) • v n‖² = (2a)³ ∑_{n∈F} ‖v n‖²`, with genuine integrability.
-/

set_option autoImplicit false

open MeasureTheory Set Finset

noncomputable section

namespace CubeOrthogonality1160

/-- `phase_a(n,x) = exp(I * ∑_j ((π n_j / a : ℝ) : ℂ) * (x_j : ℂ))`. -/
noncomputable def phase (a : ℝ) (n : Fin 3 → ℤ) (x : Fin 3 → ℝ) : ℂ :=
  Complex.exp (Complex.I * (∑ j : Fin 3, (((Real.pi * (n j : ℝ) / a : ℝ) : ℂ) * (x j : ℂ))))

/-- `Q_a = {x | ∀ j, -a < x j ∧ x j < a}`. -/
def Q (a : ℝ) : Set (Fin 3 → ℝ) := {x | ∀ j, -a < x j ∧ x j < a}

theorem Q_eq (a : ℝ) : Q a = Set.univ.pi (fun _ : Fin 3 => Set.Ioo (-a) a) := by
  ext x; simp [Q, Set.mem_pi]

theorem measurableSet_Q (a : ℝ) : MeasurableSet (Q a) := by
  rw [Q_eq]; exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

theorem Q_subset (a : ℝ) : Q a ⊆ Set.univ.pi (fun _ : Fin 3 => Set.Icc (-a) a) := by
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
  intro j
  exact ⟨(hx j).1.le, (hx j).2.le⟩

theorem continuous_phase (a : ℝ) (n : Fin 3 → ℤ) : Continuous (phase a n) := by
  unfold phase; fun_prop

/-- Any continuous function is genuinely integrable on `Q_a` (it sits in a compact box). -/
theorem integrableOn_Q_of_continuous {E : Type*} [NormedAddCommGroup E] (a : ℝ)
    {f : (Fin 3 → ℝ) → E} (hf : Continuous f) : IntegrableOn f (Q a) volume :=
  (hf.continuousOn.integrableOn_compact
    (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))).mono_set (Q_subset a)

/-- One-dimensional integral at an arbitrary integer difference `k`. -/
theorem integral_Ioo_exp (a : ℝ) (ha : 0 < a) (k : ℤ) :
    ∫ t in Set.Ioo (-a) a, Complex.exp (((Real.pi * (k : ℝ) / a * t : ℝ) : ℂ) * Complex.I)
      = if k = 0 then ((2 * a : ℝ) : ℂ) else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_div, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul, mul_one]
    push_cast; ring
  · set C : ℂ := ((Real.pi * (k : ℝ) / a : ℝ) : ℂ) * Complex.I with hC
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    have hC0 : C ≠ 0 := by
      rw [hC]
      refine mul_ne_zero ?_ Complex.I_ne_zero
      exact_mod_cast div_ne_zero (mul_ne_zero Real.pi_ne_zero hk') ha.ne'
    have hfun : (fun t : ℝ => Complex.exp (((Real.pi * (k : ℝ) / a * t : ℝ) : ℂ) * Complex.I))
        = fun t : ℝ => Complex.exp (C * t) := by
      funext t; rw [hC]; push_cast; ring_nf
    rw [hfun, integral_exp_mul_complex hC0]
    have hper : C * ((a : ℝ) : ℂ) = C * ((-a : ℝ) : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hC]; push_cast
      have : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp; ring
    rw [hper, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

/-- `conj(phase n) * phase m` factors as a product over the three coordinates. -/
theorem conj_phase_mul_phase (a : ℝ) (n m : Fin 3 → ℤ) (x : Fin 3 → ℝ) :
    (starRingEnd ℂ) (phase a n x) * phase a m x
      = ∏ j : Fin 3, Complex.exp
          (((Real.pi * ((m j - n j : ℤ) : ℝ) / a * x j : ℝ) : ℂ) * Complex.I) := by
  unfold phase
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_sum]
  congr 1
  simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  push_cast; ring

/-- The product indicator identity on the cube. -/
theorem indicator_Q_prod (a : ℝ) (g : Fin 3 → ℝ → ℂ) (x : Fin 3 → ℝ) :
    (Q a).indicator (fun y => ∏ j, g j (y j)) x
      = ∏ j, (Set.Ioo (-a) a).indicator (g j) (x j) := by
  by_cases hx : x ∈ Q a
  · rw [Set.indicator_of_mem hx]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [Set.indicator_of_mem (show x j ∈ Set.Ioo (-a) a from hx j)]
  · rw [Set.indicator_of_not_mem hx]
    have : ∃ j, x j ∉ Set.Ioo (-a) a := by
      by_contra h; push_neg at h; exact hx (fun j => h j)
    obtain ⟨j, hj⟩ := this
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_not_mem hj _)).symm

/-- Auxiliary complex orthogonality on the unnormalized cube: `(2a)^3` for `n = m`, `0` otherwise. -/
theorem integral_conj_phase_mul_phase (a : ℝ) (ha : 0 < a) (n m : Fin 3 → ℤ) :
    ∫ x in Q a, (starRingEnd ℂ) (phase a n x) * phase a m x
      = if n = m then (((2 * a) ^ 3 : ℝ) : ℂ) else 0 := by
  simp_rw [conj_phase_mul_phase]
  rw [← integral_indicator (measurableSet_Q a)]
  simp_rw [indicator_Q_prod a
    (fun j t => Complex.exp (((Real.pi * ((m j - n j : ℤ) : ℝ) / a * t : ℝ) : ℂ) * Complex.I))]
  rw [integral_fin_nat_prod_eq_prod (E := fun _ : Fin 3 => ℝ)
    (fun j => (Set.Ioo (-a) a).indicator
      (fun t => Complex.exp (((Real.pi * ((m j - n j : ℤ) : ℝ) / a * t : ℝ) : ℂ) * Complex.I)))]
  simp_rw [integral_indicator (measurableSet_Ioo : MeasurableSet (Set.Ioo (-a) a)),
    integral_Ioo_exp a ha]
  by_cases h : n = m
  · subst h
    simp only [sub_self, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; ring
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hj))]

/-- `⟪w, w⟫ = ‖w‖²` with the `Complex.ofReal` coercion (the generic lemma uses the `RCLike` one). -/
theorem inner_self_C (w : EuclideanSpace ℂ (Fin 24)) : (inner w w : ℂ) = ((‖w‖ : ℝ) : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K w

/-- Pointwise Hilbert-square expansion of the finite Fourier sum. -/
theorem norm_sq_sum_eq (a : ℝ) (F : Finset (Fin 3 → ℤ))
    (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 24)) (x : Fin 3 → ℝ) :
    ((‖∑ n ∈ F, phase a n x • v n‖ ^ 2 : ℝ) : ℂ)
      = ∑ n ∈ F, ∑ m ∈ F, (starRingEnd ℂ) (phase a n x) * phase a m x * inner (v n) (v m) := by
  push_cast
  rw [← inner_self_C, sum_inner]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [inner_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [inner_smul_left, inner_smul_right]
  ring

/-- **Main theorem**: genuine integrability and the exact unnormalized Hilbert-square identity. -/
theorem cube_orthogonality (a : ℝ) (ha : 0 < a) (F : Finset (Fin 3 → ℤ))
    (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 24)) :
    IntegrableOn (fun x => ‖∑ n ∈ F, phase a n x • v n‖ ^ 2) (Q a) volume ∧
    ∫ x in Q a, ‖∑ n ∈ F, phase a n x • v n‖ ^ 2 = (2 * a) ^ 3 * ∑ n ∈ F, ‖v n‖ ^ 2 := by
  have hcont : ∀ n m : Fin 3 → ℤ,
      Continuous (fun x => (starRingEnd ℂ) (phase a n x) * phase a m x * inner (v n) (v m)) := by
    intro n m
    have h1 := continuous_phase a n
    have h2 := continuous_phase a m
    exact ((Complex.continuous_conj.comp h1).mul h2).mul continuous_const
  refine ⟨integrableOn_Q_of_continuous a
    ((continuous_finset_sum F (fun n _ => (continuous_phase a n).smul continuous_const)).norm.pow 2),
    ?_⟩
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [norm_sq_sum_eq]
  rw [integral_finset_sum _ (fun n _ =>
    integrable_finset_sum _ (fun m _ => integrableOn_Q_of_continuous a (hcont n m)))]
  have hinner : ∀ n ∈ F,
      ∫ x in Q a, ∑ m ∈ F, (starRingEnd ℂ) (phase a n x) * phase a m x * inner (v n) (v m)
        = (((2 * a) ^ 3 : ℝ) : ℂ) * ((‖v n‖ : ℂ) ^ 2) := by
    intro n hn
    rw [integral_finset_sum _ (fun m _ => integrableOn_Q_of_continuous a (hcont n m))]
    simp_rw [integral_mul_const, integral_conj_phase_mul_phase a ha, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos hn, inner_self_C]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  push_cast
  rfl

/-- The same statement with `phase_a` and `Q_a` written out literally, as in TARGET.md. -/
theorem cube_orthogonality_literal (a : ℝ) (ha : 0 < a) (F : Finset (Fin 3 → ℤ))
    (v : (Fin 3 → ℤ) → EuclideanSpace ℂ (Fin 24)) :
    IntegrableOn (fun x : Fin 3 → ℝ => ‖∑ n ∈ F, Complex.exp (Complex.I *
        (∑ j : Fin 3, (((Real.pi * (n j : ℝ) / a : ℝ) : ℂ) * (x j : ℂ)))) • v n‖ ^ 2)
      {x : Fin 3 → ℝ | ∀ j, -a < x j ∧ x j < a} volume ∧
    ∫ x in {x : Fin 3 → ℝ | ∀ j, -a < x j ∧ x j < a},
        ‖∑ n ∈ F, Complex.exp (Complex.I *
          (∑ j : Fin 3, (((Real.pi * (n j : ℝ) / a : ℝ) : ℂ) * (x j : ℂ)))) • v n‖ ^ 2
      = (2 * a) ^ 3 * ∑ n ∈ F, ‖v n‖ ^ 2 :=
  cube_orthogonality a ha F v

end CubeOrthogonality1160
