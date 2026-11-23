import CirclePairing1416
import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Input2CircleParseval542

/-! Helper facts about `CirclePairing1416.phase k s = exp (k * s * I)`. -/

lemma phase_neg_mul (j k : ℤ) (s : ℝ) :
    CirclePairing1416.phase (-j) s * CirclePairing1416.phase k s
      = CirclePairing1416.phase (k - j) s := by
  unfold CirclePairing1416.phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma phase_zero (s : ℝ) : CirclePairing1416.phase 0 s = 1 := by
  unfold CirclePairing1416.phase
  simp

lemma phase_conj (k : ℤ) (s : ℝ) :
    (starRingEnd ℂ) (CirclePairing1416.phase k s) = CirclePairing1416.phase (-k) s := by
  unfold CirclePairing1416.phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma norm_phase (k : ℤ) (s : ℝ) : ‖CirclePairing1416.phase k s‖ = 1 := by
  unfold CirclePairing1416.phase
  have h : (k : ℂ) * (s : ℂ) * Complex.I = (((k : ℝ) * s : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The scalar Fourier integral of a phase over one period. -/
lemma integral_phase (n : ℤ) :
    (∫ s in (0 : ℝ)..(2 * Real.pi), CirclePairing1416.phase n s)
      = if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [phase_zero, intervalIntegral.integral_const, if_true]
    simp
  · rw [if_neg hn]
    have hc : (n : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    have hfun : (fun s : ℝ => CirclePairing1416.phase n s)
        = fun s : ℝ => Complex.exp (((n : ℂ) * Complex.I) * (s : ℂ)) := by
      funext s
      unfold CirclePairing1416.phase
      congr 1
      ring
    rw [hfun, integral_exp_mul_complex hc]
    have h2 : ((n : ℂ) * Complex.I) * (((2 * Real.pi : ℝ)) : ℂ)
        = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h2, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Inner products are preserved by each `U s` under `hiso` (polarization, packaged as a
linear isometry). -/
lemma inner_U_U {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → H →L[ℂ] H) (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (s : ℝ) (x y : H) :
    ⟪U s x, U s y⟫_ℂ = ⟪x, y⟫_ℂ := by
  let f : H →ₗᵢ[ℂ] H := ⟨(U s : H →ₗ[ℂ] H), hiso s⟩
  exact f.inner_map_map x y

theorem project_of_type {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (j k : ℤ) (y : H)
    (hy : ∀ t : ℝ, U t y = CirclePairing1416.phase k t • y) :
    CirclePairing1416.project U j y = if j = k then ((2 * Real.pi : ℝ) : ℂ) • y else 0 := by
  unfold CirclePairing1416.project
  simp only [hy, smul_smul, phase_neg_mul]
  rw [intervalIntegral.integral_smul_const, integral_phase]
  by_cases hjk : j = k
  · subst hjk
    simp
  · have hn : k - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hjk)
    simp [hjk, hn]

theorem norm_project_le {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (k : ℤ) (x : H) :
    ‖CirclePairing1416.project U k x‖ ≤ 2 * Real.pi * ‖x‖ := by
  unfold CirclePairing1416.project
  have hb : ∀ s ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖CirclePairing1416.phase (-k) s • U s x‖ ≤ ‖x‖ := by
    intro s _
    rw [norm_smul, norm_phase, hiso, one_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have hpi : |2 * Real.pi - 0| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos Real.two_pi_pos]
  rw [hpi] at h
  linarith

theorem project_orthogonal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖)
    (k : ℤ) (x y : H) (hy : ∀ t : ℝ, U t y = CirclePairing1416.phase k t • y) :
    ⟪x - (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • CirclePairing1416.project U k x, y⟫_ℂ = 0 := by
  -- pointwise: ⟪y, U s x⟫ = phase k s * ⟪y, x⟫
  have hpt : ∀ s : ℝ, ⟪y, U s x⟫_ℂ = CirclePairing1416.phase k s * ⟪y, x⟫_ℂ := by
    intro s
    have h1 := inner_U_U U hiso s y x
    rw [hy s, inner_smul_left, phase_conj] at h1
    calc ⟪y, U s x⟫_ℂ
        = (CirclePairing1416.phase k s * CirclePairing1416.phase (-k) s) * ⟪y, U s x⟫_ℂ := by
          rw [mul_comm (CirclePairing1416.phase k s), phase_neg_mul, sub_self, phase_zero,
            one_mul]
      _ = CirclePairing1416.phase k s * ⟪y, x⟫_ℂ := by rw [mul_assoc, h1]
  -- the second-slot pairing ⟪y, project U k x⟫ = 2π ⟪y, x⟫
  have hint := (CirclePairing1416.integrand_continuous U hc k x).intervalIntegrable
    (μ := volume) (a := 0) (b := 2 * Real.pi)
  have hP : ⟪y, CirclePairing1416.project U k x⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ) * ⟪y, x⟫_ℂ := by
    unfold CirclePairing1416.project
    change (innerSL ℂ y) (∫ s in (0 : ℝ)..2 * Real.pi,
      CirclePairing1416.phase (-k) s • U s x) = _
    rw [← (innerSL ℂ y).intervalIntegral_comp_comm hint]
    have hfun : (fun s : ℝ => (innerSL ℂ y) (CirclePairing1416.phase (-k) s • U s x))
        = fun s : ℝ => CirclePairing1416.phase 0 s * ⟪y, x⟫_ℂ := by
      funext s
      rw [innerSL_apply, inner_smul_right, hpt s, ← mul_assoc, phase_neg_mul, sub_self]
    rw [hfun, intervalIntegral.integral_mul_const, integral_phase, if_pos rfl]
  have hP' : ⟪CirclePairing1416.project U k x, y⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ) * ⟪x, y⟫_ℂ := by
    rw [← inner_conj_symm, hP, map_mul, Complex.conj_ofReal, inner_conj_symm]
  rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal, hP', ← mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (ne_of_gt Real.two_pi_pos), Complex.ofReal_one,
    one_mul, sub_self]

theorem eigen_orthogonal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖)
    (j k : ℤ) (hjk : j ≠ k) (y z : H)
    (hy : ∀ t : ℝ, U t y = CirclePairing1416.phase j t • y)
    (hz : ∀ t : ℝ, U t z = CirclePairing1416.phase k t • z) :
    ⟪y, z⟫_ℂ = 0 := by
  have hn : ((k - j : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast sub_ne_zero.mpr (Ne.symm hjk)
  set t : ℝ := Real.pi / ((k - j : ℤ) : ℝ) with ht
  have hphase : CirclePairing1416.phase (k - j) t = -1 := by
    unfold CirclePairing1416.phase
    have h : (((k - j : ℤ)) : ℂ) * (t : ℂ) = (Real.pi : ℂ) := by
      have hnC : (k : ℂ) - (j : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [ht, Complex.ofReal_div, Complex.ofReal_intCast]
      push_cast
      field_simp
    rw [h, Complex.exp_pi_mul_I]
  have h1 := inner_U_U U hiso t y z
  rw [hy t, hz t, inner_smul_left, inner_smul_right, phase_conj, ← mul_assoc, phase_neg_mul,
    hphase] at h1
  -- h1 : -1 * ⟪y, z⟫ = ⟪y, z⟫
  have h2 : (2 : ℂ) * ⟪y, z⟫_ℂ = 0 := by
    linear_combination -h1
  rcases mul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

end Input2CircleParseval542
