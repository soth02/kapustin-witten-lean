import DecayNeg

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
namespace KWDecayNeg

noncomputable def witnessV (b : ℝ) : ℝ := b ^ (3 / 2 : ℝ)
noncomputable def witnessG (b : ℝ) : ℝ := (5 / 2 : ℝ) * b ^ (1 / 2 : ℝ)

theorem witness_equation : Equation (-1) 1 witnessV witnessG := by
  intro b hb
  have he : b ^ (3 / 2 : ℝ) / b = b ^ (1 / 2 : ℝ) := by
    have ht := Real.rpow_sub hb.1 (3 / 2 : ℝ) 1
    norm_num at ht
    exact ht.symm
  convert Real.hasDerivAt_rpow_const (x := b) (p := (3 / 2 : ℝ)) (Or.inl hb.1.ne') using 1
  dsimp [witnessV, witnessG]
  norm_num
  rw [show -1 / b * b ^ (3 / 2 : ℝ) = -(b ^ (3 / 2 : ℝ) / b) by ring, he]
  ring

theorem witnessG_continuous : Continuous witnessG := by
  exact continuous_const.mul (Real.continuous_rpow_const (by norm_num))

theorem witnessV_continuous : Continuous witnessV := by
  exact Real.continuous_rpow_const (by norm_num)

theorem squareBound_of_unit_bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : Continuous f) (h : ∀ s ∈ Icc (0 : ℝ) 1, |f s| ≤ C) :
    SquareBound 1 (C ^ 2) f := by
  intro a ha
  have hi : IntervalIntegrable (fun s => ‖f s‖ ^ 2) volume a 1 :=
    (hf.norm.pow 2).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => C ^ 2) volume a 1 :=
    intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on ha.2 hi hc (fun s hs =>
    pow_le_pow_left₀ (norm_nonneg (f s)) (by simpa [Real.norm_eq_abs] using h s ⟨le_trans ha.1.le hs.1, hs.2⟩) 2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hm
  exact hm.trans (by nlinarith [mul_nonneg ha.1.le (sq_nonneg C)])

theorem witnessV_squareBound : SquareBound 1 1 witnessV := by
  have h := squareBound_of_unit_bound (C := 1) (by norm_num) witnessV_continuous ?_
  · simpa using h
  intro s hs
  simp only [witnessV, abs_of_nonneg (Real.rpow_nonneg hs.1 _)]
  exact Real.rpow_le_one hs.1 hs.2 (by norm_num)

theorem witnessG_squareBound : SquareBound 1 (3 ^ 2) witnessG := by
  apply squareBound_of_unit_bound (by norm_num) witnessG_continuous
  intro s hs
  have hp := Real.rpow_le_one hs.1 hs.2 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have hn := Real.rpow_nonneg hs.1 (1 / 2 : ℝ)
  dsimp [witnessG]
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem witness_nonzero : witnessV 1 = 1 ∧ witnessG 1 = 5 / 2 := by
  norm_num [witnessV, witnessG]

theorem equation_zero (lam delta : ℝ) : Equation lam delta (fun _ => (0 : ℝ)) (fun _ => 0) := by
  intro b hb
  simpa using (hasDerivAt_const b (0 : ℝ))

theorem squareBound_zero (delta : ℝ) : SquareBound delta 0 (fun _ => (0 : ℝ)) := by
  intro a ha
  simp

theorem constant_not_equation : ¬ Equation (-1) 1 (fun _ => (1 : ℝ)) (fun _ => 0) := by
  intro h
  have hh := (h 1 (by constructor <;> norm_num)).unique (hasDerivAt_const 1 (1 : ℝ))
  norm_num at hh

theorem constant_not_squareBound : ¬ SquareBound 1 0 (fun _ => (1 : ℝ)) := by
  intro h
  have hh := h (1 / 2) (by constructor <;> norm_num)
  norm_num [intervalIntegral.integral_const] at hh

end KWDecayNeg
