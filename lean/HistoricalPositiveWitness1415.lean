import DecayPos

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
namespace DecayPos

noncomputable def witnessV (s : ℝ) : ℝ := s ^ (3/2 : ℝ)
noncomputable def witnessG (s : ℝ) : ℝ := (1/2 : ℝ) * s ^ (1/2 : ℝ)

theorem witness_derivative {s : ℝ} (hs : 0 < s) :
    HasDerivAt witnessV ((1/s) • witnessV s + witnessG s) s := by
  have hp := Real.hasDerivAt_rpow_const (p := (3/2 : ℝ)) (Or.inl hs.ne')
  have he : s^(3/2 : ℝ) = s^(1/2 : ℝ)*s := by
    convert Real.rpow_add_one hs.ne' (1/2 : ℝ) using 1 <;> norm_num
  convert hp using 1
  dsimp [witnessV, witnessG]
  rw [show (3/2 : ℝ)-1 = 1/2 by norm_num, he]
  field_simp
  <;> ring

theorem witness_continuous : ContinuousOn witnessG (Ioc (0 : ℝ) 1) := by
  exact continuousOn_const.mul (continuousOn_id.rpow_const
    (fun s hs => Or.inl hs.1.ne'))

theorem witness_energy {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    (∫ s in a..1, ‖witnessG s‖^2) = (1-a^2)/8 := by
  have he : (∫ s in a..1, ‖witnessG s‖^2) = ∫ s in a..1, s/4 := by
    apply intervalIntegral.integral_congr
    intro s hs
    have hs0 : 0 ≤ s := (ha.1.trans_le ((uIcc_of_le ha.2) ▸ hs).1).le
    change ‖witnessG s‖^2 = s/4
    rw [Real.norm_eq_abs, sq_abs]
    dsimp [witnessG]
    rw [mul_pow, ← Real.rpow_mul_natCast hs0]
    norm_num
    ring
  rw [he, intervalIntegral.integral_div, integral_id]
  ring

theorem witness_energy_bound {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) :
    (∫ s in a..1, ‖witnessG s‖^2) ≤ (1 : ℝ)^2 := by
  rw [witness_energy ha]
  nlinarith [sq_nonneg a]

theorem witness_nonzero : witnessG 1 = 1/2 := by norm_num [witnessG]

theorem zero_energy_nonmember :
    ¬ (∀ a ∈ Ioc (0 : ℝ) 1, (∫ s in a..1, ‖witnessG s‖^2) ≤ (0 : ℝ)^2) := by
  intro h
  have ha : (1/2 : ℝ) ∈ Ioc (0 : ℝ) 1 := by constructor <;> norm_num
  have ht := h (1/2) ha
  rw [witness_energy ha] at ht
  norm_num at ht

theorem interval_faces : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 ∧ (0 : ℝ) ∉ Ioc (0 : ℝ) 1 := by
  constructor <;> norm_num

end DecayPos
