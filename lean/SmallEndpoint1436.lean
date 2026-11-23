import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false

open Set MeasureTheory

namespace Input2PoleCritical414

namespace SmallEndpoint1436

theorem energy_integrable {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {d a b : ℝ} (hw : ContinuousOn w (Ioc 0 d))
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ d) :
    IntervalIntegrable (fun s => ‖w s‖ ^ 2) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  exact (hw.mono (fun s hs => ⟨ha.trans_le hs.1, hs.2.trans hb⟩)).norm.pow 2

theorem log_lower_bound {E : Type*} [NormedAddCommGroup E]
    {w : ℝ → E} {d a b η : ℝ} (hw : ContinuousOn w (Ioc 0 d))
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ d)
    (hlower : ∀ s ∈ Ioc 0 b, η ≤ s * ‖w s‖ ^ 2) :
    η * Real.log (b / a) ≤ ∫ s in a..b, ‖w s‖ ^ 2 := by
  have hb0 := ha.trans_le hab
  have hi : IntervalIntegrable (fun s : ℝ => η * s⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    exact continuousOn_const.mul (continuousOn_id.inv₀ (fun s hs => ne_of_gt (ha.trans_le hs.1)))
  rw [← integral_inv_of_pos ha hb0, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hab hi (energy_integrable hw ha hab hb)
  intro s hs
  have hs0 : 0 < s := ha.trans_le hs.1
  have hh := hlower s ⟨hs0, hs.2⟩
  apply (mul_le_mul_right hs0).mp
  calc
    (η * s⁻¹) * s = η := by field_simp
    _ ≤ ‖w s‖ ^ 2 * s := by nlinarith [hh]

theorem logarithm_unbounded {b M η : ℝ} (hb : 0 < b) (hη : 0 < η) :
    ∃ a ∈ Ioc 0 b, M < η * Real.log (b / a) := by
  let t := |M| / η + 1
  have ht : 0 < t := by dsimp [t]; positivity
  let a := b * Real.exp (-t)
  have ha : 0 < a := mul_pos hb (Real.exp_pos _)
  have hab : a ≤ b := by
    dsimp [a]
    exact mul_le_of_le_one_right hb.le (Real.exp_le_one_iff.mpr (by linarith))
  refine ⟨a, ⟨ha, hab⟩, ?_⟩
  have hratio : b / a = Real.exp t := by
    dsimp [a]
    rw [Real.exp_neg]
    field_simp
  rw [hratio, Real.log_exp]
  have hη0 := ne_of_gt hη
  have heq : η * t = |M| + η := by dsimp [t]; field_simp
  rw [heq]
  linarith [le_abs_self M]

end SmallEndpoint1436

theorem small_endpoint_of_sq_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : ℝ → E} {d M : ℝ} (hd : 0 < d) (hw : ContinuousOn w (Ioc 0 d))
    (hM : ∀ a ∈ Ioc 0 d, (∫ s in a..d, ‖w s‖ ^ 2) ≤ M) :
    ∀ η : ℝ, 0 < η → ∀ a₁ ∈ Ioc 0 d, ∃ a ∈ Ioc 0 a₁, a * ‖w a‖ ^ 2 < η := by
  intro η hη b hb
  by_contra h
  push_neg at h
  obtain ⟨a, ha, hbig⟩ := SmallEndpoint1436.logarithm_unbounded hb.1 hη (M := M)
  have hlo := SmallEndpoint1436.log_lower_bound hw ha.1 ha.2 hb.2 h
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (SmallEndpoint1436.energy_integrable hw ha.1 ha.2 hb.2)
    (SmallEndpoint1436.energy_integrable hw hb.1 hb.2 le_rfl)
  have htail : 0 ≤ ∫ s in b..d, ‖w s‖ ^ 2 :=
    intervalIntegral.integral_nonneg hb.2 (fun s _ => sq_nonneg _)
  have hu := hM a ⟨ha.1, ha.2.trans hb.2⟩
  linarith

end Input2PoleCritical414
