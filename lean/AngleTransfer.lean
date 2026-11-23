import Input2HchartFinal489
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
namespace Input2AngleTransfer
theorem split (f : ℝ → ℝ≥0∞) (a b c : ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∫⁻ x in Ioc a c, f x) = (∫⁻ x in Ioc a b, f x) + ∫⁻ x in Ioc b c, f x := by
  have hu : Ioc a c = Ioc a b ∪ Ioc b c := by
    ext x
    simp only [mem_Ioc, mem_union]
    constructor
    · intro h
      by_cases hx : x ≤ b
      · exact Or.inl ⟨h.1, hx⟩
      · exact Or.inr ⟨lt_of_not_ge hx, h.2⟩
    · rintro (h | h)
      · exact ⟨h.1, h.2.trans hbc⟩
      · exact ⟨lt_of_le_of_lt hab h.1, h.2⟩
  rw [hu, lintegral_union measurableSet_Ioc]
  exact disjoint_left.mpr (by intro x h₁ h₂; exact (not_lt_of_ge h₁.2) h₂.1)
theorem translate (f : ℝ → ℝ≥0∞) (a b t : ℝ) :
    (∫⁻ x in Ioc (a+t) (b+t), f x) = ∫⁻ x in Ioc a b, f (x+t) := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  rw [← lintegral_add_right_eq_self (fun x => (Ioc (a+t) (b+t)).indicator f x) t]
  apply lintegral_congr
  intro x
  simp only [indicator, mem_Ioc, add_lt_add_iff_right, add_le_add_iff_right]
theorem periodic_interval (f : ℝ → ℝ≥0∞) (hf : Function.Periodic f (2*Real.pi)) :
    (∫⁻ x in Ioo (-Real.pi) Real.pi, f x) = ∫⁻ x in Ioo 0 (2*Real.pi), f x := by
  simp only [restrict_Ioo_eq_restrict_Ioc]
  rw [split f (-Real.pi) 0 Real.pi (by linarith [Real.pi_pos]) Real.pi_pos.le,
    split f 0 Real.pi (2*Real.pi) Real.pi_pos.le (by linarith [Real.pi_pos])]
  have h := translate f (-Real.pi) 0 (2*Real.pi)
  simp only [show -Real.pi + 2*Real.pi = Real.pi by ring, zero_add] at h
  have he : (fun x => f (x + 2*Real.pi)) = f := funext hf
  rw [he] at h
  rw [h, add_comm]
end Input2AngleTransfer
