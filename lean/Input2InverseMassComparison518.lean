import Mathlib.Analysis.SpecialFunctions.Integrals

set_option autoImplicit false
open MeasureTheory

namespace Input2InverseMassComparison518

/-- Only an upper bound on the weighted forcing integral; no comparison datum is used. -/
lemma weighted_forcing_bound (b p : ℝ) (hp : 0 ≤ p) (h : ℝ → ℝ)
    (hh0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 b))
    (a c : ℝ) (ha : 0 < a) (hac : a < c) (hcb : c ≤ b) :
    (∫ R in a..c, R ^ p * h R) ≤ c ^ p * ∫ R in Set.Ioo 0 c, h R := by
  have hsub : Set.Ioo a c ⊆ Set.Ioo 0 b := by
    intro x hx
    exact ⟨ha.trans hx.1, hx.2.trans_le hcb⟩
  have hi : IntervalIntegrable h volume a c :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).2 (hhint.mono_set hsub)
  have hcont : ContinuousOn (fun R : ℝ => R ^ p) (Set.uIcc a c) := by
    apply continuousOn_id.rpow_const
    intro x hx
    left
    rw [Set.uIcc_of_le hac.le] at hx
    exact (ha.trans_le hx.1).ne'
  have hiw := hi.continuousOn_mul hcont
  have hic := hi.const_mul (c ^ p)
  have hfirst := intervalIntegral.integral_mono_on_of_le_Ioo hac.le hiw hic
    (fun x hx => mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (ha.trans hx.1).le hx.2.le hp) (hh0 x (hsub hx)))
  rw [intervalIntegral.integral_const_mul] at hfirst
  have hci : IntegrableOn h (Set.Ioo 0 c) := hhint.mono_set
    (Set.Ioo_subset_Ioo le_rfl hcb)
  have hnon : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 c)] h := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hh0 x ⟨hx.1, hx.2.trans_le hcb⟩
  have hsecond : (∫ R in a..c, h R) ≤ ∫ R in Set.Ioo 0 c, h R := by
    rw [intervalIntegral.integral_of_le hac.le, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_set hci hnon
      (Filter.Eventually.of_forall (fun x hx => ⟨ha.trans hx.1, hx.2⟩))
  exact hfirst.trans (mul_le_mul_of_nonneg_left hsecond (Real.rpow_nonneg
    (ha.trans hac).le p))

theorem no_blowup_of_weighted_comparison
    (b p : ℝ) (hb : 0 < b) (hp : 1 ≤ p)
    (e h q : ℝ → ℝ) (G : Set ℝ)
    (hG : volume (Set.Ioo 0 b \ G) = 0)
    (heint : IntegrableOn e (Set.Ioo 0 b))
    (hh0 : ∀ R ∈ Set.Ioo 0 b, 0 ≤ h R)
    (hhint : IntegrableOn h (Set.Ioo 0 b))
    (hqe : ∀ R ∈ G, q R ≤ e R)
    (hWp : ∀ a ∈ G, ∀ c ∈ G, 0 < a → a < c → c ≤ b →
      c ^ p * q c - a ^ p * q a ≤ ∫ R in a..c, R ^ p * h R) :
    ∀ c ∈ G, 0 < c → c ≤ b → q c ≤ ∫ R in Set.Ioo 0 c, h R := by
  intro c hc hc0 hcb
  by_contra hbad
  have hD : 0 < q c - ∫ R in Set.Ioo 0 c, h R := sub_pos.mpr (lt_of_not_ge hbad)
  let K := c ^ p * (q c - ∫ R in Set.Ioo 0 c, h R)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos hc0 p) hD
  have hbound : ∀ a ∈ Set.Ioo 0 c, a ∈ G → ‖a ^ (-p)‖ ≤ e a / K := by
    intro a ha haG
    have hcomp := hWp a haG c hc ha.1 ha.2 hcb
    have hforce := weighted_forcing_bound b p (by linarith) h hh0 hhint
      a c ha.1 ha.2 hcb
    have hlow : K ≤ a ^ p * e a := by
      dsimp [K]
      have hmul := mul_le_mul_of_nonneg_left (hqe a haG) (Real.rpow_nonneg ha.1.le p)
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ha.1.le _),
      Real.rpow_neg ha.1.le]
    apply (le_div_iff₀ hK).2
    have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha.1 p
    have hd : K / a ^ p ≤ e a := (div_le_iff₀ hap).2 (by simpa [mul_comm] using hlow)
    simpa only [div_eq_mul_inv, mul_comm] using hd
  have hgood : ∀ᵐ a ∂volume.restrict (Set.Ioo 0 c), a ∈ G := by
    rw [ae_iff]
    apply le_antisymm _ (zero_le _)
    calc
      volume.restrict (Set.Ioo 0 c) {a | ¬a ∈ G} ≤
          volume (Set.Ioo 0 b \ G) := by
        rw [Measure.restrict_apply' measurableSet_Ioo]
        apply measure_mono
        intro a ha
        exact ⟨⟨ha.2.1, ha.2.2.trans_le hcb⟩, ha.1⟩
      _ = 0 := hG
  have hmajor : IntegrableOn (fun a => e a / K) (Set.Ioo 0 c) :=
    (heint.mono_set (Set.Ioo_subset_Ioo le_rfl hcb)).div_const K
  have hmeas : AEStronglyMeasurable (fun a : ℝ => a ^ (-p))
      (volume.restrict (Set.Ioo 0 c)) := by
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioo
    apply continuousOn_id.rpow_const
    intro x hx
    exact Or.inl hx.1.ne'
  have hint : IntegrableOn (fun a : ℝ => a ^ (-p)) (Set.Ioo 0 c) := by
    apply hmajor.mono' hmeas
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hgood] with a ha haG
    exact hbound a ha haG
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff hc0).1 hint
  linarith

end Input2InverseMassComparison518
