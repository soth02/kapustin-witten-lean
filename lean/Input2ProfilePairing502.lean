import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace Input2ProfilePairing502

/-- Squared `L²` norm of an `Lp E 2 μ` element as the `toReal` of its `‖·‖ₑ ^ 2` lintegral. -/
theorem lp_norm_sq_eq_toReal_lintegral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (G : Lp E 2 μ) :
    ‖G‖ ^ 2 = (∫⁻ n, ‖G n‖ₑ ^ 2 ∂μ).toReal := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, L2.integral_inner_eq_sq_eLpNorm,
    RCLike.ofReal_re]
  congr 2
  funext n
  rw [ENNReal.rpow_two, enorm_eq_nnnorm]

/-- For an a.e.-strongly-measurable `g`, the `toReal` of the `‖·‖ₑ ^ 2` lintegral is the
Bochner integral of `‖g‖ ^ 2` (no finiteness needed). -/
theorem toReal_lintegral_enorm_sq {β : Type*} [MeasurableSpace β] (ν : Measure β)
    {E : Type*} [NormedAddCommGroup E] {g : β → E} (hg : AEStronglyMeasurable g ν) :
    (∫⁻ b, ‖g b‖ₑ ^ 2 ∂ν).toReal = ∫ b, ‖g b‖ ^ 2 ∂ν := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun b => sq_nonneg _)
    (hg.norm.pow 2)]
  congr 1
  apply lintegral_congr
  intro b
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm]

/-- A finite `‖·‖ₑ ^ 2` lintegral gives integrability of `‖g‖ ^ 2`. -/
theorem integrable_norm_sq_of_lintegral_ne_top {β : Type*} [MeasurableSpace β] (ν : Measure β)
    {E : Type*} [NormedAddCommGroup E] {g : β → E} (hg : AEStronglyMeasurable g ν)
    (hfin : ∫⁻ b, ‖g b‖ₑ ^ 2 ∂ν ≠ ∞) : Integrable (fun b => ‖g b‖ ^ 2) ν := by
  have h := integrable_toReal_of_lintegral_ne_top (hg.enorm.pow_const 2) hfin
  refine h.congr (Filter.Eventually.of_forall fun b => ?_)
  simp only [ENNReal.toReal_pow, toReal_enorm]

theorem inner_eq_of_norm_identities {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F x : Lp E 2 μ) (f v : ℝ → E)
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (hv : AEStronglyMeasurable v ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (c₀ : ℝ) (hc₀ : 0 < c₀)
    (hN : ∀ c : ℂ, ∫⁻ n, ‖⇑(F + c • x) n‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal c₀ * ∫⁻ b in Set.Ioo (0 : ℝ) 1, ‖f b + c • v b‖ₑ ^ 2) :
    ⟪F, x⟫_ℂ = (c₀ : ℂ) * ∫ b in Set.Ioo (0 : ℝ) 1, ⟪f b, v b⟫_ℂ := by
  set ν : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1) with hν
  -- measurability of each profile combination
  have hm : ∀ c : ℂ, AEStronglyMeasurable (fun b => f b + c • v b) ν := fun c =>
    hf.add (hv.const_smul c)
  -- finiteness of each profile energy, derived from `hN` (not assumed)
  have hfin : ∀ c : ℂ, ∫⁻ b, ‖f b + c • v b‖ₑ ^ 2 ∂ν ≠ ∞ := by
    intro c
    have hlt : ∫⁻ n, ‖⇑(F + c • x) n‖ₑ ^ 2 ∂μ ≠ ∞ := by
      have h1 := lp_norm_sq_eq_toReal_lintegral μ (F + c • x)
      have h2 : eLpNorm (⇑(F + c • x)) 2 μ < ∞ := Lp.eLpNorm_lt_top _
      rw [eLpNorm_eq_lintegral_rpow_enorm two_ne_zero ENNReal.ofNat_ne_top] at h2
      have h3 := (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / (2 : ℝ≥0∞).toReal)).1 h2
      simpa [ENNReal.rpow_two] using h3.ne
    rw [hN c] at hlt
    have hc : ENNReal.ofReal c₀ ≠ 0 := by simpa using hc₀
    intro htop
    exact hlt (by rw [htop, ENNReal.mul_top hc])
  have hint : ∀ c : ℂ, Integrable (fun b => ‖f b + c • v b‖ ^ 2) ν := fun c =>
    integrable_norm_sq_of_lintegral_ne_top ν (hm c) (hfin c)
  -- norm identity in real form
  have hnorm : ∀ c : ℂ, ‖F + c • x‖ ^ 2 = c₀ * ∫ b, ‖f b + c • v b‖ ^ 2 ∂ν := by
    intro c
    rw [lp_norm_sq_eq_toReal_lintegral μ (F + c • x), hN c, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc₀.le, toReal_lintegral_enorm_sq ν (hm c)]
  -- abbreviations
  set a : ℂ → ℝ → ℝ := fun c b => ‖f b + c • v b‖ ^ 2 with ha
  have hint' : ∀ c : ℂ, Integrable (a c) ν := hint
  -- pointwise polarization
  have hpt : ∀ b, ⟪f b, v b⟫_ℂ =
      (RCLike.ofReal (a 1 b - a (-1) b) : ℂ) * (1 / 4) +
        (RCLike.ofReal (a (-Complex.I) b - a Complex.I b) : ℂ) * (Complex.I / 4) := by
    intro b
    rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) (f b) (v b)]
    simp only [ha, RCLike.I_to_complex, one_smul, neg_smul, ← sub_eq_add_neg]
    push_cast
    ring
  -- integrated polarization on the profile side
  have hprof : ∫ b, ⟪f b, v b⟫_ℂ ∂ν =
      (RCLike.ofReal ((∫ b, a 1 b ∂ν) - (∫ b, a (-1) b ∂ν)) : ℂ) * (1 / 4 : ℂ) +
        (RCLike.ofReal ((∫ b, a (-Complex.I) b ∂ν) - (∫ b, a Complex.I b ∂ν)) : ℂ) * (Complex.I / 4) := by
    have i1 : Integrable (fun b => a 1 b - a (-1) b) ν := (hint 1).sub (hint (-1))
    have i2 : Integrable (fun b => a (-Complex.I) b - a Complex.I b) ν :=
      (hint (-Complex.I)).sub (hint Complex.I)
    have e1 : ∫ b, (RCLike.ofReal (a 1 b - a (-1) b) : ℂ) * (1 / 4) ∂ν =
        (RCLike.ofReal ((∫ b, a 1 b ∂ν) - (∫ b, a (-1) b ∂ν)) : ℂ) * (1 / 4 : ℂ) := by
      rw [integral_mul_const, integral_ofReal, integral_sub (hint' 1) (hint' (-1))]
    have e2 : ∫ b, (RCLike.ofReal (a (-Complex.I) b - a Complex.I b) : ℂ) * (Complex.I / 4) ∂ν =
        (RCLike.ofReal ((∫ b, a (-Complex.I) b ∂ν) - (∫ b, a Complex.I b ∂ν)) : ℂ) * (Complex.I / 4) := by
      rw [integral_mul_const, integral_ofReal, integral_sub (hint' (-Complex.I)) (hint' Complex.I)]
    have j1 : Integrable (fun b => (RCLike.ofReal (a 1 b - a (-1) b) : ℂ) * (1 / 4)) ν :=
      i1.ofReal.mul_const _
    have j2 : Integrable (fun b => (RCLike.ofReal (a (-Complex.I) b - a Complex.I b) : ℂ) *
        (Complex.I / 4)) ν := i2.ofReal.mul_const _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add j1 j2, e1, e2]
  -- polarization on the `L²` side
  have hlp : ⟪F, x⟫_ℂ =
      (RCLike.ofReal (‖F + (1 : ℂ) • x‖ ^ 2 - ‖F + (-1 : ℂ) • x‖ ^ 2) : ℂ) * (1 / 4) +
        (RCLike.ofReal (‖F + (-Complex.I) • x‖ ^ 2 - ‖F + Complex.I • x‖ ^ 2) : ℂ) * (Complex.I / 4) := by
    rw [inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) F x]
    simp only [RCLike.I_to_complex, one_smul, neg_smul, ← sub_eq_add_neg]
    push_cast
    ring
  rw [hlp, hprof, hnorm 1, hnorm (-1), hnorm (-Complex.I), hnorm Complex.I]
  have hc : (c₀ : ℂ) = (RCLike.ofReal c₀ : ℂ) := rfl
  rw [hc]
  simp only [ha]
  push_cast
  ring

end Input2ProfilePairing502
