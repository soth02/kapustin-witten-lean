import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false

open MeasureTheory

namespace Input2WeakODE402

-- Product integrability is independent of any primitive or boundary values.
theorem triangle_integrable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p q : ℝ} (f : ℝ → ℝ) (g : ℝ → F)
    (hf : IntervalIntegrable f volume p q) (hg : IntervalIntegrable g volume p q) :
    Integrable (fun z : ℝ × ℝ =>
      Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1} (fun z => f z.1 • g z.2) z)
      ((volume.restrict (Set.Ioc p q)).prod (volume.restrict (Set.Ioc p q))) := by
  exact (hf.1.smul_prod hg.1).indicator (measurableSet_le measurable_snd measurable_fst)

theorem triangle_swap {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p q : ℝ} (hpq : p ≤ q) (f : ℝ → ℝ) (g : ℝ → F)
    (hf : IntervalIntegrable f volume p q) (hg : IntervalIntegrable g volume p q) :
    ∫ b in p..q, f b • (∫ s in p..b, g s) =
      ∫ s in p..q, (∫ b in s..q, f b) • g s := by
  have hs := integral_integral_swap
    (μ := volume.restrict (Set.Ioc p q)) (ν := volume.restrict (Set.Ioc p q))
    (f := fun b s => Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1}
      (fun z => f z.1 • g z.2) (b,s)) (triangle_integrable f g hf hg)
  have hl (b : ℝ) (hb : b ∈ Set.Ioc p q) :
      (∫ s in Set.Ioc p q, Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1}
        (fun z => f z.1 • g z.2) (b,s)) = f b • (∫ s in p..b, g s) := by
    change (∫ s in Set.Ioc p q, Set.indicator (Set.Iic b) (fun s => f b • g s) s) = _
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Set.Iic_inter_Ioc_of_le hb.2, ← intervalIntegral.integral_of_le hb.1.le,
      intervalIntegral.integral_smul]
  have hr (s : ℝ) (hs : s ∈ Set.Ioc p q) :
      (∫ b in Set.Ioc p q, Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1}
        (fun z => f z.1 • g z.2) (b,s)) = (∫ b in s..q, f b) • g s := by
    change (∫ b in Set.Ioc p q, Set.indicator (Set.Ici s) (fun b => f b • g s) b) = _
    have hi : Set.Ici s ∩ Set.Ioc p q = Set.Icc s q := by
      ext b
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      constructor
      · rintro ⟨h, _, hq⟩; exact ⟨h, hq⟩
      · rintro ⟨h, hq⟩; exact ⟨h, lt_of_lt_of_le hs.1 h, hq⟩
    rw [integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hi, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
      intervalIntegral.integral_smul_const]
  rw [intervalIntegral.integral_of_le hpq, intervalIntegral.integral_of_le hpq]
  calc
    _ = ∫ b in Set.Ioc p q, ∫ s in Set.Ioc p q,
        Set.indicator {z : ℝ × ℝ | z.2 ≤ z.1} (fun z => f z.1 • g z.2) (b,s) :=
      (setIntegral_congr_fun measurableSet_Ioc hl).symm
    _ = _ := hs
    _ = _ := setIntegral_congr_fun measurableSet_Ioc hr

theorem integral_deriv_smul_primitive {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p q : ℝ} (hpq : p ≤ q) (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ)
    (hp : φ p = 0) (hq : φ q = 0) (g : ℝ → F) (hg : IntervalIntegrable g volume p q) :
    ∫ b in p..q, deriv φ b • (∫ s in p..b, g s) = -∫ b in p..q, φ b • g b := by
  have hd := hφ.continuous_deriv (by norm_num)
  rw [triangle_swap hpq (deriv φ) g (hd.intervalIntegrable p q) hg]
  calc
    _ = ∫ b in p..q, (-φ b) • g b := by
      apply intervalIntegral.integral_congr
      intro b hb
      change (∫ x in b..q, deriv φ x) • g b = (-φ b) • g b
      rw [intervalIntegral.integral_deriv_eq_sub
        (fun x _ => hφ.differentiable (by norm_num) x) (hd.intervalIntegrable b q), hq, zero_sub]
    _ = _ := by simp only [neg_smul, intervalIntegral.integral_neg]

end Input2WeakODE402
