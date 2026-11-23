import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A logarithmic primitive for a nonvanishing C1 complex curve. This is a
generic one-segment calculation, not a KW connection or monodromy theorem.
The clamped integrand provides a global C1 primitive without imposing any
regularity on the supplied curve outside its closed parameter interval. -/
noncomputable section
namespace KWTargetPhasePrimitive
open Set MeasureTheory
open scoped Topology

def logDerivative (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  derivWithin f (Icc (0 : ℝ) 1) t / f t

private def clamp (t : ℝ) : ℝ := max 0 (min 1 t)

def primitive (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..t, logDerivative f (clamp x)

private theorem clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private theorem clamp_eq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  simp [clamp, min_eq_right ht.2, max_eq_right ht.1]

private theorem clamp_continuous : Continuous clamp := by
  exact continuous_const.max (continuous_const.min continuous_id)

private theorem integrand_continuous (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    Continuous (fun t => logDerivative f (clamp t)) := by
  have hc : ContinuousOn (logDerivative f) (Icc (0 : ℝ) 1) :=
    (hf.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl).div hf.continuousOn hne
  exact hc.comp_continuous clamp_continuous clamp_mem

private theorem primitive_derivative (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) (t : ℝ) :
    HasDerivAt (primitive f) (logDerivative f (clamp t)) t := by
  have hc := integrand_continuous f hf hne
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt

/-- The extension changes no integral whose endpoints lie in the unit interval. -/
theorem primitive_eq_integral (f : ℝ → ℂ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    primitive f t = ∫ x in (0 : ℝ)..t, logDerivative f x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le ht.1] at hx
  change logDerivative f (clamp x) = logDerivative f x
  rw [clamp_eq ⟨hx.1, hx.2.trans ht.2⟩]

/-- The primitive is C1, and its actual within derivative on the curve interval
is the logarithmic derivative of the supplied curve. -/
theorem primitive_regular_derivative (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) :
    ContDiff ℝ 1 (primitive f) ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (primitive f) (logDerivative f t) (Icc 0 1) t := by
  constructor
  · apply contDiff_one_iff_deriv.mpr
    refine ⟨fun t => (primitive_derivative f hf hne t).differentiableAt, ?_⟩
    have he : deriv (primitive f) = fun t => logDerivative f (clamp t) := by
      funext t
      exact (primitive_derivative f hf hne t).deriv
    rw [he]
    exact integrand_continuous f hf hne
  · intro t ht
    simpa only [clamp_eq ht] using
      (primitive_derivative f hf hne t).hasDerivWithinAt (s := Icc 0 1)

/-- A nonvanishing C1 curve is exactly reconstructed from its logarithmic
primitive. No branch of complex logarithm or pre-supplied phase lift is used. -/
theorem reconstruction (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    f t = f 0 * Complex.exp (primitive f t) := by
  let g : ℝ → ℂ := fun x => f x * Complex.exp (-primitive f x)
  have hd : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Icc 0 1) x := by
    intro x hx
    have hfx := (hf.differentiableOn le_rfl x hx).hasDerivWithinAt
    have hpx := (primitive_regular_derivative f hf hne).2 x hx
    have hh := hfx.mul hpx.neg.cexp
    convert hh using 1
    dsimp [logDerivative]
    field_simp [hne x hx]
    ring
  have hgdiff : DifferentiableOn ℝ g (Icc (0 : ℝ) 1) :=
    fun x hx => (hd x hx).differentiableWithinAt
  have heq : g t = f 0 := by
    apply eq_of_derivWithin_eq hgdiff (differentiableOn_const (f 0)) _ _ t ht
    · intro x hx
      rw [(hd x ⟨hx.1, hx.2.le⟩).derivWithin
          (uniqueDiffOn_Icc_zero_one x ⟨hx.1, hx.2.le⟩)]
      simp
    · simp [g, primitive]
  have hmul := congrArg (fun z : ℂ => z * Complex.exp (primitive f t)) heq
  simpa [g, mul_assoc, ← Complex.exp_add] using hmul

/-- A closed nonvanishing C1 curve has an integral logarithmic period. The
integer is derived from the curve's closedness, not supplied as loop data. -/
theorem closed_integral (f : ℝ → ℂ)
    (hf : ContDiffOn ℝ 1 f (Icc (0 : ℝ) 1))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, f t ≠ 0) (hclosed : f 1 = f 0) :
    ∃ n : ℤ, (∫ x in (0 : ℝ)..1, logDerivative f x) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
  have hid := reconstruction f hf hne (t := 1) (by norm_num)
  rw [hclosed] at hid
  have hexp : Complex.exp (primitive f 1) = 1 := by
    apply mul_left_cancel₀ (hne 0 (by norm_num))
    simpa using hid.symm
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp
  refine ⟨n, ?_⟩
  rw [← primitive_eq_integral f (t := 1) (by norm_num)]
  exact hn

end KWTargetPhasePrimitive
