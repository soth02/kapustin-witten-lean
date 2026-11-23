/-
Packet 087 -- PARENT item 4 (first half): the NORMALISED MASS of the frozen
Fejer kernel.

Hypothesis-first (PI-001/011): the scalar finite Fourier identity of `K087` is an
explicit binder `hfourier`.  It is discharged in `KernelFinal087` from lane A's
`KWKernelFourier087.kernel_fourier087`; it is never an axiom and never a `sorry`.

Route: transport the real interval integral to `ℂ` with
`intervalIntegral.integral_ofReal`, expand by `hfourier`, exchange the finite sum
with the integral after proving each summand interval integrable, and evaluate
each character with the accepted `KWAction084.character_integral084`.  Only the
`m = 0` term survives, with weight `a087 N 0 = 1`.
-/
import KernelData087

set_option autoImplicit false

noncomputable section

namespace KWKernelMass087

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084 KWKernel087
open scoped ContDiff

/-- The frozen negative-index character is the accepted character at `-m`. -/
theorem neg_character087 (m : ℤ) :
    (fun θ : ℝ => KWPole066.Phase066 (-(m : ℝ) * θ))
      = fun θ : ℝ => KWPole066.Phase066 (((-m : ℤ) : ℝ) * θ) := by
  funext θ
  congr 1
  push_cast
  ring

/-- Continuity of the frozen negative-index character. -/
theorem continuous_neg_character087 (m : ℤ) :
    Continuous (fun θ : ℝ => KWPole066.Phase066 (-(m : ℝ) * θ)) := by
  rw [neg_character087 m]
  exact KWAction084.continuous_character084 (-m)

/-- The character integral on the frozen window, in the negative-index form. -/
theorem neg_character_integral087 (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), KWPole066.Phase066 (-(m : ℝ) * θ))
      = if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [neg_character087 m, KWAction084.character_integral084 (-m)]
  by_cases hm : m = 0
  · rw [if_pos hm, if_pos (by rw [hm]; rfl)]
  · rw [if_neg hm, if_neg (by simpa using hm)]

/-- The weight at winding zero is one. -/
theorem a087_zero (N : ℕ) : a087 N 0 = 1 := by
  simp [a087]

/-- **Parent item 4 (mass).**  The frozen Fejer kernel has normalised mass one on
the frozen window. -/
theorem kernel_mass087 (N : ℕ)
    (hfourier : ∀ t : ℝ, ((K087 N t : ℝ) : ℂ)
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * t)) :
    ((2 * Real.pi)⁻¹ : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ = 1 := by
  classical
  have hI : ∀ m : ℤ, IntervalIntegrable
      (fun θ : ℝ => ((a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) := fun m =>
    (continuous_const.mul (continuous_neg_character087 m)).intervalIntegrable _ _
  have hC : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((K087 N θ : ℝ) : ℂ))
      = ((∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have hE : (∫ θ in (0 : ℝ)..(2 * Real.pi), ((K087 N θ : ℝ) : ℂ))
      = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ((a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * θ) := by
    rw [show (fun θ : ℝ => ((K087 N θ : ℝ) : ℂ))
        = fun θ : ℝ => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * θ) from funext hfourier]
    exact intervalIntegral.integral_finset_sum (fun m _ => hI m)
  have hterm : ∀ m : ℤ,
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((a087 N m : ℝ) : ℂ) * KWPole066.Phase066 (-(m : ℝ) * θ))
        = ((a087 N m : ℝ) : ℂ) * (if m = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro m
    rw [intervalIntegral.integral_const_mul, neg_character_integral087 m]
  have hzero : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((a087 N m : ℝ) : ℂ) * (if m = 0 then (2 * Real.pi : ℂ) else 0)
        = (2 * Real.pi : ℂ) := by
    rw [Finset.sum_eq_single (0 : ℤ)]
    · rw [if_pos rfl, a087_zero]
      push_cast
      ring
    · intro m _ hm
      rw [if_neg hm, mul_zero]
    · intro h
      exact absurd hzero h
  have hfinal : ((∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by
    rw [← hC, hE]
    simp only [hterm]
    rw [hS]
    push_cast
    ring
  have hreal : (∫ θ in (0 : ℝ)..(2 * Real.pi), K087 N θ) = 2 * Real.pi :=
    Complex.ofReal_inj.mp hfinal
  rw [hreal]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  exact inv_mul_cancel₀ hpi

end KWKernelMass087

#print axioms KWKernelMass087.neg_character087
#print axioms KWKernelMass087.continuous_neg_character087
#print axioms KWKernelMass087.neg_character_integral087
#print axioms KWKernelMass087.a087_zero
#print axioms KWKernelMass087.kernel_mass087
