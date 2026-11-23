/-
Packet 066, parent lane -- the generic integrating-factor identification of a linear flow with
the Banach-algebra exponential, and its instantiation at the literal bundled generator `Jc066`.

`exp_of_flow066` is a GENERIC statement about an arbitrary fixed continuous-linear `A` on a
complete real normed space.  It is proved by differentiating `θ ↦ exp (θ • (-A)) (g θ)`, showing
the derivative vanishes identically (the two terms cancel because `A` commutes with the
exponential of a scalar multiple of itself), and cancelling the exponentials.  No Gronwall
inequality and no ODE library is used, and no `sorry` or new axiom appears.
-/
import FullFlow066
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace KWPole066

/-- INTEGRATING FACTOR.  If `g' φ = A (g φ)` for every `φ`, with `A` a fixed continuous-linear
operator on a complete real normed space, then `g` is the exponential flow of `A` through `g 0`. -/
theorem exp_of_flow066 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (g : ℝ → E) (hg : ∀ φ : ℝ, HasDerivAt g (A (g φ)) φ) (φ : ℝ) :
    NormedSpace.exp ℝ (φ • A) (g 0) = g φ := by
  have hcom : ∀ θ : ℝ, Commute A (NormedSpace.exp ℝ (θ • (-A))) := by
    intro θ
    exact (((Commute.refl A).neg_right).smul_right θ).exp_right ℝ
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun θ' : ℝ => NormedSpace.exp ℝ (θ' • (-A)) (g θ')) 0 θ := by
    intro θ
    have hc : HasDerivAt (fun u : ℝ => NormedSpace.exp ℝ (u • (-A)))
        ((-A) * NormedSpace.exp ℝ (θ • (-A))) θ := hasDerivAt_exp_smul_const' (-A) θ
    have h := hc.clm_apply (hg θ)
    have hz : ((-A) * NormedSpace.exp ℝ (θ • (-A))) (g θ)
        + (NormedSpace.exp ℝ (θ • (-A))) (A (g θ)) = 0 := by
      have hsym := (hcom θ).symm
      have h1 : (NormedSpace.exp ℝ (θ • (-A))) (A (g θ))
          = A ((NormedSpace.exp ℝ (θ • (-A))) (g θ)) := by
        calc (NormedSpace.exp ℝ (θ • (-A))) (A (g θ))
            = (NormedSpace.exp ℝ (θ • (-A)) * A) (g θ) := rfl
          _ = (A * NormedSpace.exp ℝ (θ • (-A))) (g θ) := by rw [hsym]
          _ = A ((NormedSpace.exp ℝ (θ • (-A))) (g θ)) := rfl
      have h2 : ((-A) * NormedSpace.exp ℝ (θ • (-A))) (g θ)
          = -(A ((NormedSpace.exp ℝ (θ • (-A))) (g θ))) := rfl
      rw [h1, h2, neg_add_cancel]
    rw [hz] at h
    exact h
  have hdiff : Differentiable ℝ (fun θ' : ℝ => NormedSpace.exp ℝ (θ' • (-A)) (g θ')) :=
    fun θ => (hderiv θ).differentiableAt
  have hconst := fun θ : ℝ =>
    is_const_of_deriv_eq_zero hdiff (fun x => (hderiv x).deriv) θ 0
  have hstep : NormedSpace.exp ℝ (φ • (-A)) (g φ) = g 0 := by
    have h := hconst φ
    simpa using h
  have hmul : NormedSpace.exp ℝ (φ • A) * NormedSpace.exp ℝ (φ • (-A)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute]
    · simp
    · exact ((Commute.refl A).neg_right).smul_right φ |>.smul_left φ
  calc NormedSpace.exp ℝ (φ • A) (g 0)
      = NormedSpace.exp ℝ (φ • A) (NormedSpace.exp ℝ (φ • (-A)) (g φ)) := by rw [hstep]
    _ = (NormedSpace.exp ℝ (φ • A) * NormedSpace.exp ℝ (φ • (-A))) (g φ) := rfl
    _ = (1 : E →L[ℝ] E) (g φ) := by rw [hmul]
    _ = g φ := rfl

/-! ### Instantiation at the literal bundled generator.

`hasDerivAt_Uc066` (lane A) says the complexified FINITE rotation solves `z' = Jc066 z`, and
`Uc066_zero066` (frozen data module) says it starts at `z`.  The integrating factor therefore
identifies it with the ACTUAL Banach-algebra exponential.  No ODE premise is left. -/
theorem expU_eq_Uc066 (φ : ℝ) (z : Fin 24 → ℂ) : ExpU066 φ z = Uc066 φ z := by
  have h := exp_of_flow066 Jc066 (fun θ => Uc066 θ z) (fun θ => hasDerivAt_Uc066 θ z) φ
  rw [Uc066_zero066] at h
  exact h

/-- The pole reconstruction `Xi066` is the finite rotation followed by the positive phase. -/
theorem Xi066_eq_finite066 (φ : ℝ) (z : Fin 24 → ℂ) :
    Xi066 φ z = fun i => Uc066 φ z i * Phase066 φ := by
  funext i
  rw [Xi066, expU_eq_Uc066]

end KWPole066
