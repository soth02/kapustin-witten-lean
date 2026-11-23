import Input2ProfilePairingTransfer502
import CirclePairing1416
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

namespace Input2HpairCore504

theorem hpair_core
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hWn : ∀ (s : ℝ) (z : EuclideanSpace ℂ (Fin 8 × Fin 3)), ‖W s z‖ = ‖z‖)
    (k : ℤ)
    (C : Submodule ℂ (Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})))
    (B : C →ₗ[ℂ] C)
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hx : CirclePairing1416.Pairing C B x (Complex.I • x))
    (w : C)
    (Ft Yt Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hFt : StronglyMeasurable Ft) (hYt : StronglyMeasurable Yt) (hXt : StronglyMeasurable Xt)
    (hFtw : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Ft (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}]
      ⇑(w : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})))
    (hYtw : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Yt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}]
      ⇑(B w : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
          {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)})))
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (HF HY Hx : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hHFm : StronglyMeasurable HF) (hHYm : StronglyMeasurable HY) (hHxm : StronglyMeasurable Hx)
    (hHF : ∀ p : ℝ × ℝ, HF p = CirclePairing1416.phase k p.2 • W (-p.2)
      (Ft ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (hHY : ∀ p : ℝ × ℝ, HY p = CirclePairing1416.phase k p.2 • W (-p.2)
      (Yt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (hHx : ∀ p : ℝ × ℝ, Hx p = CirclePairing1416.phase k p.2 • W (-p.2)
      (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (f g v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (hg : AEStronglyMeasurable g ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (hv : AEStronglyMeasurable v ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (hrecF : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      HF (b, θ) = f b)
    (hrecY : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      HY (b, θ) = g b)
    (hrecx : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      Hx (b, θ) = v b) :
    ∫ b in Set.Ioo (0 : ℝ) 1, ⟪g b, v b⟫_ℂ =
      ∫ b in Set.Ioo (0 : ℝ) 1, ⟪f b, Complex.I • v b⟫_ℂ := by
  have h1 := Input2ProfilePairingTransfer502.pairing_transfer hmap W hWn k
    (B w : _) x Yt Xt hYt hXt hYtw hXtx HY Hx hHYm hHxm hHY hHx g v hg hv hrecY hrecx
  have h2 := Input2ProfilePairingTransfer502.pairing_transfer hmap W hWn k
    (w : _) x Ft Xt hFt hXt hFtw hXtx HF Hx hHFm hHxm hHF hHx f v hf hv hrecF hrecx
  have hi : (∫ b in Set.Ioo (0 : ℝ) 1, ⟪f b, Complex.I • v b⟫_ℂ) =
      Complex.I * ∫ b in Set.Ioo (0 : ℝ) 1, ⟪f b, v b⟫_ℂ := by
    simp only [inner_smul_right, integral_mul_left]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  calc
    _ = ⟪(B w).val, x⟫_ℂ := h1.symm
    _ = Complex.I * ⟪w.val, x⟫_ℂ := (hx w).trans (inner_smul_right _ _ _)
    _ = Complex.I * (((2 * Real.pi : ℝ) : ℂ) *
        ∫ b in Set.Ioo (0 : ℝ) 1, ⟪f b, v b⟫_ℂ) := congrArg (Complex.I * ·) h2
    _ = ((2 * Real.pi : ℝ) : ℂ) * (Complex.I *
        ∫ b in Set.Ioo (0 : ℝ) 1, ⟪f b, v b⟫_ℂ) := mul_left_comm _ _ _
    _ = _ := congrArg (((2 * Real.pi : ℝ) : ℂ) * ·) hi.symm

end Input2HpairCore504
