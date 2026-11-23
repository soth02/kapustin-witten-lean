import Input2ProfileNorm499
import Input2ProfilePairing502

set_option autoImplicit false

open MeasureTheory Metric
open scoped ENNReal InnerProductSpace

namespace Input2ProfilePairingTransfer502

theorem pairing_transfer
    (hmap : Measure.map (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
        (![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
      ((volume : Measure (ℝ × ℝ)).restrict (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) (2 * Real.pi))) =
    Measure.map (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (W : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hWn : ∀ (s : ℝ) (z : EuclideanSpace ℂ (Fin 8 × Fin 3)), ‖W s z‖ = ‖z‖)
    (k : ℤ)
    (F x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (Ft Xt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hFt : StronglyMeasurable Ft) (hXt : StronglyMeasurable Xt)
    (hFtF : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Ft (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑F)
    (hXtx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => Xt (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x)
    (HF Hx : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hHFm : StronglyMeasurable HF) (hHxm : StronglyMeasurable Hx)
    (hHF : ∀ p : ℝ × ℝ, HF p = CirclePairing1416.phase k p.2 • W (-p.2)
      (Ft ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (hHx : ∀ p : ℝ × ℝ, Hx p = CirclePairing1416.phase k p.2 • W (-p.2)
      (Xt ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1])))
    (f v : ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3))
    (hf : AEStronglyMeasurable f ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (hv : AEStronglyMeasurable v ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)))
    (hrecF : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      HF (b, θ) = f b)
    (hrecx : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ᵐ θ ∂(volume : Measure ℝ),
      Hx (b, θ) = v b) :
    ⟪F, x⟫_ℂ = ((2 * Real.pi : ℝ) : ℂ) * ∫ b in Set.Ioo (0 : ℝ) 1, ⟪f b, v b⟫_ℂ := by
  apply Input2ProfilePairing502.inner_eq_of_norm_identities _ F x f v hf hv
    (2 * Real.pi) Real.two_pi_pos
  intro c
  apply Input2ProfileNorm499.profile_norm_lintegral hmap W hWn k
    (F + c • x) (fun y => Ft y + c • Xt y) (hFt.add (hXt.const_smul c))
    ?_ (fun p => HF p + c • Hx p) (hHFm.add (hHxm.const_smul c))
    ?_ (fun b => f b + c • v b) ?_
  · filter_upwards [hFtF, hXtx, Lp.coeFn_add F (c • x), Lp.coeFn_smul c x]
      with n hF hx hadd hsmul
    change Ft _ + c • Xt _ = (F + c • x) n
    rw [hF, hx, hadd]
    change _ = F n + (c • x) n
    rw [hsmul]
    rfl
  · intro p
    dsimp only
    rw [hHF p, hHx p, map_add, map_smul, smul_add, smul_comm c]
  · filter_upwards [hrecF, hrecx] with b hF hx
    filter_upwards [hF, hx] with θ hF hx
    rw [hF, hx]


end Input2ProfilePairingTransfer502
