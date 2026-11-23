import Input2ConeLift483
import Input2ConeSum483
import Mathlib.MeasureTheory.Function.LocallyIntegrable

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff InnerProductSpace BigOperators

namespace Input2ConePairing485

theorem cone_pairing_rep (f g : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (w : Sphere3) (R : ℝ) (hR : 0 < R) :
    ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (R • (w : Euc3)) i) j
        (fderiv ℝ (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)) (R • (w : Euc3))
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
      (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • g (‖x‖⁻¹ • x)) (R • (w : Euc3))⟫_ℂ -
    ⟪(fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)) (R • (w : Euc3)),
      ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (R • (w : Euc3)) i) j
        (fderiv ℝ (fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • g (‖x‖⁻¹ • x)) (R • (w : Euc3))
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ =
    (⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (w : Euc3) i) j
        (fderiv ℝ f (w : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
      g (w : Euc3)⟫_ℂ -
    ⟪f (w : Euc3), ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (w : Euc3) i) j
        (fderiv ℝ g (w : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ) *
      ((χ R : ℝ) : ℂ) ^ 2 := by
  rw [Input2ConeSum483.cone_lift_principal_sum f (hf.differentiable (by simp)) χ
    (hχ.differentiable (by simp)) w R hR,
    Input2ConeSum483.cone_lift_principal_sum g (hg.differentiable (by simp)) χ
    (hχ.differentiable (by simp)) w R hR,
    Input2ConeLift483.cone_lift_apply f χ w R hR,
    Input2ConeLift483.cone_lift_apply g χ w R hR]
  simp only [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  ring

theorem sphere_pairing_diff_zero_off (f g : Euc3 → CValue)
    (hKf : tsupport (fun n : Sphere3 => f (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (hKg : tsupport (fun n : Sphere3 => g (n : Euc3)) ⊆
      {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)})
    (w : Sphere3) (hw : ¬ (0 < (w : Euc3) (2 : Fin 3))) :
    ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (w : Euc3) i) j
        (fderiv ℝ f (w : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
      g (w : Euc3)⟫_ℂ -
    ⟪f (w : Euc3), ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (w : Euc3) i) j
        (fderiv ℝ g (w : Euc3) ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ = 0 := by
  have hfw : f (w : Euc3) = 0 := image_eq_zero_of_nmem_tsupport (f := fun n : Sphere3 => f (n : Euc3))
    (fun h => hw (hKf h))
  have hgw : g (w : Euc3) = 0 := image_eq_zero_of_nmem_tsupport (f := fun n : Sphere3 => g (n : Euc3))
    (fun h => hw (hKg h))
  rw [hfw, hgw]
  simp


@[fun_prop] theorem continuous_principal (j : Fin 3) : Continuous (KWPairPrincipal314.principal j) := by
  have h : Continuous (fun z : CValue => fun a : Fin 8 × Fin 3 =>
      KWPairPrincipal314.principal j z a) := by
    apply continuous_pi
    intro a
    simp only [KWPrincipalIBP345.principal_apply]
    fun_prop
  convert (PiLp.continuous_equiv_symm 2 (fun _ : Fin 8 × Fin 3 => ℂ)).comp h using 1

theorem continuous_tangential_sum (F : Euc3 → CValue) (hF : ContDiff ℝ ∞ F) :
    Continuous (fun x : Euc3 => ∑ j : Fin 3,
      Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ F x ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))) := by
  apply continuous_finset_sum
  intro j _
  unfold Input2ActualAngularPrincipal268.tangentialC
    Input2ActualRadialClifford268.radialGamma
  have hd := hF.continuous_fderiv (by simp : (1 : WithTop ℕ∞) ≤ ∞)
  fun_prop (disch := aesop)

theorem cone_pairings_integrable (f g : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Set.Icc (1 / 2 : ℝ) 2) :
    Integrable (fun x : Euc3 =>
      ⟪∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
        (fderiv ℝ (fun y : Euc3 => ((χ ‖y‖ : ℝ) : ℂ) • f (‖y‖⁻¹ • y)) x
          ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1))),
        ((χ ‖x‖ : ℝ) : ℂ) • g (‖x‖⁻¹ • x)⟫_ℂ) ∧
    Integrable (fun x : Euc3 =>
      ⟪((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x),
        ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => x i) j
          (fderiv ℝ (fun y : Euc3 => ((χ ‖y‖ : ℝ) : ℂ) • g (‖y‖⁻¹ • y)) x
            ((_root_.WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))⟫_ℂ) := by
  let F := fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • f (‖x‖⁻¹ • x)
  let G := fun x : Euc3 => ((χ ‖x‖ : ℝ) : ℂ) • g (‖x‖⁻¹ • x)
  have hF := Input2ConeLift483.cone_lift_contDiff f hf χ hχ hχs
  have hG := Input2ConeLift483.cone_lift_contDiff g hg χ hχ hχs
  have kF := Input2ConeLift483.cone_lift_hasCompactSupport f χ hχs
  have kG := Input2ConeLift483.cone_lift_hasCompactSupport g χ hχs
  constructor
  · apply ((continuous_tangential_sum F hF).inner hG.continuous).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro kG
    intro x hx
    have hz : G x = 0 := image_eq_zero_of_nmem_tsupport hx
    simpa only [G] using (show ⟪_, G x⟫_ℂ = 0 by rw [hz, inner_zero_right])
  · apply (hF.continuous.inner (continuous_tangential_sum G hG)).integrable_of_hasCompactSupport
    apply HasCompactSupport.intro kF
    intro x hx
    have hz : F x = 0 := image_eq_zero_of_nmem_tsupport hx
    simpa only [F] using (show ⟪F x, _⟫_ℂ = 0 by rw [hz, inner_zero_left])


end Input2ConePairing485
