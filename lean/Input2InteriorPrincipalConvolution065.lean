import Input2InteriorConvolutionDerivatives065
import Input2ConvolutionSmoothProbe485
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Pointwise ComplexInnerProductSpace InnerProductSpace
namespace Input2InteriorPrincipalConvolution065
open KWSeamm280 KWSzaHtail258

/-- Ambient smooth fields suffice; no positive-height support is used here. -/
theorem delta_eq_fderiv_ambient (v : X3 → CValue)
    (hv : ContDiff ℝ ∞ v) (j : Fin 3) (x : X3) :
    KWPair336.delta j v x = fderiv ℝ v x (Pi.single j 1) := by
  apply PiLp.ext
  intro rk
  have hd := (hv.differentiable (by simp) x).hasFDerivAt
  have hs := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).contDiff.comp hv
  have hr : fderiv ℝ (fun q => (v q rk).re) x (Pi.single j 1) =
      (fderiv ℝ v x (Pi.single j 1) rk).re := by
    have h := (Complex.reCLM.hasFDerivAt.comp x
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).hasFDerivAt.comp x hd)).fderiv
    exact congrArg (fun L : X3 →L[ℝ] ℝ => L (Pi.single j 1)) h
  have hi : fderiv ℝ (fun q => (v q rk).im) x (Pi.single j 1) =
      (fderiv ℝ v x (Pi.single j 1) rk).im := by
    have h := (Complex.imCLM.hasFDerivAt.comp x
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 8 × Fin 3 => ℂ) rk).hasFDerivAt.comp x hd)).fderiv
    exact congrArg (fun L : X3 →L[ℝ] ℝ => L (Pi.single j 1)) h
  apply Complex.ext
  · simpa [KWPair336.delta, KWPairPrincipal314.complexify] using
      (KWPairIBP336.spatial_eq_fderiv _ x j
        ((Complex.reCLM.contDiff.comp hs).differentiable (by simp) x)).trans hr
  · simpa [KWPair336.delta, KWPairPrincipal314.complexify] using
      (KWPairIBP336.spatial_eq_fderiv _ x j
        ((Complex.imCLM.contDiff.comp hs).differentiable (by simp) x)).trans hi

/-- The reflection derivative supplies the first of the two cancelling signs. -/
theorem delta_reflected_kernel (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (x : X3) (c : CValue) (j : Fin 3) (y : X3) :
    KWPair336.delta j (fun q => rho (x - q) • c) y =
      -(fderiv ℝ rho (x - y) (Pi.single j 1)) • c := by
  have hs : ContDiff ℝ ∞ (fun q : X3 => rho (x - q) • c) :=
    (hrho.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  rw [delta_eq_fderiv_ambient _ hs]
  have hd := ((hrho.differentiable (by simp) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).const_sub x)).smul_const c
  change HasFDerivAt (fun q : X3 => rho (x - q) • c)
    (((fderiv ℝ rho (x - y)).comp (-ContinuousLinearMap.id ℝ X3)).smulRight c) y at hd
  rw [hd.fderiv]
  simp

/-- Scalarized cancellation, before any integral manipulation. -/
theorem skew_reflection (j : Fin 3) (c z : CValue) (r : ℝ) :
    ⟪KWPairPrincipal314.principal j (-r • c), z⟫_ℂ =
      -⟪KWPairPrincipal314.principal j c, r • z⟫_ℂ := by
  rw [KWPairPrincipal314.principal_skew, inner_smul_left_eq_smul,
    inner_smul_right_eq_smul, KWPairPrincipal314.principal_skew]
  simp only [neg_smul, smul_neg, neg_neg]

theorem convolution_of_weak_principal
    (g h : X3 → CValue)
    (hg : MemLp g 2 (volume : Measure X3))
    (hh : MemLp h 2 (volume : Measure X3))
    (K : Set X3) (hK : IsCompact K)
    (hgK : ∀ᵐ x ∂(volume : Measure X3), x ∉ K → g x = 0)
    (hweak : ∀ (phi : X3 → CValue),
      ContDiff ℝ ∞ phi → HasCompactSupport phi →
        Integrable (fun y =>
          ⟪∑ j : Fin 3,
            KWPairPrincipal314.principal j (KWPair336.delta j phi y),
            g y⟫_ℂ) (volume : Measure X3) ∧
        Integrable (fun y => ⟪phi y, h y⟫_ℂ) (volume : Measure X3) ∧
        (∫ y, ⟪∑ j : Fin 3,
          KWPairPrincipal314.principal j (KWPair336.delta j phi y),
          g y⟫_ℂ ∂(volume : Measure X3)) =
          ∫ y, ⟪phi y, h y⟫_ℂ ∂(volume : Measure X3))
    (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
    (hrhoc : HasCompactSupport rho)
    (hpos : K + tsupport rho ⊆ {x : X3 | 0 < x 2})
    (x : X3) :
    let v : X3 → CValue :=
      fun q => ∫ y, rho y • g (q - y) ∂(volume : Measure X3)
    (∑ j : Fin 3,
      KWPairPrincipal314.principal j (KWPair336.delta j v x)) =
      ∫ y, rho y • h (x - y) ∂(volume : Measure X3) := by
  classical
  dsimp only
  let v : X3 → CValue := fun q => ∫ y, rho y • g (q - y) ∂(volume : Measure X3)
  have hder (j : Fin 3) :=
    Input2InteriorConvolutionDerivatives065.convolution_coordinate_derivative
      g hg K hK hgK rho hrho hrhoc hpos j x
  have hhint : Integrable (fun y => rho y • h (x - y)) (volume : Measure X3) :=
    Input2ConvolutionSmoothProbe485.existsAt h hh rho hrho hrhoc x
  suffices he : ∀ c : CValue,
      ⟪c, ∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j v x)⟫_ℂ =
      ⟪c, ∫ y, rho y • h (x - y) ∂(volume : Measure X3)⟫_ℂ by
    exact ext_inner_left ℂ he
  intro c
  let psi : X3 → CValue := fun y => rho (x - y) • c
  have hps : ContDiff ℝ ∞ psi :=
    (hrho.comp (contDiff_const.sub contDiff_id)).smul contDiff_const
  have hpc : HasCompactSupport psi :=
    (hrhoc.comp_homeomorph (Homeomorph.subLeft x)).smul_right
  have hw := hweak psi hps hpc
  have hscalar (j : Fin 3) : Integrable (fun y =>
      -⟪KWPairPrincipal314.principal j c,
        (fderiv ℝ rho y (Pi.single j 1)) • g (x - y)⟫_ℂ)
      (volume : Measure X3) :=
    ((innerSL ℂ (KWPairPrincipal314.principal j c)).integrable_comp (hder j).1).neg
  have hleft : (∫ y, ⟪∑ j : Fin 3,
      KWPairPrincipal314.principal j (KWPair336.delta j psi y), g y⟫_ℂ
      ∂(volume : Measure X3)) =
      ⟪c, ∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j v x)⟫_ℂ := by
    rw [← integral_sub_left_eq_self _ (volume : Measure X3) x]
    have hp (y : X3) :
        ⟪∑ j : Fin 3, KWPairPrincipal314.principal j (KWPair336.delta j psi (x - y)),
          g (x - y)⟫_ℂ =
        ∑ j : Fin 3, -⟪KWPairPrincipal314.principal j c,
          (fderiv ℝ rho y (Pi.single j 1)) • g (x - y)⟫_ℂ := by
      simp only [sum_inner]
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [psi]
      rw [delta_reflected_kernel rho hrho x c j (x - y), sub_sub_cancel]
      exact skew_reflection j c (g (x - y)) _
    simp_rw [hp]
    rw [integral_finset_sum _ (fun j _ => hscalar j)]
    simp only [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hi : (∫ y, ⟪KWPairPrincipal314.principal j c,
        (fderiv ℝ rho y (Pi.single j 1)) • g (x - y)⟫_ℂ ∂(volume : Measure X3)) =
        ⟪KWPairPrincipal314.principal j c,
          ∫ y, (fderiv ℝ rho y (Pi.single j 1)) • g (x - y) ∂(volume : Measure X3)⟫_ℂ :=
      (innerSL ℂ (KWPairPrincipal314.principal j c)).integral_comp_comm (hder j).1
    rw [integral_neg, hi, ← (hder j).2]
    rw [KWPairPrincipal314.principal_skew, neg_neg]
  have hright : (∫ y, ⟪psi y, h y⟫_ℂ ∂(volume : Measure X3)) =
      ⟪c, ∫ y, rho y • h (x - y) ∂(volume : Measure X3)⟫_ℂ := by
    rw [← integral_sub_left_eq_self _ (volume : Measure X3) x]
    have hp (y : X3) : ⟪psi (x - y), h (x - y)⟫_ℂ =
        ⟪c, rho y • h (x - y)⟫_ℂ := by
      dsimp only [psi]
      rw [sub_sub_cancel, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
    simp_rw [hp]
    exact (innerSL ℂ c).integral_comp_comm hhint
  exact hleft.symm.trans (hw.2.2.trans hright)

end Input2InteriorPrincipalConvolution065
