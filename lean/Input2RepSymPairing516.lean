import Input2PrincipalSymmetric485
import Input2AngularActionClass332
import Input2ComplexPotSymmetric453
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff BigOperators InnerProductSpace
namespace Input2RepSymPairing516
noncomputable section
abbrev μ : Measure Sphere3 := (volume : Measure Euc3).toSphere.restrict
  {n : Sphere3 | 0 < (n : Euc3) (2 : Fin 3)}
abbrev principal (f : Euc3 → CValue) (n : Sphere3) : CValue :=
  ∑ j : Fin 3, Input2ActualAngularPrincipal268.tangentialC (fun i => (n : Euc3) i) j
    (fderiv ℝ f (n : Euc3) ((WithLp.equiv 2 (Fin 3 → ℝ)).symm (Pi.single j 1)))
abbrev model (f : Euc3 → CValue) (n : Sphere3) : CValue :=
  -Input2ActualRadialClifford268.radialGamma (fun j => (n : Euc3) j)
    (Input2ChargeOnePotentialClifford269.complexPot (fun j => (n : Euc3) j)
      (((n : Euc3) 2)⁻¹ + (n : Euc3) 2) (((n : Euc3) 2)⁻¹)
      ((n : Euc3) 0) ((n : Euc3) 1) (f n)) - f n
abbrev action (f : Euc3 → CValue) (n : Sphere3) : CValue :=
  principal f n + model f n

theorem action_mem (f : Euc3 → CValue) (hf : ContDiff ℝ ∞ f)
    (hs : tsupport (fun n : Sphere3 => f n) ⊆ {n : Sphere3 | 0 < (n : Euc3) 2}) :
    MemLp (action f) 2 μ := by
  simpa only [action, model, sub_eq_add_neg, add_assoc] using
    (Input2AngularActionClass332.full_action_class f hf hs).1

theorem pairing (f g : Euc3 → CValue) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hsf : tsupport (fun n : Sphere3 => f n) ⊆ {n : Sphere3 | 0 < (n : Euc3) 2})
    (hsg : tsupport (fun n : Sphere3 => g n) ⊆ {n : Sphere3 | 0 < (n : Euc3) 2})
    (hi : MemLp (fun n : Sphere3 => f n) 2 μ)
    (hj : MemLp (fun n : Sphere3 => g n) 2 μ) :
    (∫ n, ⟪action f n, g n⟫_ℂ ∂μ) = ∫ n, ⟪f n, action g n⟫_ℂ ∂μ := by
  have ha := action_mem f hf hsf
  have hb := action_mem g hg hsg
  have af : Integrable (fun n : Sphere3 => ⟪action f n, g n⟫_ℂ) μ := by
    apply (L2.integrable_inner (𝕜 := ℂ) (ha.toLp _) (hj.toLp _)).congr
    filter_upwards [ha.coeFn_toLp, hj.coeFn_toLp] with n hn hm
    rw [hn, hm]
  have ag : Integrable (fun n : Sphere3 => ⟪f n, action g n⟫_ℂ) μ := by
    apply (L2.integrable_inner (𝕜 := ℂ) (hi.toLp _) (hb.toLp _)).congr
    filter_upwards [hi.coeFn_toLp, hb.coeFn_toLp] with n hn hm
    rw [hn, hm]
  have cf : Continuous (fun n : Sphere3 => ⟪principal f n, g n⟫_ℂ) :=
    ((Input2ConePairing485.continuous_tangential_sum f hf).comp
    continuous_subtype_val).inner (hg.continuous.comp continuous_subtype_val)
  have cg : Continuous (fun n : Sphere3 => ⟪f n, principal g n⟫_ℂ) :=
    (hf.continuous.comp continuous_subtype_val).inner
    ((Input2ConePairing485.continuous_tangential_sum g hg).comp continuous_subtype_val)
  have lf : Integrable (fun n : Sphere3 => ⟪principal f n, g n⟫_ℂ) μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have lg : Integrable (fun n : Sphere3 => ⟪f n, principal g n⟫_ℂ) μ :=
    cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mf : Integrable (fun n : Sphere3 => ⟪model f n, g n⟫_ℂ) μ := by
    convert af.sub lf using 1
    ext n
    simp only [Pi.sub_apply, action, inner_add_left, add_sub_cancel_left]
  have mg : Integrable (fun n : Sphere3 => ⟪f n, model g n⟫_ℂ) μ := by
    convert ag.sub lg using 1
    ext n
    simp only [Pi.sub_apply, action, inner_add_right, add_sub_cancel_left]
  simp only [action, inner_add_left, inner_add_right]
  rw [integral_add lf mf, integral_add lg mg,
    Input2PrincipalSymmetric485.principal_symmetric f g hf hg hsf hsg]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun n =>
    Input2ComplexPotSymmetric453.model_term_symmetric _ _ _ _ _ _ _
end
end Input2RepSymPairing516
