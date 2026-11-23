import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Support

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace Input2FormCertificate555

/-- A real function continuous on `Ioo 0 1` and vanishing off `tsupport ψ ⊆ Ioo 0 1`
is integrable on `ℝ` (it is continuous with compact support). -/
theorem integrable_of_continuousOn_of_eq_zero {E : Type} [NormedAddCommGroup E]
    (ψ : ℝ → E) (hψs : tsupport ψ ⊆ Set.Ioo 0 1) (F : ℝ → ℝ)
    (hF : ContinuousOn F (Set.Ioo 0 1)) (h0 : ∀ b, b ∉ tsupport ψ → F b = 0) :
    Integrable F := by
  have hcont : Continuous F := by
    refine continuous_iff_continuousAt.2 fun b => ?_
    by_cases hb : b ∈ Set.Ioo (0 : ℝ) 1
    · exact hF.continuousAt (isOpen_Ioo.mem_nhds hb)
    · have hb' : b ∉ tsupport ψ := fun h => hb (hψs h)
      have hev : (fun _ : ℝ => (0 : ℝ)) =ᶠ[nhds b] F :=
        Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hb')
          (fun y hy => (h0 y hy).symm)
      exact continuousAt_const.congr hev
  have hK : IsCompact (tsupport ψ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) (hψs.trans Set.Ioo_subset_Icc_self)
  have hsupp : Function.support F ⊆ tsupport ψ := fun b hb => by
    by_contra h
    exact hb (h0 b h)
  have hcs : HasCompactSupport F :=
    hK.of_isClosed_subset (isClosed_tsupport F) (closure_minimal hsupp (isClosed_tsupport ψ))
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Derivative of `t ↦ re ⟪ψ t, Q t (ψ t)⟫` for a pointwise symmetric `Q`. -/
theorem hasDerivAt_re_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q Q' : ℝ → E →L[ℝ] E) (ψ : ℝ → E) (b : ℝ) (ψ' : E)
    (hQ : HasDerivAt Q (Q' b) b) (hψ : HasDerivAt ψ ψ' b)
    (hQs : ∀ x y : E, (⟪Q b x, y⟫_ℂ).re = (⟪x, Q b y⟫_ℂ).re) :
    HasDerivAt (fun t => (⟪ψ t, Q t (ψ t)⟫_ℂ).re)
      (2 * (⟪ψ', Q b (ψ b)⟫_ℂ).re + (⟪ψ b, Q' b (ψ b)⟫_ℂ).re) b := by
  have h2 : HasDerivAt (fun t => Q t (ψ t)) (Q' b (ψ b) + Q b ψ') b := hQ.clm_apply hψ
  have h3 := hψ.inner ℂ h2
  have h4 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt b h3
  have h5 : HasDerivAt (fun t => (⟪ψ t, Q t (ψ t)⟫_ℂ).re)
      ((⟪ψ b, Q' b (ψ b) + Q b ψ'⟫_ℂ + ⟪ψ', Q b (ψ b)⟫_ℂ).re) b := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using h4
  have hre : (⟪ψ b, Q b ψ'⟫_ℂ).re = (⟪ψ', Q b (ψ b)⟫_ℂ).re := by
    rw [← inner_conj_symm (ψ b) (Q b ψ'), Complex.conj_re, hQs]
  refine h5.congr_deriv ?_
  rw [Complex.add_re, inner_add_right, Complex.add_re, hre]
  ring

/-- `(1 : WithTop ℕ∞) ≤ ∞`, the smoothness order needed for `deriv`. -/
theorem one_le_infty : (1 : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- The integration step, generic in the three real densities. -/
theorem integral_step (f G L : ℝ → ℝ) (c : ℝ) (hf : Integrable f) (hG : Integrable G)
    (hL : Integrable L) (hG0 : ∫ b in Set.Ioo (0 : ℝ) 1, G b = 0)
    (hpt : ∀ b ∈ Set.Ioo (0 : ℝ) 1, c * f b + G b ≤ L b) :
    c * (∫ b in Set.Ioo (0 : ℝ) 1, f b) ≤ ∫ b in Set.Ioo (0 : ℝ) 1, L b := by
  have hcf : Integrable (fun b => c * f b) := hf.const_mul c
  have hsum : Integrable (fun b => c * f b + G b) := hcf.add hG
  have e1 : ∫ b in Set.Ioo (0 : ℝ) 1, (c * f b + G b) =
      (∫ b in Set.Ioo (0 : ℝ) 1, c * f b) + ∫ b in Set.Ioo (0 : ℝ) 1, G b :=
    integral_add hcf.integrableOn hG.integrableOn
  have e2 : ∫ b in Set.Ioo (0 : ℝ) 1, c * f b = c * ∫ b in Set.Ioo (0 : ℝ) 1, f b :=
    integral_const_mul c f
  have hmono : ∫ b in Set.Ioo (0 : ℝ) 1, (c * f b + G b) ≤ ∫ b in Set.Ioo (0 : ℝ) 1, L b :=
    setIntegral_mono_on hsum.integrableOn hL.integrableOn measurableSet_Ioo hpt
  rw [e1, e2, hG0, add_zero] at hmono
  exact hmono

/-- The total derivative of `t ↦ re ⟪ψ t, Q t (ψ t)⟫` at every point of `[0, 1]`
(off `tsupport ψ` both sides vanish near the point). -/
theorem hasDerivAt_total {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Q Q' : ℝ → E →L[ℝ] E)
    (hQd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (Q' b) b)
    (hQs : ∀ (b : ℝ) (x y : E), (⟪Q b x, y⟫_ℂ).re = (⟪x, Q b y⟫_ℂ).re)
    (ψ : ℝ → E) (hdiff : Differentiable ℝ ψ) (hψs : tsupport ψ ⊆ Set.Ioo 0 1) (x : ℝ) :
    HasDerivAt (fun t => (⟪ψ t, Q t (ψ t)⟫_ℂ).re)
      (2 * (⟪deriv ψ x, Q x (ψ x)⟫_ℂ).re + (⟪ψ x, Q' x (ψ x)⟫_ℂ).re) x := by
  by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
  · exact hasDerivAt_re_inner Q Q' ψ x (deriv ψ x) (hQd x hx) (hdiff x).hasDerivAt (hQs x)
  · have hx' : x ∉ tsupport ψ := fun h => hx (hψs h)
    have hψx : ψ x = 0 := image_eq_zero_of_nmem_tsupport hx'
    have hev : (fun t => (⟪ψ t, Q t (ψ t)⟫_ℂ).re) =ᶠ[nhds x] (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.1 hx'] with t ht
      have ht' : ψ t = 0 := ht
      rw [ht', inner_zero_left, Complex.zero_re]
    have hval : 2 * (⟪deriv ψ x, Q x (ψ x)⟫_ℂ).re + (⟪ψ x, Q' x (ψ x)⟫_ℂ).re = 0 := by
      rw [hψx, map_zero, map_zero, inner_zero_right, inner_zero_left, Complex.zero_re, mul_zero,
        add_zero]
    rw [hval]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev

theorem form_certificate {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A V S T P Q Q' : ℝ → E →L[ℝ] E) (c : ℝ)
    (hA : ContinuousOn A (Set.Ioo 0 1)) (hV : ContinuousOn V (Set.Ioo 0 1))
    (hS : ContinuousOn S (Set.Ioo 0 1)) (hT : ContinuousOn T (Set.Ioo 0 1))
    (hP : ContinuousOn P (Set.Ioo 0 1)) (hQ' : ContinuousOn Q' (Set.Ioo 0 1))
    (hQd : ∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Q (Q' b) b)
    (hQs : ∀ (b : ℝ) (x y : E), (⟪Q b x, y⟫_ℂ).re = (⟪x, Q b y⟫_ℂ).re)
    (hid : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : E,
      ‖A b y + V b x‖ ^ 2 = ‖S b y + T b x‖ ^ 2 + (⟪x, P b x⟫_ℂ).re +
        2 * (⟪y, Q b x⟫_ℂ).re + (⟪x, Q' b x⟫_ℂ).re)
    (hPc : ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x : E, c * ‖x‖ ^ 2 ≤ (⟪x, P b x⟫_ℂ).re)
    (ψ : ℝ → E) (hψ : ContDiff ℝ ∞ ψ) (hψs : tsupport ψ ⊆ Set.Ioo 0 1) :
    c * (∫ b in Set.Ioo (0 : ℝ) 1, ‖ψ b‖ ^ 2) ≤
      ∫ b in Set.Ioo (0 : ℝ) 1, ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2 := by
  have h1 : (1 : WithTop ℕ∞) ≤ ∞ := one_le_infty
  have hdiff : Differentiable ℝ ψ := hψ.differentiable h1
  have hψc : Continuous ψ := hψ.continuous
  have hψ'c : Continuous (deriv ψ) := hψ.continuous_deriv h1
  have hψ0 : ∀ b, b ∉ tsupport ψ → ψ b = 0 := fun b hb => image_eq_zero_of_nmem_tsupport hb
  have hψ'0 : ∀ b, b ∉ tsupport ψ → deriv ψ b = 0 := fun b hb => by
    by_contra h
    exact hb (support_deriv_subset h)
  have hQc : ContinuousOn Q (Set.Ioo 0 1) := fun b hb =>
    (hQd b hb).continuousAt.continuousWithinAt
  -- integrability of the three integrands
  have iψ : Integrable (fun b => ‖ψ b‖ ^ 2) :=
    integrable_of_continuousOn_of_eq_zero ψ hψs _ (hψc.norm.pow 2).continuousOn
      (fun b hb => by simp [hψ0 b hb])
  have iL : Integrable (fun b => ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2) :=
    integrable_of_continuousOn_of_eq_zero ψ hψs _
      (((hA.clm_apply hψ'c.continuousOn).add (hV.clm_apply hψc.continuousOn)).norm.pow 2)
      (fun b hb => by simp [hψ0 b hb, hψ'0 b hb])
  have hc1 : ContinuousOn (fun b => ⟪deriv ψ b, Q b (ψ b)⟫_ℂ) (Set.Ioo 0 1) :=
    hψ'c.continuousOn.inner (hQc.clm_apply hψc.continuousOn)
  have hc2 : ContinuousOn (fun b => ⟪ψ b, Q' b (ψ b)⟫_ℂ) (Set.Ioo 0 1) :=
    hψc.continuousOn.inner (hQ'.clm_apply hψc.continuousOn)
  have iG : Integrable (fun b => 2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re +
      (⟪ψ b, Q' b (ψ b)⟫_ℂ).re) :=
    integrable_of_continuousOn_of_eq_zero ψ hψs _
      ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hc1)).add
        (Complex.continuous_re.comp_continuousOn hc2))
      (fun b hb => by simp [hψ0 b hb])
  -- the total derivative integrates to zero
  have hgd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t => (⟪ψ t, Q t (ψ t)⟫_ℂ).re)
      (2 * (⟪deriv ψ x, Q x (ψ x)⟫_ℂ).re + (⟪ψ x, Q' x (ψ x)⟫_ℂ).re) x :=
    fun x _ => hasDerivAt_total Q Q' hQd hQs ψ hdiff hψs x
  have h0n : (0 : ℝ) ∉ tsupport ψ := fun h => by simpa using hψs h
  have h1n : (1 : ℝ) ∉ tsupport ψ := fun h => by simpa using hψs h
  have hG0 : ∫ b in Set.Ioo (0 : ℝ) 1, (2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re +
      (⟪ψ b, Q' b (ψ b)⟫_ℂ).re) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hgd iG.intervalIntegrable]
    simp [hψ0 0 h0n, hψ0 1 h1n]
  -- the pointwise square-completion inequality
  have hpt : ∀ b ∈ Set.Ioo (0 : ℝ) 1, c * ‖ψ b‖ ^ 2 + (2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re +
      (⟪ψ b, Q' b (ψ b)⟫_ℂ).re) ≤ ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2 := by
    intro b hb
    rw [hid b hb (ψ b) (deriv ψ b)]
    have hP0 := hPc b hb (ψ b)
    have hS0 := sq_nonneg ‖S b (deriv ψ b) + T b (ψ b)‖
    linarith
  exact integral_step (fun b => ‖ψ b‖ ^ 2)
    (fun b => 2 * (⟪deriv ψ b, Q b (ψ b)⟫_ℂ).re + (⟪ψ b, Q' b (ψ b)⟫_ℂ).re)
    (fun b => ‖A b (deriv ψ b) + V b (ψ b)‖ ^ 2) c iψ iG iL hG0 hpt

end Input2FormCertificate555
